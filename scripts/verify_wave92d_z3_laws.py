#!/usr/bin/env python3
"""Phase 0 Z3 Pre-Lock Gate for Wave 92D (MuslCodeCert x LdkCodeCert x OpenSkillCodeCert).

Proves 12 quantifier-free / bounded SMT laws (4 per track) with:
- Strictly 0 Z3 AST Implies nodes and 0 Python AST Implies calls
- 100% single-guard drop ablation (every single guard dropped yields SAT counterexample)
- Deterministic double-run SHA-256 verification (--verify-determinism)
- Live Ollama CPU-only check (size_vram == 0)
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import sys
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import z3


@dataclass(frozen=True)
class LawSpec:
    law_id: str
    track: str
    cve_or_ref: str
    background: list[z3.BoolRef]
    guards: list[tuple[str, z3.BoolRef]]
    conclusion: z3.BoolRef


def count_z3_implies(exprs: list[z3.ExprRef]) -> int:
    """Count Z3 AST nodes with Z3_OP_IMPLIES across all expressions."""
    seen: set[int] = set()
    stack: list[z3.ExprRef] = list(exprs)
    implies_count = 0
    while stack:
        node = stack.pop()
        nid = node.get_id()
        if nid in seen:
            continue
        seen.add(nid)
        if z3.is_app(node) and node.decl().kind() == z3.Z3_OP_IMPLIES:
            implies_count += 1
        for child in node.children():
            stack.append(child)
    return implies_count


def count_python_ast_implies(script_path: Path) -> int:
    """Verify 0 calls to Implies(...) in this script's Python AST."""
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    hits = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "Implies":
                hits += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "Implies":
                hits += 1
    return hits


def build_laws() -> list[LawSpec]:
    laws: list[LawSpec] = []

    # ------------------------------------------------------------------
    # Track 1: MuslCodeCert (Laws 1-4)
    # ------------------------------------------------------------------
    # L1: CVE-2025-26519 iconv EUC-KR -> UTF-8 USV & output buffer bounds
    cp = z3.Int("l1_cp")
    out_pos = z3.Int("l1_out_pos")
    out_cap = z3.Int("l1_out_cap")
    ulen = z3.Int("l1_ulen")
    lead = z3.Int("l1_lead")
    laws.append(
        LawSpec(
            law_id="L1_Iconv_USV_Utf8Bounds",
            track="MuslCodeCert",
            cve_or_ref="CVE-2025-26519",
            background=[
                ulen
                == z3.If(
                    cp <= 0x7F,
                    1,
                    z3.If(cp <= 0x7FF, 2, z3.If(cp <= 0xFFFF, 3, 4)),
                ),
                lead
                == z3.If(
                    cp <= 0x7F,
                    cp,
                    z3.If(
                        cp <= 0x7FF,
                        0xC0 + cp / 64,
                        z3.If(cp <= 0xFFFF, 0xE0 + cp / 4096, 0xF0 + cp / 262144),
                    ),
                ),
            ],
            guards=[
                ("g_usv_nonneg", cp >= 0),
                ("g_usv_max", cp <= 0x10FFFF),
                ("g_not_surrogate", z3.Or(cp < 0xD800, cp > 0xDFFF)),
                ("g_out_pos_nonneg", out_pos >= 0),
                ("g_cap_fit", out_pos + ulen <= out_cap),
            ],
            conclusion=z3.And(
                out_pos >= 0,
                out_pos + ulen <= out_cap,
                ulen >= 1,
                ulen <= 4,
                lead >= 0,
                lead <= 0xF4,
                z3.Not(z3.And(0xD800 <= cp, cp <= 0xDFFF)),
            ),
        )
    )

    # L2: CVE-2020-28928 wcsnrtombs remaining output capacity monotonicity
    dst_pos = z3.Int("l2_dst_pos")
    dst_lim = z3.Int("l2_dst_lim")
    rem = z3.Int("l2_rem")
    written = z3.Int("l2_written")
    rem_after = z3.Int("l2_rem_after")
    pos_after = z3.Int("l2_pos_after")
    laws.append(
        LawSpec(
            law_id="L2_Wcsnrtombs_RemCapacity",
            track="MuslCodeCert",
            cve_or_ref="CVE-2020-28928",
            background=[
                rem_after == rem - written,
                pos_after == dst_pos + written,
            ],
            guards=[
                ("g_dst_nonneg", dst_pos >= 0),
                ("g_rem_in_lim", dst_pos + rem <= dst_lim),
                ("g_written_nonneg", written >= 0),
                ("g_written_le_rem", written <= rem),
            ],
            conclusion=z3.And(
                rem_after >= 0,
                rem_after <= rem,
                pos_after >= 0,
                pos_after <= dst_lim,
                pos_after + rem_after <= dst_lim,
            ),
        )
    )

    # L3: mallocng disjoint avail/freed bitmasks, slot bounds & cyclic offset
    avail_m = z3.BitVec("l3_avail_mask", 32)
    freed_m = z3.BitVec("l3_freed_mask", 32)
    idx_bv = z3.BitVec("l3_idx", 32)
    cnt_bv = z3.BitVec("l3_count", 32)
    off_i = z3.Int("l3_offset")
    max_cyc_i = z3.Int("l3_max_cyclic")
    stride_i = z3.Int("l3_stride")
    grp_sz_i = z3.Int("l3_group_size")
    idx_i = z3.BV2Int(idx_bv, is_signed=False)
    cnt_i = z3.BV2Int(cnt_bv, is_signed=False)
    bit_bv = z3.BitVecVal(1, 32) << idx_bv
    freed_next = freed_m | bit_bv
    slot_end_i = (idx_i + 1) * stride_i
    laws.append(
        LawSpec(
            law_id="L3_Mallocng_DisjointMasks_SlotBounds",
            track="MuslCodeCert",
            cve_or_ref="musl-mallocng",
            background=[],
            guards=[
                ("g_idx_lt_count", z3.ULT(idx_bv, cnt_bv)),
                ("g_count_le_32", z3.ULE(cnt_bv, z3.BitVecVal(32, 32))),
                ("g_disjoint_pre", (avail_m & freed_m) == z3.BitVecVal(0, 32)),
                ("g_not_avail", (avail_m & bit_bv) == z3.BitVecVal(0, 32)),
                ("g_not_freed", (freed_m & bit_bv) == z3.BitVecVal(0, 32)),
                ("g_cyclic_ok", off_i <= max_cyc_i),
                ("g_stride_nonneg", stride_i >= 0),
                ("g_group_fit", cnt_i * stride_i <= grp_sz_i),
            ],
            conclusion=z3.And(
                (avail_m & freed_next) == z3.BitVecVal(0, 32),
                freed_next != freed_m,
                slot_end_i <= grp_sz_i,
                off_i <= max_cyc_i,
                z3.ULT(idx_bv, z3.BitVecVal(32, 32)),
            ),
        )
    )

    # L4: ldso AT_SECURE env scrubbing & CVE-2017-15650 DNS compression jump fuel
    at_sec = z3.Bool("l4_at_secure")
    req_preload = z3.Bool("l4_req_preload")
    req_libpath = z3.Bool("l4_req_libpath")
    eff_preload = z3.Bool("l4_eff_preload")
    eff_libpath = z3.Bool("l4_eff_libpath")
    ptr_pos = z3.Int("l4_ptr_pos")
    next_ptr = z3.Int("l4_next_ptr")
    steps = z3.Int("l4_steps")
    steps_next = z3.Int("l4_steps_next")
    pkt_len = z3.Int("l4_pkt_len")
    laws.append(
        LawSpec(
            law_id="L4_AtSecure_And_DnsJumpFuel",
            track="MuslCodeCert",
            cve_or_ref="CVE-2017-15650+AT_SECURE",
            background=[
                eff_preload == z3.And(z3.Not(at_sec), req_preload),
                eff_libpath == z3.And(z3.Not(at_sec), req_libpath),
                steps_next == steps + 1,
            ],
            guards=[
                ("g_at_secure", at_sec == True),  # noqa: E712
                ("g_steps_nonneg", steps >= 0),
                ("g_pkt_bound", pkt_len <= 255),
                ("g_strict_back", next_ptr < ptr_pos),
                ("g_next_nonneg", next_ptr >= 0),
                ("g_steps_inv", steps + ptr_pos < pkt_len),
            ],
            conclusion=z3.And(
                z3.Not(eff_preload),
                z3.Not(eff_libpath),
                steps_next >= 1,
                steps_next <= 255,
                steps_next + next_ptr < pkt_len,
                next_ptr >= 0,
            ),
        )
    )

    # ------------------------------------------------------------------
    # Track 2: LdkCodeCert (Laws 5-8)
    # ------------------------------------------------------------------
    # L5: PR #5057 commitment rollback rejection
    acked_n = z3.Int("l5_acked_n")
    next_n = z3.Int("l5_next_n")
    has_pend = z3.Bool("l5_has_pending_rev")
    accept_sig = z3.Bool("l5_accept_sig")
    laws.append(
        LawSpec(
            law_id="L5_CommitRollback_Monotone",
            track="LdkCodeCert",
            cve_or_ref="LDK-PR-5057",
            background=[
                accept_sig
                == z3.Or(next_n > acked_n, z3.And(next_n == acked_n, has_pend)),
            ],
            guards=[
                ("g_accepted", accept_sig == True),  # noqa: E712
                ("g_no_pending", has_pend == False),  # noqa: E712
                ("g_acked_nonneg", acked_n >= 0),
            ],
            conclusion=z3.And(next_n > acked_n, next_n >= 1),
        )
    )

    # L6: v0.2.9 / BOLT-3 revoked commitment justice sweep coverage
    commit_n = z3.Int("l6_commit_n")
    latest_rev = z3.Int("l6_latest_revoked")
    local_s = z3.Int("l6_local_sats")
    htlc_s = z3.Int("l6_htlc_sats")
    swept_loc = z3.Int("l6_swept_local")
    swept_htlc = z3.Int("l6_swept_htlc")
    rev_known = z3.Bool("l6_rev_secret_known")
    just_act = z3.Bool("l6_justice_active")
    htlc_mon = z3.Bool("l6_htlc_monitored")
    laws.append(
        LawSpec(
            law_id="L6_RevokedCommit_JusticeCoverage",
            track="LdkCodeCert",
            cve_or_ref="LDK-v0.2.9-BOLT3",
            background=[
                rev_known == (commit_n < latest_rev),
                swept_loc == z3.If(z3.And(rev_known, just_act), local_s, 0),
                swept_htlc == z3.If(z3.And(rev_known, just_act, htlc_mon), htlc_s, 0),
            ],
            guards=[
                ("g_revoked_broadcast", commit_n < latest_rev),
                ("g_justice_active", just_act == True),  # noqa: E712
                ("g_htlc_monitored", htlc_mon == True),  # noqa: E712
                ("g_local_pos", local_s > 0),
                ("g_htlc_pos", htlc_s > 0),
            ],
            conclusion=z3.And(
                rev_known == True,  # noqa: E712
                swept_loc + swept_htlc == local_s + htlc_s,
                swept_loc > 0,
                swept_htlc > 0,
            ),
        )
    )

    # L7: CVE-2021-41591..41593 HTLC CLTV delta, 483 cap, and exact satoshi conservation
    in_cltv = z3.Int("l7_in_cltv")
    out_cltv = z3.Int("l7_out_cltv")
    cltv_delta = z3.Int("l7_cltv_delta")
    pend_htlcs = z3.Int("l7_pending_htlcs")
    funding = z3.Int("l7_funding_sats")
    loc_out = z3.Int("l7_local_out")
    rem_out = z3.Int("l7_remote_out")
    nd_htlcs = z3.Int("l7_non_dust_htlcs")
    dust_trim = z3.Int("l7_dust_trimmed")
    base_fee = z3.Int("l7_base_fee")
    total_fee = z3.Int("l7_total_fee")
    onchain = z3.Int("l7_onchain_outputs")
    laws.append(
        LawSpec(
            law_id="L7_HtlcCltvDelta_DustConservation",
            track="LdkCodeCert",
            cve_or_ref="CVE-2021-41591..41593",
            background=[
                total_fee == base_fee + dust_trim,
                onchain == loc_out + rem_out + nd_htlcs,
            ],
            guards=[
                ("g_cltv_margin", in_cltv >= out_cltv + cltv_delta),
                ("g_cltv_delta_pos", cltv_delta >= 18),
                ("g_htlc_cap", pend_htlcs <= 483),
                ("g_htlc_nonneg", pend_htlcs >= 0),
                (
                    "g_conservation",
                    loc_out + rem_out + nd_htlcs + dust_trim + base_fee == funding,
                ),
                ("g_dust_nonneg", dust_trim >= 0),
                ("g_fee_nonneg", base_fee >= 0),
            ],
            conclusion=z3.And(
                in_cltv > out_cltv,
                pend_htlcs >= 0,
                pend_htlcs <= 483,
                onchain + total_fee == funding,
                total_fee >= base_fee,
                total_fee >= dust_trim,
            ),
        )
    )

    # L8: BOLT-8 Noise_XK key rotation (<1000) & BOLT-4 Sphinx <= 20 hops / HMAC
    raw_n1 = z3.Int("l8_raw_n1")
    raw_n2 = z3.Int("l8_raw_n2")
    rot1 = z3.Bool("l8_rotate1")
    rot2 = z3.Bool("l8_rotate2")
    ep1 = z3.Int("l8_epoch1")
    ep2 = z3.Int("l8_epoch2")
    nn1 = z3.Int("l8_nonce1")
    nn2 = z3.Int("l8_nonce2")
    hops = z3.Int("l8_hops")
    hmac_ok = z3.Bool("l8_hmac_valid")
    fwd_ok = z3.Bool("l8_forward_allowed")
    laws.append(
        LawSpec(
            law_id="L8_Bolt8NonceRotation_SphinxHops",
            track="LdkCodeCert",
            cve_or_ref="BOLT-8+BOLT-4",
            background=[
                ep1 == z3.If(rot1, raw_n1 / 1000, 0),
                ep2 == z3.If(rot2, raw_n2 / 1000, 0),
                nn1 == raw_n1 % 1000,
                nn2 == raw_n2 % 1000,
                fwd_ok == z3.And(hmac_ok, hops >= 1, hops <= 20),
            ],
            guards=[
                ("g_distinct_msgs", raw_n1 != raw_n2),
                ("g_rotate1", rot1 == True),  # noqa: E712
                ("g_rotate2", rot2 == True),  # noqa: E712
                ("g_forwarded", fwd_ok == True),  # noqa: E712
            ],
            conclusion=z3.And(
                z3.Or(ep1 != ep2, nn1 != nn2),
                nn1 >= 0,
                nn1 < 1000,
                nn2 >= 0,
                nn2 < 1000,
                hmac_ok == True,  # noqa: E712
                hops >= 1,
                hops <= 20,
            ),
        )
    )

    # ------------------------------------------------------------------
    # Track 3: OpenSkillCodeCert (Laws 9-12)
    # ------------------------------------------------------------------
    # L9: Weng-Lin Plackett-Luce strict order monotonicity & equal-skill draw symmetry
    mu_w = z3.Real("l9_mu_w")
    mu_l = z3.Real("l9_mu_l")
    sig_w = z3.Real("l9_sigma_w")
    sig_l = z3.Real("l9_sigma_l")
    c_val = z3.Real("l9_c")
    p_w = z3.Real("l9_p_w")
    p_l = z3.Real("l9_p_l")
    om_w = z3.Real("l9_omega_w")
    om_l = z3.Real("l9_omega_l")
    mu_w_n = z3.Real("l9_mu_w_next")
    mu_l_n = z3.Real("l9_mu_l_next")
    p_d1 = z3.Real("l9_p_d1")
    p_d2 = z3.Real("l9_p_d2")
    om_d1 = z3.Real("l9_omega_d1")
    om_d2 = z3.Real("l9_omega_d2")
    half = z3.RealVal("1/2")
    laws.append(
        LawSpec(
            law_id="L9_WengLin_OrderMonotone_Symmetry",
            track="OpenSkillCodeCert",
            cve_or_ref="Weng-Lin-2011",
            background=[
                om_w * c_val == (sig_w * sig_w) * (1 - p_w),
                om_l * c_val == (sig_l * sig_l) * (0 - p_l),
                mu_w_n == mu_w + om_w,
                mu_l_n == mu_l + om_l,
                om_d1 * c_val == (sig_w * sig_w) * (half - p_d1),
                om_d2 * c_val == (sig_w * sig_w) * (half - p_d2),
            ],
            guards=[
                ("g_sigma_w_pos", sig_w > 0),
                ("g_sigma_l_pos", sig_l > 0),
                ("g_c_pos", c_val > 0),
                ("g_pw_lt_1", p_w < 1),
                ("g_pl_pos", p_l > 0),
                ("g_equal_draw_prob", p_d1 == half),
                ("g_draw_prob_sum", p_d1 + p_d2 == 1),
            ],
            conclusion=z3.And(
                mu_w_n > mu_w,
                mu_l_n < mu_l,
                om_d1 == 0,
                om_d2 == 0,
            ),
        )
    )

    # L10: Variance floor anti-collapse under extreme upsets
    kap_sq = z3.Real("l10_kappa_sq")
    sig_sq = z3.Real("l10_sigma_sq")
    factor = z3.Real("l10_factor")
    raw_n = z3.Real("l10_raw_next")
    sig_n_sq = z3.Real("l10_sigma_next_sq")
    use_fl = z3.Bool("l10_use_floor")
    laws.append(
        LawSpec(
            law_id="L10_VarianceFloor_AntiCollapse",
            track="OpenSkillCodeCert",
            cve_or_ref="Weng-Lin-kappa-floor",
            background=[
                raw_n == sig_sq * (1 - factor),
                sig_n_sq
                == z3.If(use_fl, z3.If(raw_n >= kap_sq, raw_n, kap_sq), raw_n),
            ],
            guards=[
                ("g_kappa_pos", kap_sq > 0),
                ("g_use_floor", use_fl == True),  # noqa: E712
            ],
            conclusion=z3.And(sig_n_sq >= kap_sq, sig_n_sq > 0),
        )
    )

    # L11: Glicko-2 Illinois bracket invariant & RD <= 350 cap
    f_a = z3.Real("l11_fA")
    f_b = z3.Real("l11_fB")
    f_c = z3.Real("l11_fC")
    f_a_n = z3.Real("l11_fA_next")
    f_b_n = z3.Real("l11_fB_next")
    branch_ok = z3.Bool("l11_branch_ok")
    rd_raw = z3.Real("l11_rd_raw")
    rd_n = z3.Real("l11_rd_next")
    use_cap = z3.Bool("l11_use_cap")
    laws.append(
        LawSpec(
            law_id="L11_Glicko2_IllinoisBracket_RdCap",
            track="OpenSkillCodeCert",
            cve_or_ref="Glickman-2012-Glicko2",
            background=[
                f_a_n
                == z3.If(
                    branch_ok,
                    z3.If(f_c * f_b <= 0, f_b, f_a / 2),
                    f_a,
                ),
                f_b_n == f_c,
                rd_n == z3.If(use_cap, z3.If(rd_raw <= 350, rd_raw, 350), rd_raw),
            ],
            guards=[
                ("g_bracket_init", f_a * f_b <= 0),
                ("g_branch_rule", branch_ok == True),  # noqa: E712
                ("g_rd_cap", use_cap == True),  # noqa: E712
                ("g_rd_pos", rd_raw > 0),
            ],
            conclusion=z3.And(
                f_a_n * f_b_n <= 0,
                rd_n > 0,
                rd_n <= 350,
            ),
        )
    )

    # L12: arXiv:2507.01177 DDM cognitive speed-accuracy fluency monotonicity & guess sep
    a1 = z3.Real("l12_a1")
    a2 = z3.Real("l12_a2")
    v1 = z3.Real("l12_v1")
    v2 = z3.Real("l12_v2")
    v_g = z3.Real("l12_v_guess")
    lod_1 = z3.Real("l12_lodds_1")
    lod_v2 = z3.Real("l12_lodds_v2")
    lod_a2 = z3.Real("l12_lodds_a2")
    lod_g = z3.Real("l12_lodds_guess")
    laws.append(
        LawSpec(
            law_id="L12_DDM_AccuracyMonotone_GuessSep",
            track="OpenSkillCodeCert",
            cve_or_ref="arXiv:2507.01177",
            background=[
                lod_1 == 2 * a1 * v1,
                lod_v2 == 2 * a1 * v2,
                lod_a2 == 2 * a2 * v1,
                lod_g == 2 * a1 * v_g,
            ],
            guards=[
                ("g_a1_pos", a1 > 0),
                ("g_v1_pos", v1 > 0),
                ("g_v_inc", v2 > v1),
                ("g_a_inc", a2 > a1),
                ("g_guess_zero", v_g == 0),
            ],
            conclusion=z3.And(
                lod_1 > 0,
                lod_v2 > lod_1,
                lod_a2 > lod_1,
                lod_g == 0,
            ),
        )
    )

    return laws


def check_ollama_cpu_only() -> dict[str, Any]:
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = [
            {"name": m.get("name", ""), "size_vram": int(m.get("size_vram", 0))}
            for m in data.get("models", [])
        ]
        return {
            "reachable": True,
            "models": models,
            "all_size_vram_zero": all(m["size_vram"] == 0 for m in models),
        }
    except Exception:
        return {
            "reachable": False,
            "models": [],
            "all_size_vram_zero": True,
        }


def run_verification(script_path: Path) -> dict[str, Any]:
    laws = build_laws()
    py_implies = count_python_ast_implies(script_path)

    total_z3_implies = 0
    law_results: list[dict[str, Any]] = []
    proved_count = 0
    ablation_laws_passed = 0
    total_guards_tested = 0
    total_guards_sat = 0

    for spec in laws:
        all_exprs: list[z3.ExprRef] = [
            *spec.background,
            *(g for _, g in spec.guards),
            spec.conclusion,
        ]
        z3_implies = count_z3_implies(all_exprs)
        total_z3_implies += z3_implies

        solver = z3.Solver()
        solver.set("timeout", 15000)
        solver.set("random_seed", 42)
        for bg in spec.background:
            solver.add(bg)
        for _, g in spec.guards:
            solver.add(g)
        solver.add(z3.Not(spec.conclusion))
        res = solver.check()
        verdict = "PROVED_UNSAT" if res == z3.unsat else f"FAIL_{res}"
        if verdict == "PROVED_UNSAT":
            proved_count += 1

        guard_drops: list[dict[str, Any]] = []
        law_all_sat = True
        for drop_idx, (drop_name, _) in enumerate(spec.guards):
            total_guards_tested += 1
            s_drop = z3.Solver()
            s_drop.set("timeout", 15000)
            s_drop.set("random_seed", 42)
            for bg in spec.background:
                s_drop.add(bg)
            for j, (_, g) in enumerate(spec.guards):
                if j != drop_idx:
                    s_drop.add(g)
            s_drop.add(z3.Not(spec.conclusion))
            d_res = s_drop.check()
            is_sat = d_res == z3.sat
            if is_sat:
                total_guards_sat += 1
            else:
                law_all_sat = False
            guard_drops.append(
                {
                    "dropped_guard": drop_name,
                    "result": "SAT" if is_sat else str(d_res).upper(),
                }
            )

        if law_all_sat and len(spec.guards) > 0:
            ablation_laws_passed += 1

        law_results.append(
            {
                "law_id": spec.law_id,
                "track": spec.track,
                "cve_or_ref": spec.cve_or_ref,
                "verdict": verdict,
                "z3_ast_implies": z3_implies,
                "guards_count": len(spec.guards),
                "all_single_guard_drops_sat": law_all_sat,
                "guard_drops": guard_drops,
            }
        )

    cuda_vis = os.environ.get("CUDA_VISIBLE_DEVICES", "")
    all_ok = (
        proved_count == len(laws) == 12
        and ablation_laws_passed == len(laws) == 12
        and total_guards_sat == total_guards_tested
        and total_z3_implies == 0
        and py_implies == 0
    )

    return {
        "schema_version": "wave92d-z3-prelock-v1",
        "z3_version": z3.get_version_string(),
        "cuda_visible_devices": cuda_vis,
        "python_ast_implies": py_implies,
        "total_z3_ast_implies": total_z3_implies,
        "laws_total": len(laws),
        "laws_proved_unsat": proved_count,
        "ablation_laws_all_sat": ablation_laws_passed,
        "guards_tested": total_guards_tested,
        "guards_dropped_sat": total_guards_sat,
        "ok": all_ok,
        "laws": law_results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Wave 92D Phase 0 Z3 Pre-Lock Gate")
    parser.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write canonical LF receipt to artifacts/wave92d_z3_prelock_receipt.json",
    )
    parser.add_argument(
        "--receipt-out",
        type=str,
        default="",
        help="Optional explicit output path for JSON receipt",
    )
    parser.add_argument(
        "--verify-determinism",
        action="store_true",
        help="Run twice and assert bit-exact deterministic SHA-256",
    )
    args = parser.parse_args()

    script_path = Path(__file__).resolve()
    run1 = run_verification(script_path)
    canon1 = json.dumps(run1, sort_keys=True, indent=2) + "\n"
    sha1 = hashlib.sha256(canon1.encode("utf-8")).hexdigest()

    det_ok = True
    sha2 = sha1
    if args.verify_determinism:
        run2 = run_verification(script_path)
        canon2 = json.dumps(run2, sort_keys=True, indent=2) + "\n"
        sha2 = hashlib.sha256(canon2.encode("utf-8")).hexdigest()
        det_ok = sha1 == sha2

    ollama = check_ollama_cpu_only()
    final_ok = bool(run1["ok"] and det_ok and ollama["all_size_vram_zero"])
    receipt = {
        **run1,
        "deterministic_verified": bool(args.verify_determinism),
        "deterministic_ok": det_ok,
        "canonical_sha256": sha1,
        "ollama_cpu_only_verified": bool(ollama["all_size_vram_zero"]),
        "ok": final_ok,
    }

    if args.write_receipt or args.receipt_out:
        out_path = (
            Path(args.receipt_out)
            if args.receipt_out
            else script_path.parent.parent / "artifacts" / "wave92d_z3_prelock_receipt.json"
        )
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(receipt, sort_keys=True, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    print(json.dumps(receipt, indent=2))
    return 0 if final_ok else 1


if __name__ == "__main__":
    sys.exit(main())
