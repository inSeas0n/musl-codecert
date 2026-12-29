/* Live C11 ASan+UBSan Differential Parity & Witness Driver for MuslCodeCert (musl v1.2.6).
 *
 * Drives unmodified compiled musl v1.2.6 C11 translation units:
 *   - src/locale/iconv.c (B1: CVE-2025-26519)
 *   - src/multibyte/wcsnrtombs.c + wcrtomb.c (B2: CVE-2020-28928)
 *   - src/malloc/mallocng/{malloc.c,free.c,meta.h} (B3, B4, B5)
 *   - ldso/dynlink.c AT_SECURE verbatim slice (B6)
 *   - src/network/{dn_expand.c,dns_parse.c} (B7: CVE-2017-15650)
 *   - src/multibyte/{mbrtowc.c,mbtowc.c,internal.c} (B8: UTF-8 canonical)
 *
 * Zero hardcoded golden vector tables: reads every vector directly from JSON.
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>
#include <wchar.h>

/* Linked musl v1.2.6 symbols (namespaced via shim headers at compile time). */
typedef void *musl_iconv_t;
extern musl_iconv_t musl_iconv_open(const char *to, const char *from);
extern size_t musl_iconv(musl_iconv_t cd, char **restrict in, size_t *restrict inb,
                         char **restrict out, size_t *restrict outb);
extern size_t musl_mbrtowc(wchar_t *restrict wc, const char *restrict src, size_t n,
                           mbstate_t *restrict st);
extern int musl_mbtowc(wchar_t *restrict wc, const char *restrict src, size_t n);
extern size_t musl_wcsnrtombs(char *restrict dst, const wchar_t **restrict wcs, size_t wn,
                              size_t n, mbstate_t *restrict st);
extern int musl_dn_expand(const unsigned char *base, const unsigned char *end,
                          const unsigned char *src, char *dest, int space);
extern int musl_dns_parse(const unsigned char *r, int rlen,
                          int (*callback)(void *, int, const void *, int, const void *, int),
                          void *ctx);

/* Linked mallocng white-box probe functions compiled against third_party/musl/src/malloc/mallocng/meta.h. */
extern void *musl_ng_malloc(size_t n);
extern void musl_ng_free(void *p);
extern int musl_ng_probe_free_masks(uint32_t avail, uint32_t freed, uint32_t idx, uint32_t last_idx);
extern int musl_ng_probe_slot_bounds(uint32_t idx, uint32_t last_idx, uint32_t off,
                                     uint32_t sc_units, uint32_t map_units);
extern int musl_ng_probe_size_class_fit(size_t req, int sc);
extern int musl_ng_call_size_to_class(size_t req);
extern size_t musl_ng_size_class_cap(int sc);
extern int musl_ng_test_live_double_free_caught(void);

/* --------------------------------------------------------------------------
 * B6: Verbatim AT_SECURE guard slice from third_party/musl/ldso/dynlink.c
 * -------------------------------------------------------------------------- */
enum {
	MUSL_AT_UID = 11,
	MUSL_AT_EUID = 12,
	MUSL_AT_GID = 13,
	MUSL_AT_EGID = 14,
	MUSL_AT_SECURE = 23
};

static int g_sim_req_preload = 0;
static int g_sim_req_libpath = 0;

static char *musl_ldso_sim_getenv(const char *name)
{
	static char preload_val[] = "/tmp/sim_preload.so";
	static char libpath_val[] = "/tmp/sim_libpath";
	if (strcmp(name, "LD_PRELOAD") == 0) {
		return g_sim_req_preload ? preload_val : NULL;
	}
	if (strcmp(name, "LD_LIBRARY_PATH") == 0) {
		return g_sim_req_libpath ? libpath_val : NULL;
	}
	return NULL;
}

static int musl_ldso_eval_atsecure(uint64_t aux0_mask, uint64_t uid, uint64_t euid,
                                   uint64_t gid, uint64_t egid, uint64_t at_secure,
                                   int req_preload, int req_libpath)
{
	struct {
		int secure;
	} libc = {0};
	size_t aux[32];
	memset(aux, 0, sizeof(aux));
	aux[0] = (size_t)aux0_mask;
	aux[MUSL_AT_UID] = (size_t)uid;
	aux[MUSL_AT_EUID] = (size_t)euid;
	aux[MUSL_AT_GID] = (size_t)gid;
	aux[MUSL_AT_EGID] = (size_t)egid;
	aux[MUSL_AT_SECURE] = (size_t)at_secure;

	char *env_path = NULL;
	char *env_preload = NULL;
	g_sim_req_preload = req_preload;
	g_sim_req_libpath = req_libpath;

#define AT_UID MUSL_AT_UID
#define AT_EUID MUSL_AT_EUID
#define AT_GID MUSL_AT_GID
#define AT_EGID MUSL_AT_EGID
#define AT_SECURE MUSL_AT_SECURE
#define getenv musl_ldso_sim_getenv
#include "ldso_atsecure_slice.inc"
#undef getenv
#undef AT_SECURE
#undef AT_EGID
#undef AT_GID
#undef AT_EUID
#undef AT_UID

	(void)libc.secure;
	return (env_preload != NULL || env_path != NULL) ? 1 : 0;
}

/* --------------------------------------------------------------------------
 * Live per-bug evaluators invoked on every JSON golden vector
 * -------------------------------------------------------------------------- */
static int eval_b1_iconv_euckr(uint32_t c, uint32_t d, size_t out_cap)
{
	musl_iconv_t cd = musl_iconv_open("UTF-8", "EUC-KR");
	if (cd == (musl_iconv_t)-1) {
		return 0;
	}
	size_t in_len = (c < 0x80u) ? 1u : 2u;
	char *in_buf = (char *)malloc(in_len);
	char *out_buf = (char *)malloc(out_cap > 0u ? out_cap : 1u);
	if (!in_buf || !out_buf) {
		free(in_buf);
		free(out_buf);
		return 0;
	}
	in_buf[0] = (char)(unsigned char)c;
	if (in_len == 2u) {
		in_buf[1] = (char)(unsigned char)d;
	}
	char *in_p = in_buf;
	size_t inb = in_len;
	char *out_p = out_buf;
	size_t outb = out_cap;
	errno = 0;
	size_t rc = musl_iconv(cd, &in_p, &inb, &out_p, &outb);
	int ok = (rc != (size_t)-1 && inb == 0u && out_p >= out_buf &&
	          (size_t)(out_p - out_buf) <= out_cap) ? 1 : 0;
	free(in_buf);
	free(out_buf);
	return ok;
}

static int eval_b2_wcsnrtombs(uint32_t wc_u, size_t rem)
{
	wchar_t ws_buf[1];
	ws_buf[0] = (wchar_t)wc_u;
	const wchar_t *ws = ws_buf;
	char *dst = (char *)malloc(rem > 0u ? rem : 1u);
	if (!dst) {
		return 0;
	}
	mbstate_t st;
	memset(&st, 0, sizeof(st));
	errno = 0;
	size_t rc = musl_wcsnrtombs(dst, &ws, 1u, rem, &st);
	int ok = (rc != (size_t)-1 && ws != ws_buf) ? 1 : 0;
	free(dst);
	return ok;
}

static int eval_b7_dn_expand(const unsigned char *pkt, size_t pkt_len, size_t src, int space)
{
	if (pkt_len == 0u || src >= pkt_len) {
		return 0;
	}
	char dest[512];
	memset(dest, 0, sizeof(dest));
	int rc = musl_dn_expand(pkt, pkt + pkt_len, pkt + src, dest, space);
	return (rc >= 0) ? 1 : 0;
}

static int eval_b8_utf8_canonical(size_t len, uint32_t b0, uint32_t b1, uint32_t b2, uint32_t b3)
{
	if (len == 0u || len > 4u) {
		return 0;
	}
	char buf[4];
	buf[0] = (char)(unsigned char)b0;
	buf[1] = (char)(unsigned char)b1;
	buf[2] = (char)(unsigned char)b2;
	buf[3] = (char)(unsigned char)b3;
	wchar_t wc = 0;
	mbstate_t st;
	memset(&st, 0, sizeof(st));
	errno = 0;
	size_t rc = musl_mbrtowc(&wc, buf, len, &st);
	if (rc == (size_t)-1 || rc == (size_t)-2) {
		return 0;
	}
	if (len == 1u && b0 == 0u && rc == 0u) {
		return 1;
	}
	return (rc == len) ? 1 : 0;
}

/* --------------------------------------------------------------------------
 * Minimal zero-dependency JSON parser for artifacts/golden_vectors.json
 * -------------------------------------------------------------------------- */
typedef struct {
	const char *s;
	size_t len;
	size_t pos;
} JsonCursor;

static void jskip(JsonCursor *jc)
{
	while (jc->pos < jc->len && isspace((unsigned char)jc->s[jc->pos])) {
		jc->pos++;
	}
}

static int jexpect(JsonCursor *jc, char ch)
{
	jskip(jc);
	if (jc->pos < jc->len && jc->s[jc->pos] == ch) {
		jc->pos++;
		return 1;
	}
	return 0;
}

static int jread_string(JsonCursor *jc, char *out, size_t out_cap)
{
	if (!jexpect(jc, '"')) {
		return 0;
	}
	size_t k = 0;
	while (jc->pos < jc->len && jc->s[jc->pos] != '"') {
		char ch = jc->s[jc->pos++];
		if (ch == '\\' && jc->pos < jc->len) {
			ch = jc->s[jc->pos++];
		}
		if (k + 1u < out_cap) {
			out[k++] = ch;
		}
	}
	if (!jexpect(jc, '"')) {
		return 0;
	}
	out[k] = '\0';
	return 1;
}

static int jread_u64(JsonCursor *jc, uint64_t *val)
{
	jskip(jc);
	if (jc->pos >= jc->len || !isdigit((unsigned char)jc->s[jc->pos])) {
		return 0;
	}
	uint64_t v = 0;
	while (jc->pos < jc->len && isdigit((unsigned char)jc->s[jc->pos])) {
		v = v * 10u + (uint64_t)(jc->s[jc->pos] - '0');
		jc->pos++;
	}
	*val = v;
	return 1;
}

static int jread_bool(JsonCursor *jc, int *val)
{
	jskip(jc);
	if (jc->pos + 4u <= jc->len && memcmp(jc->s + jc->pos, "true", 4u) == 0) {
		jc->pos += 4u;
		*val = 1;
		return 1;
	}
	if (jc->pos + 5u <= jc->len && memcmp(jc->s + jc->pos, "false", 5u) == 0) {
		jc->pos += 5u;
		*val = 0;
		return 1;
	}
	return 0;
}

static int jskip_value(JsonCursor *jc);

static int jskip_value(JsonCursor *jc)
{
	jskip(jc);
	if (jc->pos >= jc->len) {
		return 0;
	}
	char ch = jc->s[jc->pos];
	if (ch == '"') {
		char tmp[8];
		return jread_string(jc, tmp, sizeof(tmp));
	}
	if (ch == '{') {
		jc->pos++;
		jskip(jc);
		if (jc->pos < jc->len && jc->s[jc->pos] == '}') {
			jc->pos++;
			return 1;
		}
		for (;;) {
			char k[64];
			if (!jread_string(jc, k, sizeof(k)) || !jexpect(jc, ':') || !jskip_value(jc)) {
				return 0;
			}
			jskip(jc);
			if (jc->pos < jc->len && jc->s[jc->pos] == ',') {
				jc->pos++;
				continue;
			}
			return jexpect(jc, '}');
		}
	}
	if (ch == '[') {
		jc->pos++;
		jskip(jc);
		if (jc->pos < jc->len && jc->s[jc->pos] == ']') {
			jc->pos++;
			return 1;
		}
		for (;;) {
			if (!jskip_value(jc)) {
				return 0;
			}
			jskip(jc);
			if (jc->pos < jc->len && jc->s[jc->pos] == ',') {
				jc->pos++;
				continue;
			}
			return jexpect(jc, ']');
		}
	}
	while (jc->pos < jc->len && !strchr(",}] \t\r\n", jc->s[jc->pos])) {
		jc->pos++;
	}
	return 1;
}

typedef struct {
	char id[32];
	char label[64];
	int expected;
	uint64_t c, d, out_cap;
	uint64_t wc, rem;
	uint64_t avail, freed, idx, last_idx;
	uint64_t off, sc_units, map_units;
	uint64_t req, sc;
	uint64_t aux0_mask, uid, euid, gid, egid, at_secure;
	int req_preload, req_libpath;
	unsigned char pkt[256];
	size_t pkt_len;
	uint64_t src, space;
	uint64_t ulen, b0, b1, b2, b3;
} VectorRow;

static int parse_params_obj(JsonCursor *jc, VectorRow *row)
{
	if (!jexpect(jc, '{')) {
		return 0;
	}
	jskip(jc);
	if (jc->pos < jc->len && jc->s[jc->pos] == '}') {
		jc->pos++;
		return 1;
	}
	for (;;) {
		char key[64];
		if (!jread_string(jc, key, sizeof(key)) || !jexpect(jc, ':')) {
			return 0;
		}
		if (strcmp(key, "c") == 0) { if (!jread_u64(jc, &row->c)) return 0; }
		else if (strcmp(key, "d") == 0) { if (!jread_u64(jc, &row->d)) return 0; }
		else if (strcmp(key, "out_cap") == 0) { if (!jread_u64(jc, &row->out_cap)) return 0; }
		else if (strcmp(key, "wc") == 0) { if (!jread_u64(jc, &row->wc)) return 0; }
		else if (strcmp(key, "rem") == 0) { if (!jread_u64(jc, &row->rem)) return 0; }
		else if (strcmp(key, "avail") == 0) { if (!jread_u64(jc, &row->avail)) return 0; }
		else if (strcmp(key, "freed") == 0) { if (!jread_u64(jc, &row->freed)) return 0; }
		else if (strcmp(key, "idx") == 0) { if (!jread_u64(jc, &row->idx)) return 0; }
		else if (strcmp(key, "last_idx") == 0) { if (!jread_u64(jc, &row->last_idx)) return 0; }
		else if (strcmp(key, "off") == 0) { if (!jread_u64(jc, &row->off)) return 0; }
		else if (strcmp(key, "sc_units") == 0) { if (!jread_u64(jc, &row->sc_units)) return 0; }
		else if (strcmp(key, "map_units") == 0) { if (!jread_u64(jc, &row->map_units)) return 0; }
		else if (strcmp(key, "req") == 0) { if (!jread_u64(jc, &row->req)) return 0; }
		else if (strcmp(key, "sc") == 0) { if (!jread_u64(jc, &row->sc)) return 0; }
		else if (strcmp(key, "aux0_mask") == 0) { if (!jread_u64(jc, &row->aux0_mask)) return 0; }
		else if (strcmp(key, "uid") == 0) { if (!jread_u64(jc, &row->uid)) return 0; }
		else if (strcmp(key, "euid") == 0) { if (!jread_u64(jc, &row->euid)) return 0; }
		else if (strcmp(key, "gid") == 0) { if (!jread_u64(jc, &row->gid)) return 0; }
		else if (strcmp(key, "egid") == 0) { if (!jread_u64(jc, &row->egid)) return 0; }
		else if (strcmp(key, "at_secure") == 0) { if (!jread_u64(jc, &row->at_secure)) return 0; }
		else if (strcmp(key, "req_preload") == 0) { if (!jread_bool(jc, &row->req_preload)) return 0; }
		else if (strcmp(key, "req_libpath") == 0) { if (!jread_bool(jc, &row->req_libpath)) return 0; }
		else if (strcmp(key, "src") == 0) { if (!jread_u64(jc, &row->src)) return 0; }
		else if (strcmp(key, "space") == 0) { if (!jread_u64(jc, &row->space)) return 0; }
		else if (strcmp(key, "len") == 0) { if (!jread_u64(jc, &row->ulen)) return 0; }
		else if (strcmp(key, "b0") == 0) { if (!jread_u64(jc, &row->b0)) return 0; }
		else if (strcmp(key, "b1") == 0) { if (!jread_u64(jc, &row->b1)) return 0; }
		else if (strcmp(key, "b2") == 0) { if (!jread_u64(jc, &row->b2)) return 0; }
		else if (strcmp(key, "b3") == 0) { if (!jread_u64(jc, &row->b3)) return 0; }
		else if (strcmp(key, "pkt") == 0) {
			if (!jexpect(jc, '[')) return 0;
			row->pkt_len = 0;
			jskip(jc);
			if (jc->pos < jc->len && jc->s[jc->pos] == ']') {
				jc->pos++;
			} else {
				for (;;) {
					uint64_t bv = 0;
					if (!jread_u64(jc, &bv)) return 0;
					if (row->pkt_len < sizeof(row->pkt)) {
						row->pkt[row->pkt_len++] = (unsigned char)bv;
					}
					jskip(jc);
					if (jc->pos < jc->len && jc->s[jc->pos] == ',') {
						jc->pos++;
						continue;
					}
					if (!jexpect(jc, ']')) return 0;
					break;
				}
			}
		} else {
			if (!jskip_value(jc)) return 0;
		}
		jskip(jc);
		if (jc->pos < jc->len && jc->s[jc->pos] == ',') {
			jc->pos++;
			continue;
		}
		return jexpect(jc, '}');
	}
}

static int eval_row(const VectorRow *row)
{
	if (strcmp(row->label, "B1_CVE_2025_26519") == 0) {
		return eval_b1_iconv_euckr((uint32_t)row->c, (uint32_t)row->d, (size_t)row->out_cap);
	}
	if (strcmp(row->label, "B2_CVE_2020_28928") == 0) {
		return eval_b2_wcsnrtombs((uint32_t)row->wc, (size_t)row->rem);
	}
	if (strcmp(row->label, "B3_Mallocng_DoubleFree") == 0) {
		return musl_ng_probe_free_masks((uint32_t)row->avail, (uint32_t)row->freed,
		                                (uint32_t)row->idx, (uint32_t)row->last_idx);
	}
	if (strcmp(row->label, "B4_Mallocng_SlotBounds") == 0) {
		return musl_ng_probe_slot_bounds((uint32_t)row->idx, (uint32_t)row->last_idx,
		                                 (uint32_t)row->off, (uint32_t)row->sc_units,
		                                 (uint32_t)row->map_units);
	}
	if (strcmp(row->label, "B5_Mallocng_SizeClass") == 0) {
		int fit = musl_ng_probe_size_class_fit((size_t)row->req, (int)row->sc);
		if (row->expected == 1 && row->req < 131052u) {
			int got_sc = musl_ng_call_size_to_class((size_t)row->req);
			if (got_sc != (int)row->sc || musl_ng_size_class_cap(got_sc) < (size_t)row->req) {
				return 0;
			}
		}
		return fit;
	}
	if (strcmp(row->label, "B6_Ldso_AtSecure") == 0) {
		return musl_ldso_eval_atsecure(row->aux0_mask, row->uid, row->euid,
		                               row->gid, row->egid, row->at_secure,
		                               row->req_preload, row->req_libpath);
	}
	if (strcmp(row->label, "B7_CVE_2017_15650_Dns") == 0) {
		return eval_b7_dn_expand(row->pkt, row->pkt_len, (size_t)row->src, (int)row->space);
	}
	if (strcmp(row->label, "B8_Utf8_Canonical") == 0) {
		return eval_b8_utf8_canonical((size_t)row->ulen, (uint32_t)row->b0,
		                              (uint32_t)row->b1, (uint32_t)row->b2,
		                              (uint32_t)row->b3);
	}
	return -1;
}

static int dns_count_cb(void *ctx, int rr, const void *data, int len,
                        const void *packet, int plen)
{
	(void)rr;
	(void)data;
	(void)len;
	(void)packet;
	(void)plen;
	int *cnt = (int *)ctx;
	(*cnt)++;
	return 0;
}

static int run_self_test(void)
{
	/* 1. Exercise live musl_dns_parse on valid + truncated RDATA packets (CVE-2017-15650). */
	static const unsigned char valid_dns[29] = {
		0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
		0x01, 'a',  0x00, 0x00, 0x01, 0x00, 0x01,
		0xc0, 0x0c, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3c
	};
	unsigned char valid_full[35];
	memcpy(valid_full, valid_dns, 29);
	valid_full[29] = 0x00;
	valid_full[30] = 0x04;
	valid_full[31] = 127;
	valid_full[32] = 0;
	valid_full[33] = 0;
	valid_full[34] = 1;
	int ans_cnt = 0;
	if (musl_dns_parse(valid_full, 35, dns_count_cb, &ans_cnt) != 0 || ans_cnt != 1) {
		fprintf(stderr, "SELF_TEST_FAIL: musl_dns_parse valid packet\n");
		return 1;
	}
	/* Truncated RDATA length (declares rdlen=100 in 35-byte packet). */
	valid_full[30] = 100;
	if (musl_dns_parse(valid_full, 35, dns_count_cb, &ans_cnt) != -1) {
		fprintf(stderr, "SELF_TEST_FAIL: musl_dns_parse truncated RDATA not rejected\n");
		return 1;
	}

	/* 2. Exercise live musl_ng_malloc zero-size non-aliasing + free. */
	void *z1 = musl_ng_malloc(0);
	void *z2 = musl_ng_malloc(0);
	if (!z1 || !z2 || z1 == z2) {
		fprintf(stderr, "SELF_TEST_FAIL: mallocng zero-size aliasing\n");
		return 1;
	}
	musl_ng_free(z1);
	musl_ng_free(z2);

	/* 3. Exercise live double-free trap detection. */
	if (musl_ng_test_live_double_free_caught() != 1) {
		fprintf(stderr, "SELF_TEST_FAIL: mallocng live double-free not caught\n");
		return 1;
	}

	/* 4. Exercise live musl_mbtowc rejecting overlong UTF-8. */
	wchar_t wc = 0;
	if (musl_mbtowc(&wc, "\xe0\x80\xaf", 3) != -1) {
		fprintf(stderr, "SELF_TEST_FAIL: musl_mbtowc accepted overlong UTF-8\n");
		return 1;
	}
	return 0;
}

static int run_witness(const char *case_id)
{
	if (strcmp(case_id, "B1") == 0) {
		fflush(stdout);
		fflush(stderr);
		pid_t pid = fork();
		if (pid == 0) {
			musl_iconv_t cd = musl_iconv_open("UTF-8", "EUC-KR");
			if (cd == (musl_iconv_t)-1) _exit(2);
			unsigned char in_data[3] = {0xC8, 0x41, 'X'};
			char *out_buf = (char *)malloc(8u);
			if (!out_buf) _exit(2);
			char *in_p = (char *)in_data;
			size_t inb = 3u;
			char *out_p = out_buf;
			size_t outb = 8u;
			errno = 0;
			size_t rc = musl_iconv(cd, &in_p, &inb, &out_p, &outb);
			int bad = (rc != (size_t)-1 || out_p != out_buf || outb != 8u) ? 1 : 0;
			free(out_buf);
			_exit(bad ? 42 : 0);
		}
		int status = 0;
		waitpid(pid, &status, 0);
		if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
			fprintf(stderr, "WITNESS_MUSL_ICONV_EUCKR_OOB\n");
			return 1;
		}
		printf("CLEAN_PASS B1\n");
		return 0;
	}

	if (strcmp(case_id, "B2") == 0) {
		fflush(stdout);
		fflush(stderr);
		pid_t pid = fork();
		if (pid == 0) {
			wchar_t ws_buf[2] = {(wchar_t)0x20AC, (wchar_t)0x0041};
			const wchar_t *ws = ws_buf;
			char *dst = (char *)malloc(2u);
			if (!dst) _exit(2);
			mbstate_t st;
			memset(&st, 0, sizeof(st));
			size_t rc = musl_wcsnrtombs(dst, &ws, 2u, 2u, &st);
			int bad = (rc != 0u || ws != ws_buf) ? 1 : 0;
			free(dst);
			_exit(bad ? 42 : 0);
		}
		int status = 0;
		waitpid(pid, &status, 0);
		if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
			fprintf(stderr, "WITNESS_MUSL_WCSNRTOMBS_OOB\n");
			return 1;
		}
		printf("CLEAN_PASS B2\n");
		return 0;
	}

	if (strcmp(case_id, "B3") == 0) {
		int probe = musl_ng_probe_free_masks(0u, 4u, 2u, 7u);
		int caught = musl_ng_test_live_double_free_caught();
		if (probe != 0 || caught != 1) {
			fprintf(stderr, "WITNESS_MUSL_MALLOCNG_DOUBLE_FREE\n");
			return 1;
		}
		printf("CLEAN_PASS B3\n");
		return 0;
	}

	if (strcmp(case_id, "B4") == 0) {
		int probe = musl_ng_probe_slot_bounds(8u, 7u, 16u, 2u, 256u);
		if (probe != 0) {
			fprintf(stderr, "WITNESS_MUSL_MALLOCNG_SLOT_OOB\n");
			return 1;
		}
		printf("CLEAN_PASS B4\n");
		return 0;
	}

	if (strcmp(case_id, "B5") == 0) {
		int sc = musl_ng_call_size_to_class(189u);
		size_t cap = musl_ng_size_class_cap(sc);
		if (sc != 11 || cap < 189u) {
			fprintf(stderr, "WITNESS_MUSL_MALLOCNG_UNDERALLOC\n");
			return 1;
		}
		void *p = musl_ng_malloc(189u);
		if (!p) {
			fprintf(stderr, "WITNESS_MUSL_MALLOCNG_UNDERALLOC\n");
			return 1;
		}
		memset(p, 0x5A, 189u);
		musl_ng_free(p);
		printf("CLEAN_PASS B5\n");
		return 0;
	}

	if (strcmp(case_id, "B6") == 0) {
		int allowed = musl_ldso_eval_atsecure(0x7800u, 1000u, 0u, 1000u, 1000u, 1u, 1, 1);
		if (allowed != 0) {
			fprintf(stderr, "WITNESS_MUSL_ATSECURE_BYPASS\n");
			return 1;
		}
		printf("CLEAN_PASS B6\n");
		return 0;
	}

	if (strcmp(case_id, "B7") == 0) {
		fflush(stdout);
		fflush(stderr);
		pid_t pid = fork();
		if (pid == 0) {
			struct itimerval it;
			memset(&it, 0, sizeof(it));
			it.it_value.tv_usec = 200000; /* 200 ms watchdog for infinite cycle mutant */
			setitimer(ITIMER_REAL, &it, NULL);
			static const unsigned char cycle_pkt[4] = {0xC0, 0x02, 0xC0, 0x00};
			char dest[64];
			int rc = musl_dn_expand(cycle_pkt, cycle_pkt + 4, cycle_pkt, dest, 64);
			_exit((rc == -1) ? 0 : 42);
		}
		int status = 0;
		waitpid(pid, &status, 0);
		if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
			fprintf(stderr, "WITNESS_MUSL_DNS_PTR_CYCLE\n");
			return 1;
		}
		printf("CLEAN_PASS B7\n");
		return 0;
	}

	if (strcmp(case_id, "B8") == 0) {
		wchar_t wc = 0;
		mbstate_t st;
		memset(&st, 0, sizeof(st));
		size_t rc = musl_mbrtowc(&wc, "\xe0\x80\xaf", 3u, &st);
		if (rc != (size_t)-1) {
			fprintf(stderr, "WITNESS_MUSL_UTF8_OVERLONG\n");
			return 1;
		}
		printf("CLEAN_PASS B8\n");
		return 0;
	}

	fprintf(stderr, "UNKNOWN_WITNESS_CASE %s\n", case_id);
	return 2;
}

static int run_vectors(const char *json_path)
{
	FILE *fp = fopen(json_path, "rb");
	if (!fp) {
		fprintf(stderr, "ERROR: cannot open %s\n", json_path);
		return 2;
	}
	fseek(fp, 0, SEEK_END);
	long sz = ftell(fp);
	fseek(fp, 0, SEEK_SET);
	if (sz <= 0) {
		fclose(fp);
		return 2;
	}
	char *buf = (char *)malloc((size_t)sz + 1u);
	if (!buf) {
		fclose(fp);
		return 2;
	}
	size_t nread = fread(buf, 1u, (size_t)sz, fp);
	fclose(fp);
	buf[nread] = '\0';

	JsonCursor jc = {buf, nread, 0};
	if (!jexpect(&jc, '{')) {
		free(buf);
		return 2;
	}

	int total = 0;
	int matched = 0;
	int mismatches = 0;
	double sum_x = 0.0, sum_y = 0.0, sum_xx = 0.0, sum_yy = 0.0, sum_xy = 0.0;
	int bug_tot[8] = {0};
	int bug_mat[8] = {0};
	int bug_acc[8] = {0};
	int bug_rej[8] = {0};

	for (;;) {
		char key[64];
		if (!jread_string(&jc, key, sizeof(key)) || !jexpect(&jc, ':')) {
			free(buf);
			return 2;
		}
		if (strcmp(key, "vectors") == 0) {
			if (!jexpect(&jc, '[')) {
				free(buf);
				return 2;
			}
			jskip(&jc);
			while (jc.pos < jc.len && jc.s[jc.pos] != ']') {
				VectorRow row;
				memset(&row, 0, sizeof(row));
				if (!jexpect(&jc, '{')) {
					free(buf);
					return 2;
				}
				for (;;) {
					char rkey[64];
					if (!jread_string(&jc, rkey, sizeof(rkey)) || !jexpect(&jc, ':')) {
						free(buf);
						return 2;
					}
					if (strcmp(rkey, "id") == 0) {
						if (!jread_string(&jc, row.id, sizeof(row.id))) { free(buf); return 2; }
					} else if (strcmp(rkey, "label") == 0) {
						if (!jread_string(&jc, row.label, sizeof(row.label))) { free(buf); return 2; }
					} else if (strcmp(rkey, "expected") == 0) {
						if (!jread_bool(&jc, &row.expected)) { free(buf); return 2; }
					} else if (strcmp(rkey, "params") == 0) {
						if (!parse_params_obj(&jc, &row)) { free(buf); return 2; }
					} else {
						if (!jskip_value(&jc)) { free(buf); return 2; }
					}
					jskip(&jc);
					if (jc.pos < jc.len && jc.s[jc.pos] == ',') {
						jc.pos++;
						continue;
					}
					if (!jexpect(&jc, '}')) { free(buf); return 2; }
					break;
				}

				int got = eval_row(&row);
				total++;
				double x = (double)row.expected;
				double y = (double)(got == 1 ? 1 : 0);
				sum_x += x;
				sum_y += y;
				sum_xx += x * x;
				sum_yy += y * y;
				sum_xy += x * y;

				int bi = -1;
				if (row.id[0] == 'B' && row.id[1] >= '1' && row.id[1] <= '8') {
					bi = row.id[1] - '1';
				}
				if (bi >= 0) {
					bug_tot[bi]++;
					if (row.expected == 1) bug_acc[bi]++; else bug_rej[bi]++;
				}
				if (got == row.expected) {
					matched++;
					if (bi >= 0) bug_mat[bi]++;
				} else {
					mismatches++;
					fprintf(stderr, "PARITY_MISMATCH id=%s label=%s expected=%d got=%d\n",
					        row.id, row.label, row.expected, got);
				}

				jskip(&jc);
				if (jc.pos < jc.len && jc.s[jc.pos] == ',') {
					jc.pos++;
					continue;
				}
				break;
			}
			if (!jexpect(&jc, ']')) {
				free(buf);
				return 2;
			}
		} else {
			if (!jskip_value(&jc)) {
				free(buf);
				return 2;
			}
		}
		jskip(&jc);
		if (jc.pos < jc.len && jc.s[jc.pos] == ',') {
			jc.pos++;
			continue;
		}
		if (!jexpect(&jc, '}')) {
			free(buf);
			return 2;
		}
		break;
	}
	free(buf);

	double n = (double)total;
	double num = n * sum_xy - sum_x * sum_y;
	double den_x = n * sum_xx - sum_x * sum_x;
	double den_y = n * sum_yy - sum_y * sum_y;
	double pearson_r = (den_x > 0.0 && den_y > 0.0) ? (num / sqrt(den_x * den_y)) : 0.0;
	double agreement = (total > 0) ? ((double)matched / n) : 0.0;

	printf("{\n");
	printf("  \"total_vectors\": %d,\n", total);
	printf("  \"matched_vectors\": %d,\n", matched);
	printf("  \"mismatches\": %d,\n", mismatches);
	printf("  \"agreement_rate\": %.6f,\n", agreement);
	printf("  \"pearson_r\": %.6f,\n", pearson_r);
	printf("  \"per_case\": {\n");
	for (int i = 0; i < 8; i++) {
		printf("    \"B%d\": {\"total\": %d, \"matched\": %d, \"accept\": %d, \"reject\": %d}%s\n",
		       i + 1, bug_tot[i], bug_mat[i], bug_acc[i], bug_rej[i], (i < 7) ? "," : "");
	}
	printf("  }\n");
	printf("}\n");

	return (mismatches == 0 && total == 160) ? 0 : 1;
}

int main(int argc, char **argv)
{
	int do_self_test = 0;
	const char *vectors_path = NULL;
	const char *witness_case = NULL;

	for (int i = 1; i < argc; i++) {
		if (strcmp(argv[i], "--self-test") == 0) {
			do_self_test = 1;
		} else if (strcmp(argv[i], "--vectors") == 0 && i + 1 < argc) {
			vectors_path = argv[++i];
		} else if (strcmp(argv[i], "--witness") == 0 && i + 1 < argc) {
			witness_case = argv[++i];
		} else {
			fprintf(stderr, "Usage: %s [--self-test] [--vectors <json>] [--witness B1..B8]\n", argv[0]);
			return 2;
		}
	}

	if (witness_case) {
		return run_witness(witness_case);
	}
	if (do_self_test && run_self_test() != 0) {
		return 1;
	}
	if (vectors_path) {
		return run_vectors(vectors_path);
	}
	return 0;
}
