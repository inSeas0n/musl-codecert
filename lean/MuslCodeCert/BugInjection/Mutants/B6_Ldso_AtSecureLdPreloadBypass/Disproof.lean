import MuslCodeCert.Spec.M4LdsoDns
import MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass.Witness
import MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass.NonVacuity

namespace MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M4LdsoDns

theorem buggy_not_safe :
    ¬LdsoAtSecureSafe witnessAux0Mask witnessUid witnessEuid witnessGid witnessEgid witnessAtSecure
      (ldsoEffPreloadBuggy witnessAux0Mask witnessUid witnessEuid witnessGid witnessEgid witnessAtSecure true)
      (ldsoEffLibpathBuggy witnessAux0Mask witnessUid witnessEuid witnessGid witnessEgid witnessAtSecure true) := by
  intro hSafe
  have hTrig : witnessAux0Mask ≠ 0x7800 ∨ witnessUid ≠ witnessEuid ∨
      witnessGid ≠ witnessEgid ∨ witnessAtSecure ≠ 0 :=
    Or.inr (Or.inr (Or.inr (by decide)))
  have hRes := hSafe hTrig
  exact Bool.noConfusion hRes.1

end MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass
