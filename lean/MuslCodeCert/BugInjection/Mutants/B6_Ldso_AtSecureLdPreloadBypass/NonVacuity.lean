import MuslCodeCert.Spec.M4LdsoDns
import MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass.Witness

namespace MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass

open MuslCodeCert.Spec.M4LdsoDns

theorem clean_allows_unprivileged_preload :
    ldsoEffPreload witnessAux0Mask witnessUid validEuid witnessGid witnessEgid validAtSecure true = true := rfl

theorem clean_scrubs_atsecure_preload :
    ldsoEffPreload witnessAux0Mask witnessUid witnessEuid witnessGid witnessEgid witnessAtSecure true = false := rfl

theorem buggy_bypasses_atsecure_preload :
    ldsoEffPreloadBuggy witnessAux0Mask witnessUid witnessEuid witnessGid witnessEgid witnessAtSecure true = true := rfl

end MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass
