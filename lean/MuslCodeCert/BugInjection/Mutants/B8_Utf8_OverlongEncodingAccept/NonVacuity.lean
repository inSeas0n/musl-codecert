import MuslCodeCert.Spec.M1IconvUtf8
import MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept.Witness

namespace MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept

open MuslCodeCert.Spec.M1IconvUtf8

theorem clean_accepts_valid_utf8 :
    utf8DecodeValid witnessLen validB0 validB1 validB2 witnessB3 = true := rfl

theorem clean_rejects_overlong_utf8 :
    utf8DecodeValid witnessLen witnessB0 witnessB1 witnessB2 witnessB3 = false := rfl

theorem buggy_accepts_overlong_utf8 :
    utf8DecodeBuggy witnessLen witnessB0 witnessB1 witnessB2 witnessB3 = true := rfl

end MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept
