import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrActivation
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostTag
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostBounds
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostStores
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostReturn

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc

/-- The measured byte-string decoder returns a bounded slice or a null output word. -/
theorem bstrMaxLegP (head : MapMaxDraft.HeadLegP) : BstrMaxLegP :=
  Bstr.leg_of_cases {
    s325 := Bstr.s325
    s329 := Bstr.s329
    s32b := Bstr.s32b
    s330 := Bstr.s330
    s332 := Bstr.s332
    s334 := Bstr.s334
    s339 := Bstr.s339
    s33b := Bstr.s33b
    s340 := Bstr.s340
    s346 := Bstr.s346
    s348 := Bstr.s348
    s34c := Bstr.s34c
    s34e := Bstr.s34e
    s351 := Bstr.s351
    s358 := Bstr.s358
    s35c := Bstr.s35c
    s35d := Bstr.s35d
    s35f := Bstr.s35f
    s360 := Bstr.s360
    s364 := Bstr.s364
    s368 := Bstr.s368
    s36b := Bstr.s36b
    s36e := Bstr.s36e
    s371 := Bstr.s371
    s373 := Bstr.s373
    s377 := Bstr.s377
    s379 := Bstr.s379
    s37c := Bstr.s37c
    s37f := Bstr.s37f
    s381 := Bstr.s381
    s384 := Bstr.s384
    s386 := Bstr.s386
    s389 := Bstr.s389
    s38d := Bstr.s38d
    s390 := Bstr.s390
    s394 := Bstr.s394
    s398 := Bstr.s398
    s399 := Bstr.s399
    s39b := Bstr.s39b
  } head

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
