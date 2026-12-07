import ProvableZdr.Gate.Contracts.CallSetup.CallForm

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Use the measured block's guard at the concrete instruction, including
the additional target check on an indirect CALL. -/
private def liftedCall (pc : BitVec 64) (form : CallForm) (loc : Control.Location)
    (control : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (ghost : gateCallLength pc.toNat = some form.length)
    (encoded : ∀ x ∈ codeRange pc form.encoding, x ∈ Img.code)
    (accepted : refusalFree form.encoding = true) (valid : form.directTargetValid pc)
    (find : Control.locate pc = some loc)
    (node : ∀ s, Control.guards pc s loc.body → form.guard pc s) : GateCallSite :=
  ⟨pc,form,control,ghost,encoded,accepted,valid,by
    intro s gate atPC i
    have g := gate.pre (loc := loc) (atPC.symm ▸ find) i
    rw [atPC] at g
    exact node _ g⟩

local macro "call_node " h:term "," depth:num "," indirect:num : term => do
  let mut g := h
  for _ in [:depth.getNat] do g ← `(($g).2)
  let checked ← `((($g).1 rfl).1)
  if indirect.getNat == 0 then pure checked else `(($checked).1)

local macro "call_row " pc:num "," form:term "," fn:term "," place:term "," block:num "," idx:num "," body:term "," depth:num "," indirect:num : term =>
  `(liftedCall $pc $form ⟨⟨$fn,$place⟩,$block,$idx,($body $place)⟩
      (by decide +kernel) (by decide +kernel)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (CallForm.length $form) <;> decide +kernel)
      (by decide +kernel) (by first | trivial | change _ < LinuxUserProofs.Memory.userLimit; decide +kernel)
      (by kernel_rfl) (by intro s g; exact call_node g,$depth,$indirect))

private noncomputable def rows00 : List GateCallSite := [
  call_row 0x40000a,(.relative 0x971),Img.Fn.f_400000.fn,Img.place_f_400000,0,2,Img.Fn.f_400000.b0,5,0,
  call_row 0x400020,(.relative 0x117b),Img.Fn.f_400014.fn,Img.place_f_400014,0,3,Img.Fn.f_400014.b0,7,0,
  call_row 0x40003e,(.relative 0x4),Img.Fn.f_400014.fn,Img.place_f_400014,3,11,Img.Fn.f_400014.b3,1,0,
  call_row 0x40008a,(.relative 0x561),Img.Fn.f_400083.fn,Img.place_f_400083,0,1,Img.Fn.f_400083.b0,3,0,
  call_row 0x40008f,(.relative 0xffffffb3),Img.Fn.f_400083.fn,Img.place_f_400083,1,2,Img.Fn.f_400083.b1,1,0,
  call_row 0x4003f1,(.relative 0xfffffc8d),Img.Fn.f_4003f0.fn,Img.place_f_4003f0,0,1,Img.Fn.f_4003f0.b0,3,0,
  call_row 0x40041a,(.relative 0xfffffe61),Img.Fn.f_400400.fn,Img.place_f_400400,1,12,Img.Fn.f_400400.b1,3,0,
  call_row 0x400446,(.relative 0xfffffe15),Img.Fn.f_400400.fn,Img.place_f_400400,2,22,Img.Fn.f_400400.b2,17,0]

private noncomputable def rows01 : List GateCallSite := [
  call_row 0x4004c7,(.relative 0xfffffd54),Img.Fn.f_400400.fn,Img.place_f_400400,16,64,Img.Fn.f_400400.b16,2,0,
  call_row 0x400518,(.relative 0xfffffca3),Img.Fn.f_400510.fn,Img.place_f_400510,0,4,Img.Fn.f_400510.b0,9,0,
  call_row 0x400542,(.relative 0xfffffc99),Img.Fn.f_400510.fn,Img.place_f_400510,2,13,Img.Fn.f_400510.b2,8,0,
  call_row 0x40057f,(.relative 0xfffffbdc),Img.Fn.f_400560.fn,Img.place_f_400560,1,8,Img.Fn.f_400560.b1,7,0,
  call_row 0x4005ab,(.relative 0xfffffb10),Img.Fn.f_400560.fn,Img.place_f_400560,5,19,Img.Fn.f_400560.b5,7,0,
  call_row 0x4005cb,(.relative 0xfffffc50),Img.Fn.f_400560.fn,Img.place_f_400560,9,29,Img.Fn.f_400560.b9,3,0,
  call_row 0x400623,(.relative 0xfffffc58),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,3,13,Img.Fn.f_4005f0.b3,3,0,
  call_row 0x400643,(.relative 0xfffffc18),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,4,18,Img.Fn.f_4005f0.b4,7,0]

private noncomputable def rows02 : List GateCallSite := [
  call_row 0x4006a7,(.relative 0xfffffb74),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,13,44,Img.Fn.f_4005f0.b13,1,0,
  call_row 0x4006f7,(.relative 0xfffffb24),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,20,61,Img.Fn.f_4005f0.b20,1,0,
  call_row 0x4008c9,(.relative 0xfffffb02),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,24,128,Img.Fn.f_4005f0.b24,1,0,
  call_row 0x4008d6,(.relative 0xfffff945),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,26,132,Img.Fn.f_4005f0.b26,3,0,
  call_row 0x400900,(.relative 0xfffffacb),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,30,142,Img.Fn.f_4005f0.b30,1,0,
  call_row 0x400951,(.relative 0xfffff9da),Img.Fn.f_4005f0.fn,Img.place_f_4005f0,36,157,Img.Fn.f_4005f0.b36,9,0,
  call_row 0x400990,(.relative 0xfffff9db),Img.Fn.f_400980.fn,Img.place_f_400980,1,8,Img.Fn.f_400980.b1,1,0,
  call_row 0x4009e9,(.relative 0xfffff6d2),Img.Fn.f_400980.fn,Img.place_f_400980,6,30,Img.Fn.f_400980.b6,7,0]

private noncomputable def rows03 : List GateCallSite := [
  call_row 0x400a4b,(.relative 0xfffff670),Img.Fn.f_400980.fn,Img.place_f_400980,13,52,Img.Fn.f_400980.b13,7,0,
  call_row 0x400a6c,(.relative 0xfffff7af),Img.Fn.f_400980.fn,Img.place_f_400980,17,60,Img.Fn.f_400980.b17,3,0,
  call_row 0x400a7a,(.relative 0xfffff861),Img.Fn.f_400980.fn,Img.place_f_400980,19,63,Img.Fn.f_400980.b19,1,0,
  call_row 0x400a88,(.relative 0xfffff903),Img.Fn.f_400980.fn,Img.place_f_400980,21,66,Img.Fn.f_400980.b21,1,0,
  call_row 0x400aa7,(.relative 0xfffffa64),Img.Fn.f_400980.fn,Img.place_f_400980,24,73,Img.Fn.f_400980.b24,5,0,
  call_row 0x400ab7,(.relative 0xfffffaa4),Img.Fn.f_400980.fn,Img.place_f_400980,26,77,Img.Fn.f_400980.b26,3,0,
  call_row 0x400ac9,(.relative 0xfffffa42),Img.Fn.f_400980.fn,Img.place_f_400980,28,81,Img.Fn.f_400980.b28,3,0,
  call_row 0x400b79,(.relative 0xfffff542),Img.Fn.f_400980.fn,Img.place_f_400980,32,105,Img.Fn.f_400980.b32,7,0]

private noncomputable def rows04 : List GateCallSite := [
  call_row 0x400ceb,(.relative 0xfffff3d0),Img.Fn.f_400980.fn,Img.place_f_400980,66,181,Img.Fn.f_400980.b66,7,0,
  call_row 0x400d48,(.relative 0xfffff2c7),Img.Fn.f_400980.fn,Img.place_f_400980,74,201,Img.Fn.f_400980.b74,9,0,
  call_row 0x400d8b,(.relative 0xfffff3d0),Img.Fn.f_400980.fn,Img.place_f_400980,77,214,Img.Fn.f_400980.b77,7,0,
  call_row 0x400dbe,(.relative 0xfffff251),Img.Fn.f_400980.fn,Img.place_f_400980,81,224,Img.Fn.f_400980.b81,9,0,
  call_row 0x400e45,(.relative 0xfffff1ca),Img.Fn.f_400980.fn,Img.place_f_400980,90,257,Img.Fn.f_400980.b90,9,0,
  call_row 0x400e66,(.relative 0xfffff2f5),Img.Fn.f_400980.fn,Img.place_f_400980,92,263,Img.Fn.f_400980.b92,7,0,
  call_row 0x400e9d,(.relative 0xfffff172),Img.Fn.f_400980.fn,Img.place_f_400980,96,275,Img.Fn.f_400980.b96,9,0,
  call_row 0x400eca,(.relative 0xfffff145),Img.Fn.f_400980.fn,Img.place_f_400980,99,284,Img.Fn.f_400980.b99,9,0]

private noncomputable def rows05 : List GateCallSite := [
  call_row 0x400f56,(.relative 0xfffff3d5),Img.Fn.f_400980.fn,Img.place_f_400980,108,319,Img.Fn.f_400980.b108,7,0,
  call_row 0x400f7d,(.relative 0xfffff1de),Img.Fn.f_400980.fn,Img.place_f_400980,111,327,Img.Fn.f_400980.b111,7,0,
  call_row 0x400fce,(.relative 0xfffff041),Img.Fn.f_400980.fn,Img.place_f_400980,116,342,Img.Fn.f_400980.b116,9,0,
  call_row 0x400fdc,(.relative 0xfffff3cf),Img.Fn.f_400980.fn,Img.place_f_400980,118,345,Img.Fn.f_400980.b118,1,0,
  call_row 0x40107b,(.relative 0xfffff0e0),Img.Fn.f_400980.fn,Img.place_f_400980,128,382,Img.Fn.f_400980.b128,10,0,
  call_row 0x40116a,(.relative 0xffffeff1),Img.Fn.f_400980.fn,Img.place_f_400980,139,439,Img.Fn.f_400980.b139,10,0,
  call_row 0x40117e,(.relative 0x4cbd),Img.Fn.f_400980.fn,Img.place_f_400980,141,444,Img.Fn.f_400980.b141,7,0,
  call_row 0x40118d,(.relative 0x4cae),Img.Fn.f_400980.fn,Img.place_f_400980,142,448,Img.Fn.f_400980.b142,7,0]

private noncomputable def rows06 : List GateCallSite := [
  call_row 0x401256,(.relative 0x2fbfffe5),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,5,41,Img.Fn.f_4011a0.b5,21,0,
  call_row 0x401319,(.relative 0x2fc00062),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,15,83,Img.Fn.f_4011a0.b15,21,0,
  call_row 0x401335,(.relative 0x523e),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,17,88,Img.Fn.f_4011a0.b17,3,0,
  call_row 0x401398,(.relative 0x2fbffea3),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,20,105,Img.Fn.f_4011a0.b20,17,0,
  call_row 0x401453,(.relative 0xffffece8),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,29,145,Img.Fn.f_4011a0.b29,3,0,
  call_row 0x401547,(.relative 0xffd004a4),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,31,171,Img.Fn.f_4011a0.b31,30,0,
  call_row 0x40191a,(.relative 0xffd003f1),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,36,292,Img.Fn.f_4011a0.b36,37,0,
  call_row 0x40194a,(.throughRip 0x5998),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,38,303,Img.Fn.f_4011a0.b38,7,1]

private noncomputable def rows07 : List GateCallSite := [
  call_row 0x401bed,(.throughRip 0x56f5),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,40,390,Img.Fn.f_4011a0.b40,19,1,
  call_row 0x401c08,(.throughRip 0x56da),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,41,394,Img.Fn.f_4011a0.b41,7,1,
  call_row 0x401efb,(.relative 0xffcff8d0),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,46,495,Img.Fn.f_4011a0.b46,37,0,
  call_row 0x401f30,(.throughRip 0x53b2),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,48,506,Img.Fn.f_4011a0.b48,7,1,
  call_row 0x402288,(.relative 0xffd04533),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,50,609,Img.Fn.f_4011a0.b50,36,0,
  call_row 0x402647,(.relative 0xffcff6c4),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,54,729,Img.Fn.f_4011a0.b54,37,0,
  call_row 0x40267c,(.throughRip 0x4c66),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,56,740,Img.Fn.f_4011a0.b56,7,1,
  call_row 0x402bfc,(.throughRip 0x46f6),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,63,946,Img.Fn.f_4011a0.b63,10,1]

private noncomputable def rows08 : List GateCallSite := [
  call_row 0x402c16,(.relative 0xffffd4e5),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,64,950,Img.Fn.f_4011a0.b64,6,0,
  call_row 0x402c2e,(.relative 0xffffd4cd),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,66,955,Img.Fn.f_4011a0.b66,3,0,
  call_row 0x402c3f,(.relative 0xffffd4bc),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,68,959,Img.Fn.f_4011a0.b68,3,0,
  call_row 0x402c62,(.throughRip 0x4690),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,70,967,Img.Fn.f_4011a0.b70,11,1,
  call_row 0x402d35,(.throughRip 0x45ad),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,77,1015,Img.Fn.f_4011a0.b77,7,1,
  call_row 0x402d90,(.throughRip 0x4562),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,78,1029,Img.Fn.f_4011a0.b78,22,1,
  call_row 0x402df9,(.relative 0x35b2),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,79,1041,Img.Fn.f_4011a0.b79,16,0,
  call_row 0x402e47,(.relative 0x3564),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,82,1054,Img.Fn.f_4011a0.b82,13,0]

private noncomputable def rows09 : List GateCallSite := [
  call_row 0x402e68,(.relative 0x36b3),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,84,1060,Img.Fn.f_4011a0.b84,7,0,
  call_row 0x402e89,(.relative 0x3522),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,86,1066,Img.Fn.f_4011a0.b86,7,0,
  call_row 0x402eab,(.relative 0x3670),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,88,1072,Img.Fn.f_4011a0.b88,7,0,
  call_row 0x402efc,(.relative 0xffffd1df),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,90,1083,Img.Fn.f_4011a0.b90,13,0,
  call_row 0x402f52,(.relative 0x3359),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,93,1095,Img.Fn.f_4011a0.b93,9,0,
  call_row 0x402f84,(.relative 0x30d7),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,96,1102,Img.Fn.f_4011a0.b96,5,0,
  call_row 0x402fd3,(.relative 0x32d8),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,100,1115,Img.Fn.f_4011a0.b100,5,0,
  call_row 0x403005,(.relative 0x3056),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,103,1122,Img.Fn.f_4011a0.b103,5,0]

private noncomputable def rows10 : List GateCallSite := [
  call_row 0x40304d,(.relative 0x32be),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,107,1133,Img.Fn.f_4011a0.b107,5,0,
  call_row 0x40309a,(.throughRip 0x4248),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,111,1146,Img.Fn.f_4011a0.b111,5,1,
  call_row 0x40313f,(.throughRip 0x41b3),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,121,1183,Img.Fn.f_4011a0.b121,9,1,
  call_row 0x4031bd,(.throughRip 0x412d),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,123,1199,Img.Fn.f_4011a0.b123,7,1,
  call_row 0x4031e9,(.relative 0xffffcf72),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,126,1207,Img.Fn.f_4011a0.b126,7,0,
  call_row 0x4032ad,(.relative 0xffffcf6e),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,134,1242,Img.Fn.f_4011a0.b134,1,0,
  call_row 0x403379,(.relative 0xffffcde2),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,145,1286,Img.Fn.f_4011a0.b145,7,0,
  call_row 0x403409,(.relative 0xffffce12),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,153,1317,Img.Fn.f_4011a0.b153,1,0]

private noncomputable def rows11 : List GateCallSite := [
  call_row 0x40342c,.throughR12,Img.Fn.f_4011a0.fn,Img.place_f_4011a0,155,1325,Img.Fn.f_4011a0.b155,9,1,
  call_row 0x403444,.throughR12,Img.Fn.f_4011a0.fn,Img.place_f_4011a0,156,1329,Img.Fn.f_4011a0.b156,7,1,
  call_row 0x4034ee,(.relative 0x1fbfdf2d),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,157,1350,Img.Fn.f_4011a0.b157,29,0,
  call_row 0x4035f6,(.relative 0x1fbfdc25),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,158,1380,Img.Fn.f_4011a0.b158,40,0,
  call_row 0x4036db,(.relative 0xffffcc30),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,162,1423,Img.Fn.f_4011a0.b162,11,0,
  call_row 0x4037a5,(.relative 0xffffca56),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,173,1462,Img.Fn.f_4011a0.b173,1,0,
  call_row 0x4037d9,(.relative 0xffffca42),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,177,1472,Img.Fn.f_4011a0.b177,1,0,
  call_row 0x4037fd,(.relative 0xffffca1e),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,180,1479,Img.Fn.f_4011a0.b180,1,0]

private noncomputable def rows12 : List GateCallSite := [
  call_row 0x403821,(.relative 0xffffc9fa),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,183,1486,Img.Fn.f_4011a0.b183,1,0,
  call_row 0x403849,(.relative 0xffffcae2),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,186,1494,Img.Fn.f_4011a0.b186,7,0,
  call_row 0x403860,(.relative 0xffffca1b),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,189,1500,Img.Fn.f_4011a0.b189,3,0,
  call_row 0x403895,(.relative 0xffffc9c6),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,192,1509,Img.Fn.f_4011a0.b192,7,0,
  call_row 0x4038d7,(.relative 0xffffc7e4),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,195,1521,Img.Fn.f_4011a0.b195,7,0,
  call_row 0x40390a,(.throughRip 0x39e8),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,198,1531,Img.Fn.f_4011a0.b198,9,1,
  call_row 0x403954,(.relative 0xffffc767),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,201,1542,Img.Fn.f_4011a0.b201,7,0,
  call_row 0x40399c,(.relative 0xffffc8df),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,207,1558,Img.Fn.f_4011a0.b207,3,0]

private noncomputable def rows13 : List GateCallSite := [
  call_row 0x4039c2,(.relative 0xffffc899),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,208,1563,Img.Fn.f_4011a0.b208,7,0,
  call_row 0x403a28,(.relative 0xffffc7f3),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,217,1589,Img.Fn.f_4011a0.b217,1,0,
  call_row 0x403a64,(.relative 0xffffc997),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,223,1603,Img.Fn.f_4011a0.b223,3,0,
  call_row 0x403af3,(.relative 0x2a88),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,224,1627,Img.Fn.f_4011a0.b224,40,0,
  call_row 0x403fac,(.relative 0x1fbfd46f),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,228,1824,Img.Fn.f_4011a0.b228,104,0,
  call_row 0x40413d,(.relative 0x1fbfd2de),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,229,1883,Img.Fn.f_4011a0.b229,69,0,
  call_row 0x4042d7,(.relative 0x1fbfd144),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,230,1943,Img.Fn.f_4011a0.b230,71,0,
  call_row 0x4043d8,(.relative 0x1fbfce43),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,231,1973,Img.Fn.f_4011a0.b231,42,0]

private noncomputable def rows14 : List GateCallSite := [
  call_row 0x404467,(.relative 0xffffbd14),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,235,2002,Img.Fn.f_4011a0.b235,5,0,
  call_row 0x40448a,(.relative 0xffffbcf1),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,238,2010,Img.Fn.f_4011a0.b238,5,0,
  call_row 0x4044ad,(.relative 0xffffbcce),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,241,2018,Img.Fn.f_4011a0.b241,5,0,
  call_row 0x4044cd,(.relative 0xffffbdee),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,243,2025,Img.Fn.f_4011a0.b243,9,0,
  call_row 0x4044ed,(.relative 0xffffbdae),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,245,2032,Img.Fn.f_4011a0.b245,9,0,
  call_row 0x404520,(.relative 0xffffbbfb),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,247,2039,Img.Fn.f_4011a0.b247,7,0,
  call_row 0x404553,(.relative 0xffffbbc8),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,249,2046,Img.Fn.f_4011a0.b249,7,0,
  call_row 0x404586,(.relative 0xffffbb95),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,251,2053,Img.Fn.f_4011a0.b251,7,0]

private noncomputable def rows15 : List GateCallSite := [
  call_row 0x4045bb,(.relative 0xffffbb60),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,253,2061,Img.Fn.f_4011a0.b253,9,0,
  call_row 0x4045f0,(.relative 0xffffbb2b),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,255,2069,Img.Fn.f_4011a0.b255,9,0,
  call_row 0x4046ae,(.relative 0xffffbb8d),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,257,2088,Img.Fn.f_4011a0.b257,20,0,
  call_row 0x40484b,(.relative 0x1fbfc9d0),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,259,2150,Img.Fn.f_4011a0.b259,87,0,
  call_row 0x404a15,(.relative 0x1fbfc806),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,262,2221,Img.Fn.f_4011a0.b262,74,0,
  call_row 0x404c69,(.relative 0x1962),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,268,2322,Img.Fn.f_4011a0.b268,3,0,
  call_row 0x404d4c,(.relative 0x2fbfc4ef),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,270,2355,Img.Fn.f_4011a0.b270,51,0,
  call_row 0x404f19,(.relative 0x1fbfc302),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,273,2410,Img.Fn.f_4011a0.b273,26,0]

private noncomputable def rows16 : List GateCallSite := [
  call_row 0x4051b9,(.relative 0x1fbfc062),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,276,2501,Img.Fn.f_4011a0.b276,100,0,
  call_row 0x405720,(.relative 0x71b),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,281,2695,Img.Fn.f_4011a0.b281,7,0,
  call_row 0x40572f,(.relative 0x70c),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,282,2699,Img.Fn.f_4011a0.b282,7,0,
  call_row 0x405781,(.relative 0xffffa93a),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,285,2715,Img.Fn.f_4011a0.b285,7,0,
  call_row 0x4057d6,(.relative 0xffffac25),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,293,2736,Img.Fn.f_4011a0.b293,3,0,
  call_row 0x405d69,(.relative 0xffffa692),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,308,2964,Img.Fn.f_4011a0.b308,3,0,
  call_row 0x405da4,(.relative 0x97),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,314,2979,Img.Fn.f_4011a0.b314,7,0,
  call_row 0x405dcd,(.relative 0xffffa38e),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,317,2987,Img.Fn.f_4011a0.b317,8,0]

private noncomputable def rows17 : List GateCallSite := [
  call_row 0x405de0,(.relative 0xffffa56b),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,320,2991,Img.Fn.f_4011a0.b320,1,0,
  call_row 0x405df0,(.relative 0xffffa3ab),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,322,2993,Img.Fn.f_4011a0.b322,1,0,
  call_row 0x405dfc,(.relative 0x48),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,324,2996,Img.Fn.f_4011a0.b324,3,0,
  call_row 0x405e04,(.relative 0x40),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,325,2998,Img.Fn.f_4011a0.b325,3,0,
  call_row 0x405e1a,(.relative 0x21),Img.Fn.f_4011a0.fn,Img.place_f_4011a0,326,3003,Img.Fn.f_4011a0.b326,9,0,
  call_row 0x405e23,(.relative 0x8),Img.Fn.f_405e1f.fn,Img.place_f_405e1f,0,2,Img.Fn.f_405e1f.b0,5,0,
  call_row 0x405e34,(.relative 0xffffa5b7),Img.Fn.f_405e30.fn,Img.place_f_405e30,0,2,Img.Fn.f_405e30.b0,5,0,
  call_row 0x405e44,(.relative 0xffffffe7),Img.Fn.f_405e40.fn,Img.place_f_405e40,0,2,Img.Fn.f_405e40.b0,5,0]

private noncomputable def rows18 : List GateCallSite := [
  call_row 0x405e4d,(.relative 0xffffffde),Img.Fn.f_405e49.fn,Img.place_f_405e49,0,2,Img.Fn.f_405e49.b0,5,0,
  call_row 0x405e64,(.relative 0xffffffc7),Img.Fn.f_405e60.fn,Img.place_f_405e60,0,2,Img.Fn.f_405e60.b0,5,0,
  call_row 0x405f35,(.relative 0xd6),Img.Fn.f_405e70.fn,Img.place_f_405e70,16,53,Img.Fn.f_405e70.b16,9,0,
  call_row 0x405f6f,(.relative 0x9c),Img.Fn.f_405e70.fn,Img.place_f_405e70,20,68,Img.Fn.f_405e70.b20,9,0,
  call_row 0x405fa8,(.relative 0x63),Img.Fn.f_405e70.fn,Img.place_f_405e70,24,85,Img.Fn.f_405e70.b24,9,0,
  call_row 0x405ffd,(.relative 0xfffffe5e),Img.Fn.f_405e70.fn,Img.place_f_405e70,34,111,Img.Fn.f_405e70.b34,1,0,
  call_row 0x406055,(.relative 0xfffffde6),Img.Fn.f_406010.fn,Img.place_f_406010,5,23,Img.Fn.f_406010.b5,9,0,
  call_row 0x406073,(.relative 0xfffffdf8),Img.Fn.f_406060.fn,Img.place_f_406060,0,7,Img.Fn.f_406060.b0,15,0]

private noncomputable def rows19 : List GateCallSite := [
  call_row 0x40629e,(.relative 0xfffffb9d),Img.Fn.f_406060.fn,Img.place_f_406060,59,154,Img.Fn.f_406060.b59,1,0,
  call_row 0x4062bd,(.relative 0xfffffbae),Img.Fn.f_4062b0.fn,Img.place_f_4062b0,0,4,Img.Fn.f_4062b0.b0,9,0,
  call_row 0x406320,(.relative 0xfffffb4b),Img.Fn.f_406310.fn,Img.place_f_406310,0,6,Img.Fn.f_406310.b0,13,0,
  call_row 0x40639c,(.relative 0xfffffa9f),Img.Fn.f_406310.fn,Img.place_f_406310,13,46,Img.Fn.f_406310.b13,1,0,
  call_row 0x4063c6,(.relative 0x45),Img.Fn.f_4063b0.fn,Img.place_f_4063b0,0,9,Img.Fn.f_4063b0.b0,19,0,
  call_row 0x4063f0,(.throughRip 0xef2),Img.Fn.f_4063b0.fn,Img.place_f_4063b0,5,24,Img.Fn.f_4063b0.b5,7,1,
  call_row 0x406536,(.relative 0xfffffed5),Img.Fn.f_406520.fn,Img.place_f_406520,0,9,Img.Fn.f_406520.b0,19,0,
  call_row 0x406560,(.throughRip 0xd82),Img.Fn.f_406520.fn,Img.place_f_406520,5,24,Img.Fn.f_406520.b5,7,1]

private noncomputable def rows20 : List GateCallSite := [
  call_row 0x406579,(.relative 0xfffff8a1),Img.Fn.f_406578.fn,Img.place_f_406578,0,1,Img.Fn.f_406578.b0,3,0,
  call_row 0x40659f,(.relative 0x2fbfaddc),Img.Fn.f_406580.fn,Img.place_f_406580,1,9,Img.Fn.f_406580.b1,6,0,
  call_row 0x4065b6,(.relative 0xfffff885),Img.Fn.f_406580.fn,Img.place_f_406580,4,17,Img.Fn.f_406580.b4,5,0,
  call_row 0x4065c0,(.relative 0xffffffb3),Img.Fn.f_406580.fn,Img.place_f_406580,5,19,Img.Fn.f_406580.b5,3,0,
  call_row 0x406789,(.relative 0x92),Img.Fn.f_406720.fn,Img.place_f_406720,5,34,Img.Fn.f_406720.b5,5,0]

/-- The measured direct, RIP-indirect and R12 gate calls. -/
noncomputable def gateCallSites : List GateCallSite :=
  rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20

end ProvableZdr.Gate.Proof.CallSetup
