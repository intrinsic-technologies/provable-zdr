import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrMaxWalk
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxStatement

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup
open MapMaxDraft

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-- Execute a measured instruction after the nested head decoder returns. -/
def PostStep (p : B2) (next : Env → KernelState → Prop) : Prop :=
  ∀ {E : Env} {h w g x y i es}, E.Ok → Invariant installed h x w → Control.selected x →
    Control.MachineControl g y → Engine.step P x (.run i) = .next y es → p.holds E x →
    KernelTables x y ∧ next E y

abbrev Advance (p q : B2) : Prop := PostStep p (fun E y => q.holds E y)

abbrev Fork (p yes no : B2) : Prop :=
  PostStep p (fun E y => yes.holds E y ∨ no.holds E y)

/-- The contract at either return, for the arguments of the outer call. -/
def Returned (E : Env) (u : KernelState) : Prop :=
  CalleeSaved E.a u ∧ FrameK E.a u E.o 16 E.d 0x1000 ∧
    ((∃ n p, CborHead E.raw E.pos 2 = some (n, p) ∧ n ≤ 0x3000 ∧ p + n ≤ E.raw.size ∧
        wordAt u E.o (E.b + p) ∧ wordAt u (E.o + 8) n ∧ DecAt u E.d E.b E.raw (p + n)) ∨
      wordAt u E.o 0)

def ReturnStep (p : B2) : Prop :=
  ∀ {E : Env} {h w x y i es}, E.Ok → Invariant installed h x w → Control.selected x →
    p.holds E x → Engine.step P x (.run i) = .next y es →
    y.external = x.external → y.regValue .rsp = E.a.regValue .rsp → Returned E y

/-- The post-head control-flow edges. The two bounds guards have only a fallthrough
under the predecessor's facts. The two RETs yield the same caller contract. -/
structure PostCases : Prop where
  s325 : Advance .p325 .p329
  s329 : Fork .p329 .p332 .p32b
  s32b : Advance .p32b .p330
  s330 : Advance .p330 .p34e
  s332 : Advance .p332 .p334
  s334 : Advance .p334 .p339
  s339 : Fork .p339 .p34e .p33b
  s33b : Advance .p33b .p340
  s340 : Advance .p340 .p346
  s346 : Fork .p346 .p360 .p348
  s348 : Advance .p348 .p34c
  s34c : Advance .p34c .p351
  s34e : Advance .p34e .p351
  s351 : Advance .p351 .p358
  s358 : Advance .p358 .p35c
  s35c : Advance .p35c .p35d
  s35d : Advance .p35d .p35f
  s35f : ReturnStep .p35f
  s360 : Advance .p360 .p364
  s364 : Advance .p364 .p368
  s368 : Advance .p368 .p36b
  s36b : Advance .p36b .p36e
  s36e : Advance .p36e .p371
  s371 : Fork .p371 .p379 .p373
  s373 : Advance .p373 .p377
  s377 : Advance .p377 .p351
  s379 : Advance .p379 .p37c
  s37c : Advance .p37c .p37f
  s37f : Advance .p37f .p381
  s381 : Advance .p381 .p384
  s384 : Advance .p384 .p386
  s386 : Advance .p386 .p389
  s389 : Advance .p389 .p38d
  s38d : Advance .p38d .p390
  s390 : Advance .p390 .p394
  s394 : Advance .p394 .p398
  s398 : Advance .p398 .p399
  s399 : Advance .p399 .p39b
  s39b : ReturnStep .p39b

scoped macro "reg% " e:term:max n:num : term =>
  `(($e).agrees.agree (.reg $n) (of_decide_eq_true rfl) rfl)

scoped macro "kept% " e:term:max k:term:max : term =>
  `(Kp.of_agree ($e).agrees $k (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl))

scoped macro "base% " e:term:max b:term:max g:term:max : term =>
  `(BaseC.same $b (reg% $e 4) (reg% $e 3) (reg% $e 14) $g)

scoped macro "mid% " e:term:max b:term:max g:term:max : term =>
  `(Mid.same $b (reg% $e 4) (reg% $e 3) (reg% $e 14) (reg% $e 0) $g)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
