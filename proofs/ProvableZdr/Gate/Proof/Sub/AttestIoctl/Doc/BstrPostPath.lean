import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrCallFrame

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs

private def stages : List B2 :=
  [.p325, .p329, .p32b, .p330, .p332, .p334, .p339, .p33b, .p340, .p346, .p348, .p34c,
   .p34e, .p351, .p358, .p35c, .p35d, .p35f, .p360, .p364, .p368, .p36b, .p36e, .p371,
   .p373, .p377, .p379, .p37c, .p37f, .p381, .p384, .p386, .p389, .p38d,
   .p390, .p394, .p398, .p399, .p39b]

private def stageAt (pc : BitVec 64) : Option B2 := stages.find? (fun q => q.pc == pc)

private theorem stageAt_pc (q : B2) : stageAt q.pc = some q := by cases q <;> rfl

theorem B2.pc_inj {p q : B2} (same : p.pc = q.pc) : p = q :=
  Option.some.inj ((stageAt_pc p).symm.trans ((congrArg stageAt same).trans (stageAt_pc q)))

private theorem typed_next (proved : PostCases) {E : Env} {h w g x y i es} (ok : E.Ok)
    (inv : Invariant installed h x w) (on : Control.selected x) (my : Control.MachineControl g y)
    (step : Engine.step P x (.run i) = .next y es) (p : B2) (noErr : p ≠ .p35f)
    (noOk : p ≠ .p39b) (src : p.holds E x) : ∃ q : B2, q.holds E y := by
  cases p
  case p325 => exact ⟨_,(proved.s325 ok inv on my step src).2⟩
  case p329 =>
    rcases (proved.s329 ok inv on my step src).2 with yes | no
    · exact ⟨_,yes⟩
    · exact ⟨_,no⟩
  case p32b => exact ⟨_,(proved.s32b ok inv on my step src).2⟩
  case p330 => exact ⟨_,(proved.s330 ok inv on my step src).2⟩
  case p332 => exact ⟨_,(proved.s332 ok inv on my step src).2⟩
  case p334 => exact ⟨_,(proved.s334 ok inv on my step src).2⟩
  case p339 =>
    rcases (proved.s339 ok inv on my step src).2 with yes | no
    · exact ⟨_,yes⟩
    · exact ⟨_,no⟩
  case p33b => exact ⟨_,(proved.s33b ok inv on my step src).2⟩
  case p340 => exact ⟨_,(proved.s340 ok inv on my step src).2⟩
  case p346 =>
    rcases (proved.s346 ok inv on my step src).2 with yes | no
    · exact ⟨_,yes⟩
    · exact ⟨_,no⟩
  case p348 => exact ⟨_,(proved.s348 ok inv on my step src).2⟩
  case p34c => exact ⟨_,(proved.s34c ok inv on my step src).2⟩
  case p34e => exact ⟨_,(proved.s34e ok inv on my step src).2⟩
  case p351 => exact ⟨_,(proved.s351 ok inv on my step src).2⟩
  case p358 => exact ⟨_,(proved.s358 ok inv on my step src).2⟩
  case p35c => exact ⟨_,(proved.s35c ok inv on my step src).2⟩
  case p35d => exact ⟨_,(proved.s35d ok inv on my step src).2⟩
  case p35f => contradiction
  case p360 => exact ⟨_,(proved.s360 ok inv on my step src).2⟩
  case p364 => exact ⟨_,(proved.s364 ok inv on my step src).2⟩
  case p368 => exact ⟨_,(proved.s368 ok inv on my step src).2⟩
  case p36b => exact ⟨_,(proved.s36b ok inv on my step src).2⟩
  case p36e => exact ⟨_,(proved.s36e ok inv on my step src).2⟩
  case p371 =>
    rcases (proved.s371 ok inv on my step src).2 with yes | no
    · exact ⟨_,yes⟩
    · exact ⟨_,no⟩
  case p373 => exact ⟨_,(proved.s373 ok inv on my step src).2⟩
  case p377 => exact ⟨_,(proved.s377 ok inv on my step src).2⟩
  case p379 => exact ⟨_,(proved.s379 ok inv on my step src).2⟩
  case p37c => exact ⟨_,(proved.s37c ok inv on my step src).2⟩
  case p37f => exact ⟨_,(proved.s37f ok inv on my step src).2⟩
  case p381 => exact ⟨_,(proved.s381 ok inv on my step src).2⟩
  case p384 => exact ⟨_,(proved.s384 ok inv on my step src).2⟩
  case p386 => exact ⟨_,(proved.s386 ok inv on my step src).2⟩
  case p389 => exact ⟨_,(proved.s389 ok inv on my step src).2⟩
  case p38d => exact ⟨_,(proved.s38d ok inv on my step src).2⟩
  case p390 => exact ⟨_,(proved.s390 ok inv on my step src).2⟩
  case p394 => exact ⟨_,(proved.s394 ok inv on my step src).2⟩
  case p398 => exact ⟨_,(proved.s398 ok inv on my step src).2⟩
  case p399 => exact ⟨_,(proved.s399 ok inv on my step src).2⟩
  case p39b => contradiction

private def postPC : Option B2 → BitVec 64
  | some p => p.pc
  | none => 0x40639c

/-- The instruction table gives the successor PC even when the caller's argument preconditions fail. -/
private def Routed (x y : KernelState) (i : StepInputs) (es : List Event) : Prop :=
  stackChange ⟨x,.run i,y,es⟩ = .keep ∧ Control.selected y ∧ ∃ q, y.RIP = postPC q

private theorem fall {pc : BitVec 64} (q : B2) {se : StackEffect}
    (spec : StepSpec pc (.ord se (.fall q.pc)))
    (keep : ∀ {s u i es}, se.Holds s u i es → stackChange ⟨s,.run i,u,es⟩ = .keep)
    {h x w i y es} (inv : Invariant installed h x w) (sel : Control.selected x)
    (atPC : x.RIP = pc) (step : Engine.step P x (.run i) = .next y es) : Routed x y i es := by
  obtain ⟨row, stack, next⟩ := spec inv sel atPC step
  exact ⟨keep stack,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,some q,next.1⟩

private theorem branch {pc : BitVec 64} (q : Option B2) (f : Option B2)
    (spec : StepSpec pc (.ord .keep (.branch (postPC q) (f.map B2.pc))))
    {h x w i y es} (inv : Invariant installed h x w) (sel : Control.selected x)
    (atPC : x.RIP = pc) (step : Engine.step P x (.run i) = .next y es) : Routed x y i es := by
  obtain ⟨row,stack,next⟩ := spec inv sel atPC step
  refine ⟨stack.2,⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩,?_⟩
  rcases next.2.2.2.2 with jump | ⟨_,somePC,land,_⟩
  · exact ⟨q,jump⟩
  · cases f with
    | none => cases somePC
    | some r =>
      cases somePC
      exact ⟨some r,land⟩

private theorem post_route {p : B2} {h x w i y es} (inv : Invariant installed h x w)
    (sel : Control.selected x) (atPC : x.RIP = p.pc)
    (step : Engine.step P x (.run i) = .next y es) (noErr : p ≠ .p35f)
    (noOk : p ≠ .p39b) : Routed x y i es := by
  cases p
  case p325 => exact fall .p329 F406310.step406325 (fun h => h.2) inv sel atPC step
  case p329 => exact branch (some .p332) (some .p32b) F406310.step406329 inv sel atPC step
  case p32b => exact fall .p330 F406310.step40632b (fun h => h.2) inv sel atPC step
  case p330 => exact branch (some .p34e) none F406310.step406330 inv sel atPC step
  case p332 => exact fall .p334 F406310.step406332 (fun h => h.2) inv sel atPC step
  case p334 => exact fall .p339 F406310.step406334 (fun h => h.2) inv sel atPC step
  case p339 => exact branch (some .p34e) (some .p33b) F406310.step406339 inv sel atPC step
  case p33b => exact fall .p340 F406310.step40633b (fun h => h.2) inv sel atPC step
  case p340 => exact fall .p346 F406310.step406340 (fun h => h.2) inv sel atPC step
  case p346 => exact branch (some .p360) (some .p348) F406310.step406346 inv sel atPC step
  case p348 => exact fall .p34c F406310.step406348 (fun h => h.2) inv sel atPC step
  case p34c => exact branch (some .p351) none F406310.step40634c inv sel atPC step
  case p34e => exact fall .p351 F406310.step40634e (fun h => h.2) inv sel atPC step
  case p351 => exact fall .p358 F406310.step406351 (fun h => h.2) inv sel atPC step
  case p358 => exact fall .p35c F406310.step406358 (fun h => h.2) inv sel atPC step
  case p35c => exact fall .p35d F406310.step40635c (fun h => h.2) inv sel atPC step
  case p35d => exact fall .p35f F406310.step40635d (fun h => h.2) inv sel atPC step
  case p35f => contradiction
  case p360 => exact fall .p364 F406310.step406360 (fun h => h.2) inv sel atPC step
  case p364 => exact fall .p368 F406310.step406364 (fun h => h.2) inv sel atPC step
  case p368 => exact fall .p36b F406310.step406368 (fun h => h.2) inv sel atPC step
  case p36b => exact fall .p36e F406310.step40636b (fun h => h.2) inv sel atPC step
  case p36e => exact fall .p371 F406310.step40636e (fun h => h.2) inv sel atPC step
  case p371 => exact branch (some .p379) (some .p373) F406310.step406371 inv sel atPC step
  case p373 => exact fall .p377 F406310.step406373 (fun h => h.2) inv sel atPC step
  case p377 => exact branch (some .p351) none F406310.step406377 inv sel atPC step
  case p379 => exact fall .p37c F406310.step406379 (fun h => h.2) inv sel atPC step
  case p37c => exact fall .p37f F406310.step40637c (fun h => h.2) inv sel atPC step
  case p37f => exact branch none (some .p381) F406310.step40637f inv sel atPC step
  case p381 => exact fall .p384 F406310.step406381 (fun h => h.2) inv sel atPC step
  case p384 => exact branch none (some .p386) F406310.step406384 inv sel atPC step
  case p386 => exact fall .p389 F406310.step406386 (fun h => h.2) inv sel atPC step
  case p389 => exact fall .p38d F406310.step406389 (fun h => h.2) inv sel atPC step
  case p38d => exact fall .p390 F406310.step40638d (fun h => h.2) inv sel atPC step
  case p390 => exact fall .p394 F406310.step406390 (fun h => h.2) inv sel atPC step
  case p394 => exact fall .p398 F406310.step406394 (fun h => h.2) inv sel atPC step
  case p398 => exact fall .p399 F406310.step406398 (fun h => h.2) inv sel atPC step
  case p399 => exact fall .p39b F406310.step406399 (fun h => h.2) inv sel atPC step
  case p39b => contradiction

private theorem post_solo {h x w} (inv : Invariant installed h x w) (sel : Control.selected x)
    (pc : (∃ p : B2, x.RIP = p.pc) ∨ x.RIP = 0x40639c) : Solo pid1 x := by
  apply dec_solo inv sel
  rcases pc with ⟨p,rflPC⟩ | panic
  · rw [rflPC]
    cases p <;> decide +kernel
  · rw [panic]; decide +kernel

theorem live_after (proved : PostCases) (a : KernelState) : CallLive2 (Second a) PanicDead := by
  intro h w g w' e prior post old step
  obtain ⟨x,d,y,es⟩ := e
  obtain ⟨sel,stage⟩ := old
  simp only at prior post sel stage step ⊢
  have solo := post_solo prior sel (stage.imp (fun ⟨p,pc,_⟩ => ⟨p,pc⟩) id)
  by_cases own : ∃ i, d = .run i
  · obtain ⟨i,rfl⟩ := own
    rcases stage with ⟨p,pc,carries⟩ | panic
    · by_cases err : p = .p35f
      · subst p; exact .inr (.inl (F406310.step40635f prior sel pc step).2.1.2)
      by_cases ok : p = .p39b
      · subst p; exact .inr (.inl (F406310.step40639b prior sel pc step).2.1.2)
      obtain ⟨keep,selY,dest,land⟩ := post_route prior sel pc step err ok
      refine .inl ⟨keep,selY,?_⟩
      cases dest with
      | none => exact .inr land
      | some q =>
        refine .inl ⟨q,land,fun E arg => ?_⟩
        obtain ⟨v,atV⟩ := typed_next proved arg.2.1 prior sel post.endpoint.refined.machine step
          p err ok (carries E arg)
        have eq : v = q := B2.pc_inj (atV.1.symm.trans land)
        exact eq ▸ atV
    · exact .inr (.inr (panic_call (dest := 0x405e40) prior sel solo panic step
        (by decide +kernel) (by decide +kernel) (by decide)))
  · obtain view | no := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have rip : y.RIP = x.RIP := (congrArg (fun z : KernelState => z.RIP) view.cpu).trans rfl
      refine .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),Receive.selected_of_solo (view.solo solo),?_⟩
      rcases stage with ⟨p,pc,carries⟩ | panic
      · exact .inl ⟨p,rip.trans pc,fun E arg => B2.holds_congr rip
          (fun r => (congrArg (fun z : KernelState => z.regValue r) view.cpu).trans rfl)
          ((congrArg (fun z : KernelState => z.RFLAGS) view.cpu).trans rfl)
          (AttestEnc.gateByte_of_view view) (carries E arg)⟩
      · exact .inr (rip.trans panic)
    · exact no.elim

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
