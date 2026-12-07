import ProvableZdr.Gate.Proof.Pid1Prov.RepCopy
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderCopyRows
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Sub.Kept

private theorem EncodeCut.live {h} {s : KernelState} (cut : EncodeCut) (pc : s.RIP = cut.stop)
    (chain : cut.context <+: callSites h) : ∃ p ∈ cut.row.live, onSpan h (ThreadContext.capture s) p := by
  have checked : cut.row.live.any (fun p => p.has cut.stop.toNat && p.chain == cut.context) = true := by
    cases cut with | outer p | inner p => cases p <;> decide
  obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp checked
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨atPC,eq⟩ := ok
  have ip : (ThreadContext.capture s).RIP = cut.stop := pc
  rw [← ip] at atPC
  exact ⟨p,mem,(Span.has_iff.mp atPC).1,(Span.has_iff.mp atPC).2,eq ▸ chain⟩

theorem EncodeCut.step {h s w i u es} (cut : EncodeCut) (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = cut.stop) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = cut.dest ∧
      stackChange ⟨s,.run i,u,es⟩ = .push ⟨⟨s,.run i,u,es⟩,cut.length⟩ := by
  have result : Pid1Phase.RunRow s u ∧ (StackEffect.callPush cut.length).Holds s u i es ∧ u.RIP = cut.dest := by
    cases cut with
    | outer p =>
      have spec : StepSpec p.call (.ord (.callPush 5) (.callDirect p.entry)) := by
        cases p
        · exact F4011a0P06.step402df9
        · exact F4011a0P07.step402e47
        · exact F4011a0P07.step402e68
        · exact F4011a0P07.step402e89
        · exact F4011a0P07.step402eab
      obtain ⟨row,stack,next⟩ := spec inv active pc run
      exact ⟨row,stack,next.1⟩
    | inner p =>
      have spec : StepSpec p.copy (.ord (.callPush 6) (.callIndirect 0x4067f0)) := by
        cases p <;> first | exact F4063b0.step4063f0 | exact F406520.step406560
      obtain ⟨row,stack,next⟩ := spec inv active pc run
      exact ⟨row,stack,next.1⟩
  obtain ⟨row,stack,next⟩ := result
  exact ⟨⟨row.current.trans active.1,by rw [row.task]; exact active.2⟩,next,stack.2⟩

/-- Between the row's anchor and the observed CALL, no earlier selected execution
of that CALL can occur. Its post-CALL context would have the wrong stack head. -/
theorem EncodeCut.history {h s w} (cut : EncodeCut) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = cut.stop)
    (chain : cut.context <+: callSites h) :
    ∃ pre e rest i v, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧
      e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = cut.start ∧
      (∀ x ∈ rest, ∀ j, x.decision = .run j → Control.selected x.before → x.before.RIP ≠ cut.stop) := by
  have row := cut.live pc chain
  obtain ⟨pre,e,v,rest,i,split,prior,dec,active,anchor,_,_,stay,_⟩ :=
    cut.row.holds_regs_src cut.checked.1 (by intro n mem; cases mem) rfl (by intro p mem; cases mem) inv src _ (here_capture sel) row
  have start : e.before.RIP = cut.start := by
    rcases anchor with ⟨_,span,mem,lo,hi,_⟩ | ⟨span,mem,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      apply BitVec.eq_of_toNat_eq
      exact Nat.le_antisymm hi lo
    · cases mem
  refine ⟨pre,e,rest,i,v,split,prior,dec,active,start,?_⟩
  intro x mem j run on ip
  obtain ⟨a,b,part⟩ := List.append_of_mem mem
  let before := pre ++ e :: a
  have eq : h = before ++ x :: b := by simp [before,split,part]
  obtain ⟨q,atX⟩ := inv.prefix before.length x (by simp [eq])
  have ix : Invariant installed before x.before q := by simpa [eq] using atX
  obtain ⟨atTarget,dest,push⟩ := cut.step ix on ip (PhaseSrc.anchor_step inv eq run)
  have pushed : stackChange x = .push ⟨x,cut.length⟩ := by simpa only [← run] using push
  obtain ⟨_,stop | more⟩ := after_edge (eq ▸ inv.reached)
  · have bad := stop.2 ▸ pc
    exact (show cut.stop ≠ cut.dest by cases cut with | outer p | inner p => cases p <;> decide) (bad.symm.trans dest)
  · obtain ⟨y,tail,rfl,yx⟩ := more
    have yn : Control.selected y.before := yx ▸ atTarget
    have yp : (ThreadContext.capture y.before).RIP = cut.dest := (congrArg (·.RIP) yx).trans dest
    obtain ⟨span,listed,lo,hi,tag⟩ := stay (a ++ [x]) y tail
      (by simp [part]) _ (here_capture yn) (by rw [yp]; cases cut with | outer p | inner p => cases p <;> decide +kernel)
    have tags : callSites (pre ++ e :: (a ++ [x])) = cut.stop.toNat :: callSites before := by
      change (callStack _).map Sub.Pid1Stack.callPC = _
      rw [show pre ++ e :: (a ++ [x]) = before ++ [x] by simp [before],callStack_snoc,pushed]
      change x.before.RIP.toNat :: _ = _
      rw [ip]; rfl
    rw [yp] at lo hi
    have checked := List.all_eq_true.mp cut.checked.2 span listed
    rw [Span.has_iff.mpr ⟨lo,hi⟩] at checked
    rw [tags] at tag
    obtain ⟨suffix,whole⟩ := tag
    cases hd : span.chain with
    | nil => simp [hd] at checked
    | cons z rest =>
      rw [hd] at whole
      have zz := (List.cons.inj whole).1
      simp [hd,zz] at checked

end ProvableZdr.Gate.Proof.Pid1Prov
