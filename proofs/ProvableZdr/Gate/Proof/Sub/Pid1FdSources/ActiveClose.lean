import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ActivationRows
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads

/-! # The twelve callers of PID 1's close wrapper and their source operands -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

theorem activated_regs_at {r : Row} {p : Nat} (closed : r.closed = true) (anchor : r.anchors = [Span.at p])
    (plain : r.byHand = [] ∧ r.bytes = [] ∧ r.dead = [] ∧ r.returns = [])
    (away : ∀ q ∈ r.live ++ r.anchors, q.has 0x400b56 = false) (other : p ≠ 0x400b56)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (act : Activated h)
    (here : Here s ctx) (site : ∃ q ∈ r.live, onSpan h ctx q) :
    ∃ pre e rest v i, h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧
      Activated pre ∧ Control.selected e.before ∧ e.before.RIP.toNat = p ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      ∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg := by
  obtain ⟨pre,e,_,rest,i,cut,prior,ran,sel,anch,regs,_,stay,_⟩ := Row.holds_of_regs r closed
    (by simp [plain.1]) plain.2.1 (by simp [plain.2.2.1]) inv (parts_of_src src)
    (fun sp => parts_of_src (src_at src sp)) _ here site
  rcases anch with ⟨_,q,mem,lo,hi,_⟩ | ⟨q,bad,_⟩
  · rw [anchor,List.mem_singleton] at mem
    obtain rfl := mem
    have ip : e.before.RIP.toNat = p := Nat.le_antisymm hi lo
    have active := activated_before_row cut (fun eq => other (ip.symm.trans (congrArg BitVec.toNat eq))) away stay act
    exact ⟨pre,e,rest,_,i,cut,prior,src_at src cut,active,sel,ip,ran ▸ step_at inv cut,regs⟩
  · rw [plain.2.2.2] at bad
    cases bad

private def wordCloses := [WordClose.requestLoop,.stopLoop,.stopFile,.weightsFile,.inputWrite,
  .inputRead,.outputWrite,.markerWrite,.overflowLoop]

/-- The static CALL target and the top frame leave three exceptional callers
in addition to the nine closes reading session words. -/
theorem close_callers {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (ip : ctx.RIP.toNat = 0x400232) :
    (∃ c : WordClose, [c.caller] <+: callSites h) ∨
      [0x4008d6] <+: callSites h ∨ [0x400a6c] <+: callSites h ∨ [0x4005cb] <+: callSites h := by
  have reach : ReleasePC.reached ctx.RIP.toNat = true := by rw [ip]; decide +kernel
  cases st : callStack h with
  | nil =>
    have atFn := (fnTop_of_parts inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp))).top _ here reach
    rw [st,ip] at atFn
    exact absurd atFn (by change ¬ (fnOf 0x400232 ∈ rootFns); decide +kernel)
  | cons f tail =>
    have row := top_frame_flow inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) here reach st
    rw [ip] at row
    have check : successors.all (fun r => match r.2 with
      | .call target _ => target != fnOf 0x400232 || decide (r.1 ∈ wordCloses.map WordClose.caller ++ [0x4008d6,0x400a6c,0x4005cb])
      | _ => true) = true := by decide +kernel
    have mem : Sub.Pid1Stack.callPC f ∈ wordCloses.map WordClose.caller ++ [0x4008d6,0x400a6c,0x4005cb] := by
      simpa using List.all_eq_true.mp check _ row
    have chain : [Sub.Pid1Stack.callPC f] <+: callSites h := by unfold callSites; rw [st]; exact ⟨_,rfl⟩
    rcases List.mem_append.mp mem with word | rest
    · obtain ⟨c,_,eq⟩ := List.mem_map.mp word
      exact .inl ⟨c,eq ▸ chain⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
      rcases rest with h | h | h
      · exact .inr (.inl (h ▸ chain))
      · exact .inr (.inr (.inl (h ▸ chain)))
      · exact .inr (.inr (.inr (h ▸ chain)))

theorem word_close_bound_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) (c : WordClose) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (act : Activated h) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400232) (chain : [c.caller] <+: callSites h) : 2 ≤ ((ctx.get .rdi).setWidth 32).toNat := by
  let r := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordClose.row) c
  have site : ∃ p ∈ r.live, onSpan h ctx p := ⟨_,List.mem_cons_self,
    by change 0x400220 ≤ ctx.RIP.toNat; omega,Nat.le_of_eq pc,chain⟩
  obtain ⟨pre,e,_,_,_,_,prior,old,active,on,ip,run,regs⟩ := activated_regs_at (r := r) (p := c.load)
    ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CloseLoads ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordClose.closed) c)
    rfl ⟨rfl,rfl,rfl,rfl⟩ (by cases c <;> decide) (by cases c <;> decide) inv src act here site
  obtain ⟨addr,reg⟩ := c.load_effect prior old on ip run
  have low := activated_words_of_agreement agree bss prior old active (before_wipe prior old on (by rw [ip]; cases c <;> decide))
  have narrow (v : BitVec 32) : (v.signExtend 64).setWidth 32 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_signExtend, hi]
    omega
  rw [regs .rdi (by exact List.mem_cons_self),reg,narrow]
  exact low.word on addr.slot

theorem word_close_bound (frame : Pid1FdsFrame) (bss : BssFdStepSrc) (c : WordClose) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (act : Activated h) (here : Here s ctx)
    (pc : ctx.RIP.toNat = 0x400232) (chain : [c.caller] <+: callSites h) : 2 ≤ ((ctx.get .rdi).setWidth 32).toNat :=
  word_close_bound_of_agreement (agreesAt frame) bss c inv src act here pc chain

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
