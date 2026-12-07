import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Census.Prov.SpillRows
import ProvableZdr.Gate.Contracts.CallSetup.CryptoFrameInterval
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepMach
import ProvableZdr.Gate.Census.Prov.WordMemory
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Launch Sub.Kept CryptoBridge

private def clearScratchSetup : Nat × List Instruction :=
  (0x40390a, [⟨0x4038f3, 0x4038fb, .rdi, .stack 0x1e0⟩,
    ⟨0x4038fb, 0x403900, .rdx, .immediate 0x400⟩,
    ⟨0x403900, 0x403902, .rsi, .immediate 0⟩,
    ⟨0x403902, 0x40390a, .rax, .copy .rax⟩])

private theorem clearScratchCertified : ∀ op ∈ clearScratchSetup.2, op.Certified := by
  intro op hit
  simp only [clearScratchSetup, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P10.row4038f3 .rdi (.stack 0x1e0)
      (fun _ _ _ eff => eff.writes), F4011a0P10.step4038f3⟩
  · exact ⟨assignFast F4011a0P10.row4038fb .rdx (.immediate 0x400)
      (fun _ _ _ eff => eff.writes), F4011a0P10.step4038fb⟩
  · refine ⟨assignFast F4011a0P10.row403900 .rsi (.immediate 0) ?_, F4011a0P10.step403900⟩
    intro s i u eff
    have writes := eff.writes
    change u.regValue .rsi = (((s.regValue .rsi).setWidth 32 ^^^
      (s.regValue .rsi).setWidth 32).setWidth 64) at writes
    simpa [RegisterSource.value] using writes
  · refine ⟨assignFast F4011a0P10.row403902 .rax (.copy .rax) ?_, F4011a0P10.step403902⟩
    intro s i u eff
    exact eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl

private theorem clearScratchInputs {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ip : s.RIP = 0x40390a)
    (sp : s.regValue .rsp = 0x4479d0) :
    s.regValue .rdi = 0x447bb0 ∧ s.regValue .rdx = 0x400 := by
  obtain ⟨_, _, start, _, _, vals⟩ := registersFromSetup (b := clearScratchSetup)
    (by decide +kernel) clearScratchCertified inv src.extra.transfers src.prefixMachine on
    (by rw [ip]; rfl)
  have stack : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x1e0 := vals .rdi
  rw [← stack, sp] at dest
  exact ⟨dest, vals .rdx⟩

private def ClearScratch (t : KernelState) : Prop :=
  Solo pid1 t ∧ MemsetStage 0x447bb0 0x400 t ∧
    (∃ r12 r13 r14 r15, MemsetCalleeRegs t 0x44e040 r12 r13 r14 r15) ∧
    SlotWord t 0x403910 ∧ WordAt t (Control.phaseSP + 0x1c8) 0x5510f1

private theorem clearScratchKeep {a b : KernelState}
    (bytes : ∀ j < 8, Control.gateByte b (Control.phaseSP + 0x1c8 + j) =
      Control.gateByte a (Control.phaseSP + 0x1c8 + j))
    (old : WordAt a (Control.phaseSP + 0x1c8) 0x5510f1) :
    WordAt b (Control.phaseSP + 0x1c8) 0x5510f1 :=
  ⟨old.1, old.2.1, fun j small => (bytes j small).trans (old.2.2 j small)⟩

private theorem clearScratchEnter {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ip : s.RIP = 0x40390a)
    (run : Engine.step P s (.run i) = .next u es) : ClearScratch u := by
  have machine := inv.endpoint.refined.machine
  have sp := phaseRsp_eq machine on ip (by decide)
  obtain ⟨dst, count⟩ := clearScratchInputs inv src on ip sp
  have solo := dispatcher_solo inv.endpoint on (by rw [ip]; decide)
  have row := src.extra.pid1Frames.2.2.2.2.1 on
    (by change (gateTable s.RIP.toNat).isSome; rw [ip]; decide +kernel)
  have spill := sealWord_of_table (ctx := ThreadContext.capture s)
    (by change s.RIP.toNat ∈ sealSpillSites; rw [ip]; decide +kernel) row
  have base := sessionIngressBase_of_table (ctx := ThreadContext.capture s)
    (by change s.RIP.toNat ∈ sessionIngress; rw [ip]; decide +kernel) row
  obtain ⟨tables, entry, stack, pushed, registers, bytes⟩ :=
    AttestEnc.gate_call_rip_mem F4011a0P10.step40390a inv on ip (by decide +kernel) run
      (by rw [sp]; decide)
  have word : memLoad u.external 0x4479c8 64 = 0x403910 := by
    rw [sp] at pushed
    exact pushed
  have slot := SlotWord.of_memLoad machine on tables word
  refine ⟨solo.of_tables tables, .at0 entry ?_ ?_, ⟨s.regValue .r12, s.regValue .r13, s.regValue .r14, s.regValue .r15, ?_⟩, slot,
    clearScratchKeep (fun j small => bytes _ ?_) spill⟩
  · rw [registers .rdi (by decide), dst]; decide
  · rw [registers .rdx (by decide), count]; decide
  · exact ⟨(registers .rbx (by decide)).trans base, registers .r12 (by decide),
      registers .r13 (by decide), registers .r14 (by decide), registers .r15 (by decide),
      by rw [stack, sp]; decide⟩
  · rw [sp]
    exact .inr (by change 0x4479c8 + 8 ≤ 0x447b98 + j; omega)

private theorem clearScratchStep {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (old : ClearScratch e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    (stackChange e = .keep ∧ ClearScratch e.after) ∨ stackChange e = .pop := by
  obtain ⟨solo, stage, ⟨r12,r13,r14,r15,regs⟩, slot, spill⟩ := old
  by_cases own : ∃ i, e.decision = .run i
  · obtain ⟨i, ran⟩ := own
    rw [ran] at step
    have returns := memset_run_step inv solo (by decide)
      (by intro j small; exact .inl (by omega)) stage regs slot step
    rcases returns with ⟨live, next, saved, word, kept, _, _, _, _, _, _, _, _, bytes⟩ |
        ⟨_, _, _, _, _, _, _, _, _, popped, _⟩
    · refine .inl ⟨?_, live, next, ⟨_,_,_,_,saved⟩, word, clearScratchKeep ?_ spill⟩
      · cases e; simp_all only
      · intro j small
        exact bytes _ (.inl (by change 0x447b98 + j < 0x447bb0; omega))
    · apply Or.inr
      cases e; simp_all only
  · obtain view | impossible := solo.interleaving (fun _ _ => False) (fun i eq _ => own ⟨i,eq⟩) step
    · have bytes a : Control.gateByte e.after a = Control.gateByte e.before a := by
        simp only [Control.gateByte, KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing]
      exact .inl ⟨stackChange_of_nonrun (fun i eq => own ⟨i,eq⟩),
        view.solo solo, stage.of_sameProcessView view, ⟨_,_,_,_,regs.of_sameProcessView view⟩,
        fun j small => (bytes _).trans (slot j small), clearScratchKeep (fun _ _ => bytes _) spill⟩
    · exact impossible.elim

private theorem clearScratchAtRet {h s w f older} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (head : callStack h = f :: older)
    (caller : f.edge.before.RIP = 0x40390a) : ClearScratch s := by
  obtain ⟨pre, body, split, _, _, interval⟩ := callStack_interval (above := []) head
  obtain ⟨v, before⟩ := inv.prefix pre.length f.edge (by simp [split])
  have prior : Invariant installed pre f.edge.before v := by simpa [split] using before
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨_, i, decision, active, _, _⟩ := callStack_origin member
  have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
  obtain ⟨step, path⟩ := last_segment full.reached
  rw [decision] at step
  have initial := clearScratchEnter prior (src_prefix src split) active caller step
  have inFrame : Invariant installed ((pre ++ [f.edge]) ++ body) s w := by
    simpa only [List.append_assoc, List.singleton_append] using full
  exact (field_in_leaf_frame ClearScratch (fun old atSrc edge => clearScratchStep old atSrc edge)
    initial interval path inFrame).2

private theorem requestMemsetRbx {h s w f older} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (ip : s.RIP = 0x406714)
    (head : callStack h = f :: older) (caller : f.edge.before.RIP = 0x402bfc) :
    s.regValue .rbx = 0x44e040 := by
  have chain : [0x402bfc] <+: callSites h := by
    rw [callSites, head, List.map_cons, caller]
    exact ⟨_, rfl⟩
  exact Sub.Kept.Session.Src.rbx_at _ (Nat.le_refl _) inv src (ThreadContext.capture s)
    (.inl (Control.activeContext on.1 on.2)) ⟨⟨0x4066d0, 0x406714, [0x402bfc]⟩, by decide +kernel,
      by change 0x4066d0 ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ 0x406714; rw [ip]; decide, chain⟩

theorem memsetReturnFrame_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : MemsetReturnFrame h s := by
  intro on ip f head callers
  obtain ⟨older, stack⟩ := List.head?_eq_some_iff.mp head
  rcases callers with request | scratch
  · exact ⟨requestMemsetRbx inv src on ip stack request, fun other => by rw [request] at other; cases other⟩
  · obtain ⟨_, _, ⟨_, _, _, _, regs⟩, _, spill⟩ := clearScratchAtRet inv src stack scratch
    exact ⟨regs.rbx, fun _ => spill⟩

end ProvableZdr.Gate.Proof.Pid1Prov
