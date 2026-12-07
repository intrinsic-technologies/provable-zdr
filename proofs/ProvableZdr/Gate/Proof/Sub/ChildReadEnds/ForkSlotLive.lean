import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotMove
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotStore
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SlotWindow

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Kept

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def WordPresent (s : KernelState) : Prop :=
  ∃ word : BitVec 64, word ≠ 0 ∧
    ∀ j < 8, Control.gateByte s (0x451098 + j) = some (storedByte word j)

private theorem WordPresent.keep {s u : KernelState} (old : WordPresent s)
    (frame : ∀ j < 8, Control.gateByte u (0x451098+j) = Control.gateByte s (0x451098+j)) :
    WordPresent u := by
  obtain ⟨word,nz,bytes⟩ := old
  exact ⟨word,nz,fun j hj => (frame j hj).trans (bytes j hj)⟩

private theorem WordPresent.read {h s} (present : WordPresent s) (mc : Control.MachineControl h s)
    (sel : Control.selected s) : memLoad s.external 0x451098 64 ≠ 0 := by
  obtain ⟨word,nz,bytes⟩ := present
  have same : memLoad s.external 0x451098 64 = word := by
    apply storedByte_injective (by decide)
    intro j hj
    have read := Receive.weights_bss_word_byte mc sel 0x451098 (memLoad s.external 0x451098 64) rfl j hj
      (by change 0x408000 ≤ 0x451098+j; omega) (by change 0x451098+j < 0x554728; omega)
    exact Option.some.inj (read.symm.trans (bytes j hj))
  exact same ▸ nz

private def SlotState (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx →
    (MTruncate.forkPC ctx.RIP.toNat = true → ctx.get .rax ≠ 0) ∧
    (needsWord ctx.RIP.toNat = true → WordPresent s)

private structure State (h : List Edge) (s : KernelState) : Prop where
  region : ForkWaitState h s
  slot : SlotState s
  tested : CleanupTestState s

private def raxRow : Row where
  anchors := []
  live := []
  regs := [.rax]

private theorem rax_kept {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (early : MTruncate.forkPC s.RIP.toNat = true)
    {ctx} (here : Here u ctx) : ctx.get .rax = s.regValue .rax := by
  have pcs : s.RIP.toNat ∈ [0x400216,0x4037aa,0x4037ad,0x4037b3,0x4037b9,0x4037bc] := by
    simpa [MTruncate.forkPC, Bool.or_eq_true, or_assoc] using early
  have ok : ∀ pc ∈ [0x400216,0x4037aa,0x4037ad,0x4037b3,0x4037b9,0x4037bc],
      regsOK raxRow pc = true := by decide +kernel
  rcases pid1_run_row_or_syscall inv on step with row | ⟨t,en,found,ph,issued⟩
  · have on' : Control.selected u := ⟨row.current.trans on.1, row.task ▸ on.2⟩
    obtain rfl := here_selected on' here
    exact own_regs (ok _ pcs) inv on rfl step .rax (by decide)
  · have off : syscallPCs.all (fun pc => !MTruncate.forkPC pc.toNat) = true := by decide +kernel
    have back := List.all_eq_true.mp off _ issued.site
    simp [early] at back

private theorem state_born {h s w d u es v c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (facts : SourceFacts (h ++ [⟨s,d,u,es⟩]) u)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) : State (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨sel,ret⟩ := fork_return_position inv src step call who nr
  refine ⟨forkWait_born inv src after facts step call who nr, ?_, ?_⟩
  · intro ctx here
    obtain rfl := here_selected sel here
    constructor
    · intro _
      rcases fork_observation_origin call who nr with ⟨a, dec, ref, pend, num⟩ |
          ⟨_, _, _, _, _, row, ph, num⟩
      · change d = .reply a at dec
        subst d
        obtain ⟨v,_,_,_,observed,bounds,_⟩ := Extra.ChildTrack.fork_return_state inv src.machine pend
          (BitVec.eq_of_toNat_eq num) step
        obtain ⟨_,_,_,_,_,_,value⟩ := MTruncate.pid1_record_entry observed rfl
        rw [MTruncate.scrub_callValue (Control.activeContext sel.1 sel.2)] at value
        intro zero
        rw [zero] at value
        have v0 : v.toInt = 0 := by simpa using value
        omega
      · exact (src.machine.pid1Ctx.blocked_number row ph num).elim
    · change needsWord u.RIP.toNat = true → _
      intro need
      rw [ret] at need
      exact (show needsWord 0x400216 ≠ true by decide) need |>.elim
  · intro ctx vis
    obtain rfl := here_selected sel (.inl vis)
    exact ⟨fun eq => by change u.RIP = _ at eq; rw [eq] at ret; contradiction,
      fun eq => by change u.RIP = _ at eq; rw [eq] at ret; contradiction⟩

private theorem load_in_state {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : SlotState s) (sel : Control.selected s) (pc : s.RIP = 0x40040e) :
    memLoad s.external (s.regValue .rdi + 0x18) 64 ≠ 0 := by
  have need : needsWord (ThreadContext.capture s).RIP.toNat = true := by
    change needsWord s.RIP.toNat = true; rw [pc]; decide
  rw [RequestPointer.request_at_load inv src sel pc]
  exact ((old _ (here_capture sel)).2 need).read inv.endpoint.refined.machine sel

private theorem slot_run {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) (step : Engine.step P s (.run i) = .next u es)
    (active : Control.selected s) (old : State h s) : SlotState u := by
  intro ctx here
  have move := run_moves inv src active old.region step here
  have prior := old.slot _ (here_capture active)
  constructor
  · intro dst
    have early := move.1 dst
    rw [rax_kept inv active step early here]
    exact prior.1 early
  · intro dst
    rcases move.2 dst with store | ⟨need,notWriter⟩
    · have pc : s.RIP = 0x4037bc := BitVec.eq_of_toNat_eq store
      have early : MTruncate.forkPC (ThreadContext.capture s).RIP.toNat = true := by
        change MTruncate.forkPC s.RIP.toNat = true; rw [store]; decide
      exact ⟨s.regValue .rax, prior.1 early, writes_pid_word inv src after active pc step⟩
    · exact (prior.2 need).keep (own_word inv src active old.region notWriter step)

private theorem slot_peer {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s)
    (old : State h s) : SlotState u := by
  have bytes := peer_word inv src old.region step notOwn
  obtain ⟨frame,_⟩ := nonPid1Frame_step Pid1Stack.handlers inv src.machine step notOwn
  have same {ctx} (here : Here s ctx) :
      (MTruncate.forkPC ctx.RIP.toNat = true → ctx.get .rax ≠ 0) ∧
      (needsWord ctx.RIP.toNat = true → WordPresent u) :=
    ⟨(old.slot ctx here).1, fun need => ((old.slot ctx here).2 need).keep bytes⟩
  intro ctx here
  rcases here with vis | ⟨t,en,row,carry,rfl⟩
  · rcases frame.visible ctx vis with prev | ⟨t,en,v,found,carry,rfl⟩
    · exact same (.inl prev)
    · have before : Here s (Pid1Prov.savedIssueContext en) := .inr ⟨t,en,found,carry,rfl⟩
      obtain ⟨pc,ret,regs,_⟩ := Pid1Stack.measured_of_carries src.machine found carry
      have issue : (Pid1Prov.savedIssueContext en).RIP = pc := by
        change en.returnPoint.rip - 2 = pc; rw [ret]; exact BitVec.add_sub_cancel _ _
      have mov := completion_moves (old.region _ before) issue regs.row
      obtain ⟨_,small,_⟩ := syscall_fn regs.row
      have dst : (en.complete v).RIP.toNat = pc.toNat + 2 := by
        rw [syscallComplete_rip, ret]; exact Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
      refine ⟨fun early => ?_, fun need => ?_⟩
      · rw [dst,mov.1] at early; contradiction
      · rw [dst] at need
        exact (same before).2 (issue ▸ mov.2 need)
  · obtain ⟨prev,found,held⟩ := frame.carries t en row carry
    exact same (.inr ⟨prev,en,found,held,rfl⟩)

private theorem state_live {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (has : s.external.task? tid = some t) : State h s := by
  apply liveChild_induction (fun g z _ => State g z) _ _ inv src out has
  · intro h s w u v d es c tid t prior before after facts step call who nr _ _
    exact state_born prior before after facts step call who nr
  · intro h s w u v d es tid t t' prior before after facts step was had now got old
    refine ⟨forkWait_step_of_guard waitReapBoundary prior before after step was
      (fun _ dec sel ip => cleanup_jump prior old.tested sel ip (dec ▸ step)) now got old.region, ?_,
      cleanupTest_advance prior before facts step (load_in_state prior before old.slot) old.tested⟩
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i,rfl,sel⟩ := own
      exact slot_run prior before after step sel old
    · exact slot_peer prior before step (fun i dec sel => own ⟨i,dec,sel⟩) old

/-- While its child has a task, PID 1 stays in the measured region from the
fork return through the wait4 syscall, including the request-cleanup arm. -/
theorem region {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (has : s.external.task? tid = some t) : ForkWaitState h s :=
  (state_live inv src out has).region

/-- The locally stored PID is still nonzero at cleanup while the tracked child has a task. -/
theorem cleanupLoadNonzero : CleanupLoadNonzero := by
  intro h s w tid t inv src out has sel pc
  exact load_in_state inv src (state_live inv src out has).slot sel pc

theorem cleanupNonzeroBranch : CleanupNonzeroBranch := cleanupNonzeroBranch_of_load cleanupLoadNonzero

/-- EngineReplay S1 with all site, memory and wait premises discharged. -/
theorem pid1ChildWaits : Pid1ChildWaits := pid1ChildWaits_of_cleanupLoad cleanupLoadNonzero

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlot
