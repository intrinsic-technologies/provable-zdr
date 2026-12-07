import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Contracts.Receive.LoadSlot

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge X86

/-- An instruction-indexed fact about live machine state. Start the fact on the
first assignment and advance it at the later assignments of this block. -/
theorem historyField_of_path_steps_when {b : InstructionPath} (Q : List Edge → Prop)
    (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h b)
    (start : Nat) (F : Nat → List Edge → KernelState → Prop)
    (pcs : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j h} (e : Edge), SameProcessView e.before e.after → F j h e.before → F j (h ++ [e]) e.after)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es v}, Q h → Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val h s) →
      Engine.step P s (.run i) = .next u es → Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v →
      parentAt u (b.pc (j.val+1)) → KernelTables s u ∧ F (j.val+1) (h ++ [⟨s,.run i,u,es⟩]) u)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) {k : Nat} (past : start < k) (bound : k ≤ b.steps)
    (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ F k h s := by
  have reach := inv.reached
  induction reach generalizing k w with
  | boot ok loaded =>
    cases k with
    | zero => omega
    | succ j =>
      obtain ⟨ctx,found,pc⟩ := atPC
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      have initial := Control.bootContext entry (boot_pid1_process loaded).2 ctx found
      exact ((pcs ⟨j,by omega⟩ (show start ≤ j by omega)).2 (pc.symm.trans initial)).elim
  | @snoc hist src decision dst es _ step ih =>
    cases k with
    | zero => omega
    | succ j =>
      let e : Edge := ⟨src,decision,dst,es⟩
      obtain ⟨cursor,pre⟩ := inv.prefix hist.length e (by simp [e])
      have prior : Invariant installed hist src cursor := by simpa only [List.take_left] using pre
      let idx : Fin b.steps := ⟨j,by omega⟩
      have earlier := back qh
      have arrival : b.arrival e j := by
        apply Classical.byContradiction
        intro bad
        exact incoming qh inv ⟨hist,e,[],cursor,rfl,prior,idx,atPC,bad⟩
      rcases arrival with ⟨quiet,before⟩ | ⟨ran,_⟩
      · obtain ⟨solo,fact⟩ := ih earlier prior past bound before
        obtain ⟨task,found,user⟩ := solo.user
        have sel : Control.selected src := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
        obtain view | impossible := solo.interleaving (fun _ _ => False)
          (fun i eq => by simp [e,parentInstruction,eq,sel.1,sel.2] at quiet) step
        · exact ⟨view.solo solo,idle e view fact⟩
        · contradiction
      · obtain ⟨⟨i,eq⟩,sel,pc⟩ := Receive.parent_run ran
        change decision = .run i at eq
        subst decision
        change src.RIP = b.pc j at pc
        have fromPrior (le : start < j) := (ih earlier prior le (show j ≤ b.steps by omega)
          ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
        obtain ⟨tables,fact⟩ := run idx (show start ≤ j by omega) earlier prior sel pc fromPrior step inv atPC
        have outside := (pcs idx (show start ≤ j by omega)).1
        exact ⟨(dispatcher_solo prior.endpoint sel (by rw [pc]; exact outside)).of_tables tables,fact⟩

theorem field_of_path_steps_when {b : InstructionPath} (Q : List Edge → Prop)
    (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h b)
    (start : Nat) (F : Nat → KernelState → Prop)
    (pcs : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j s u}, SameProcessView s u → F j s → F j u)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es}, Q h → Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val s) →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ F (j.val+1) u)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) {k : Nat} (past : start < k) (bound : k ≤ b.steps)
    (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ F k s :=
  historyField_of_path_steps_when Q back incoming start (fun j _ s => F j s) pcs (fun _ view => idle view)
    (fun j le {_ _ _ _ _ _ _} q prior sel pc prev step _ _ => run j le q prior sel pc prev step)
    qh inv past bound atPC

/-- An instruction-indexed fact about live machine state. Start the fact on the
first assignment and advance it at the later assignments of this block. -/
theorem field_of_path_steps {b : InstructionPath} (incoming : NoExceptionalIncoming b)
    (start : Nat) (F : Nat → KernelState → Prop)
    (pcs : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j s u}, SameProcessView s u → F j s → F j u)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val s) →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ F (j.val+1) u)
    {h s w} (inv : Invariant installed h s w) {k : Nat} (past : start < k) (bound : k ≤ b.steps)
    (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ F k s :=
  field_of_path_steps_when (fun _ => True) (fun _ => trivial) (fun _ inv => incoming inv) start F pcs idle
    (fun j le {_ _ _ _ _ _} _ => run j le) trivial inv past bound atPC

theorem field_of_block_steps {b : BlockSpan} (member : b ∈ callBlocks) (coverage : GateTransferCoverage)
    (start : Nat) (F : Nat → KernelState → Prop)
    (pcs : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j s u}, SameProcessView s u → F j s → F j u)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val s) →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ F (j.val+1) u)
    {h s w} (inv : Invariant installed h s w) {k : Nat} (past : start < k) (bound : k ≤ b.steps)
    (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ F k s :=
  field_of_path_steps (crypto_caller_of_transfers member coverage) start F pcs idle run inv past bound atPC

theorem field_of_block_steps_when {b : BlockSpan} (member : b ∈ callBlocks) (Q : List Edge → Prop)
    (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (start : Nat) (F : Nat → KernelState → Prop)
    (pcs : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j s u}, SameProcessView s u → F j s → F j u)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es}, Q h → Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val s) →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ F (j.val+1) u)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) {k : Nat} (past : start < k) (bound : k ≤ b.steps)
    (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ F k s :=
  field_of_path_steps_when (b := b.path) Q back (fun q iv => crypto_caller_of_prior member (transfers q iv) iv)
    start F pcs idle run qh inv past bound atPC

end ProvableZdr.Gate.Proof.CallSetup
