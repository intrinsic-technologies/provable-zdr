import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Contracts.CallSetup.RegisterPath

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser CryptoBridge X86

/-- The first measured move was issued and no run has issued the CALL since. -/
def IssuedPrefix (start target : BitVec 64) (h : List Edge) : Prop :=
  ∃ pre first post, h = pre ++ first :: post ∧ Control.selected first.before ∧
    first.before.RIP = start ∧ ∀ d ∈ first :: post, ∀ i, d.decision = .run i → d.before.RIP ≠ target

private theorem IssuedPrefix.append {start target h e} (a : IssuedPrefix start target h)
    (next : ∀ i, e.decision = .run i → e.before.RIP ≠ target) : IssuedPrefix start target (h ++ [e]) := by
  obtain ⟨pre,f,rest,rfl,sel,pc,inside⟩ := a
  refine ⟨pre,f,rest ++ [e],by simp,sel,pc,?_⟩
  intro d mem i ran
  change d ∈ (f :: rest) ++ [e] at mem
  rcases List.mem_append.mp mem with old | last
  · exact inside d old i ran
  · obtain rfl := List.mem_singleton.mp last
    exact next i ran

/-- Propagate the register prefix forward over accepted steps. While PID 1 is
inside this part of the dispatcher it is the only runnable user task. A quiet
decision keeps that task and a measured register assignment keeps its tables. -/
theorem issuedPrefix_of_moves_on {b : BlockSpan} (member : b ∈ callBlocks)
    {offset : Nat} {start target : BitVec 64} (firstPC : b.pc offset = start)
    (moves : ∀ j : Fin b.steps, offset ≤ j.val →
      (b.pc j.val).toNat ∈ abiRegisterMoves.map RegisterMove.pc ∧
      ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc j.val ≠ target ∧ b.pc (j.val+1) ≠ 0x400000)
    {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) {k : Nat} (past : offset < k)
    (bound : k ≤ b.steps) (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ IssuedPrefix start target h := by
  have reach := inv.reached
  induction reach generalizing k w with
  | boot ok loaded =>
    cases k with
    | zero => omega
    | succ j =>
      obtain ⟨ctx,found,pc⟩ := atPC
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      have initial := Control.bootContext entry (boot_pid1_process loaded).2 ctx found
      exact ((moves ⟨j,by omega⟩ (show offset ≤ j by omega)).2.2.2 (pc.symm.trans initial)).elim
  | @snoc hist src d dst es _ step ih =>
    cases k with
    | zero => omega
    | succ j =>
      let e : Edge := ⟨src,d,dst,es⟩
      obtain ⟨w0,pre⟩ := inv.prefix hist.length e (by simp [e])
      have prior : Invariant installed hist src w0 := by simpa only [List.take_left] using pre
      let idx : Fin b.steps := ⟨j,by omega⟩
      have arrived : b.path.arrival e j := by
        apply Classical.byContradiction
        intro bad
        exact transfers.noExceptional inv (crypto_caller_protected member) (crypto_caller_single member)
          ⟨hist,e,[],w0,rfl,prior,idx,atPC,bad⟩
      rcases arrived with ⟨quiet,whereBefore⟩ | ⟨issued,_⟩
      · obtain ⟨solo,witness⟩ := ih transfers.prefix prior past bound whereBefore
        obtain ⟨task,found,user⟩ := solo.user
        have active : Control.selected src := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
        have noRun (i) (ran : d = .run i) : False := by
          simp [parentInstruction,e,ran,active.1,active.2] at quiet
        obtain view | impossible := solo.interleaving (fun _ _ => False) (fun i h => (noRun i h).elim) step
        · exact ⟨view.solo solo,witness.append (fun i h => (noRun i h).elim)⟩
        · contradiction
      · have run : ∃ i, d = .run i ∧ Control.selected src ∧ src.RIP = b.pc j := by
          cases hd : d <;> simp only [parentInstruction,e,hd] at issued <;> try contradiction
          split at issued
          · rename_i yes
            exact ⟨_,rfl,by simpa [Control.selected] using yes,Option.some.inj issued⟩
          · contradiction
        obtain ⟨i,rfl,selected,pc⟩ := run
        obtain ⟨listed,outside,other,_⟩ := moves idx (show offset ≤ j by omega)
        obtain ⟨row,mem,rowPC⟩ := List.mem_map.mp listed
        obtain ⟨u,ran,_,_,tables,_,_⟩ := register_step prior.endpoint.refined.machine selected row mem
          ((congrArg BitVec.toNat pc).trans rowPC.symm) i
        have eq := (Step.Result.next.inj (ran.symm.trans step)).1
        subst u
        have solo := dispatcher_solo prior.endpoint selected (by rw [pc]; exact outside)
        refine ⟨solo.of_tables (by unfold KernelTables; rw [tables]),?_⟩
        by_cases first : j = offset
        · refine ⟨hist,e,[],rfl,selected,pc.trans (first ▸ firstPC),?_⟩
          intro edge mem _ _
          obtain rfl := List.mem_singleton.mp mem
          exact fun eq => other (pc.symm.trans eq)
        · have witness := (ih transfers.prefix prior (show offset < j by omega) (by omega)
            ⟨_,Control.activeContext selected.1 selected.2,pc⟩).2
          exact witness.append (fun _ _ eq => other (pc.symm.trans eq))

end ProvableZdr.Gate.Proof.CallSetup
