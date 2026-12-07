import ProvableZdr.Gate.Contracts.CallSetup.AssignmentBlock
import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser CallSetup X86 CryptoBridge

private theorem earlier_transfers {h e} (past : PriorTransfers (h ++ [e])) : PriorTransfers h := by
  intro pre x post cut
  exact past (pre := pre) (e := x) (post := post ++ [e]) (by simp [cut])

/-- Walk one of the measured caller blocks using the classifications of its actual earlier
instructions. The store case may inspect the classifications up to the store itself. -/
theorem caller_field {b : BlockSpan} (block : b ∈ callBlocks) (start : Nat) (F : Nat → KernelState → Prop)
    (sites : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j a t}, SameProcessView a t → F j a → F j t)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es v}, PriorTransfers h →
      Invariant installed h s w → Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val s) →
      Engine.step P s (.run i) = .next u es → Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v →
      parentAt u (b.pc (j.val+1)) → KernelTables s u ∧ F (j.val+1) u)
    {h s w k} (past : PriorTransfers h) (inv : Invariant installed h s w)
    (started : start < k) (bound : k ≤ b.steps) (pc : parentAt s (b.pc k)) : F k s :=
  (historyField_of_path_steps_when (b := b.path) PriorTransfers earlier_transfers
    (fun history archived => history.noExceptional archived (crypto_caller_protected block) (crypto_caller_single block))
    start (fun j _ t => F j t) sites (fun _ view => idle view) run past inv started bound pc).2

/-- Recover the ABI register assignments of the measured suffix of a caller block. -/
theorem caller_registers {b : BlockSpan} (block : b ∈ callBlocks) (rows : List AssignmentRule)
    (start : Nat) (length : start + rows.length = b.steps) (nonempty : 0 < rows.length)
    (sites : ∀ j : Fin rows.length, (b.pc (start+j.val)).toNat = rows[j].pc ∧
      ¬ ChildWindow (b.pc (start+j.val)).toNat ∧ b.pc (start+j.val+1) ≠ 0x400000)
    (phase : 0x4011b1 ≤ (b.pc start).toNat ∧ (b.pc start).toNat ≤ 0x4057e4)
    {h s w} (past : PriorTransfers h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = b.pc b.steps) : KnownRegs.Holds (rows.foldl AssignmentRule.assign phaseRegs) s := by
  let F (n : Nat) := KnownRegs.Holds ((rows.take (n-start)).foldl AssignmentRule.assign phaseRegs)
  have index (j : Fin b.steps) (hj : start ≤ j.val) : j.val - start < rows.length := by have := j.isLt; omega
  have row (j : Fin b.steps) (hj : start ≤ j.val) := sites ⟨j.val-start,index j hj⟩
  have result := caller_field block start F (fun j hj => by
    simpa only [Nat.add_sub_of_le hj] using (row j hj).2)
    (fun view old g v known => (Receive.register_view view g).trans (old g v known)) (by
      intro j hj hist t v i u es _ _ iv active ip previous step _ _
      let d := j.val-start
      have hd := index j hj
      have facts := row j hj
      have atRow : t.RIP.toNat = rows[d].pc := by
        have eq := facts.1
        change (b.pc (start+d)).toNat = rows[d].pc at eq
        rw [ip]; simpa only [d,Nat.add_sub_of_le hj] using eq
      obtain ⟨ext,assignment⟩ := rows[d].run iv.endpoint.refined.machine active atRow step
      refine ⟨by unfold KernelTables; rw [ext],?_⟩
      have before : F j.val t := by
        by_cases first : j.val = start
        · simp only [F,first,Nat.sub_self,List.take_zero,List.foldl_nil]
          have stack : (t.regValue .rsp).toNat = 0x4479d0 :=
            iv.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2)
              (.inl (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip,first]; exact phase))
          intro g x known
          by_cases rsp : g = .rsp
          · subst g
            exact (BitVec.toNat_inj.mp (show (t.regValue .rsp).toNat = (0x4479d0 : BitVec 64).toNat from stack)).trans
              (by simpa [phaseRegs] using known)
          · simp [phaseRegs,rsp] at known
        · exact previous (by omega)
      change KnownRegs.Holds ((rows.take (j.val+1-start)).foldl _ _) u
      have next : j.val+1-start = d+1 := by dsimp [d]; omega
      rw [next,List.take_succ_eq_append_getElem hd,List.foldl_append]
      exact (privconst% ProvableZdr.Gate.Contracts.CallSetup.AssignmentBlock
        ProvableZdr.Gate.Proof.CallSetup.assign_known) rows[d] before assignment)
    past inv (k := b.steps) (by omega) (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  simpa only [F,show b.steps-start = rows.length by omega,List.take_length] using result

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
