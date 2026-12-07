import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Contracts.CallSetup.GcmConsumers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86 Crypto Receive CryptoBridge

private def weightMoves : List WeightsMove := [.bufferBase,.key,.nonce,.count,.labelSize,.label,.buffer,.savedCount]

private def assignWeight (regs : Syntax.Reg → BitVec 64) (move : WeightsMove) (g : Syntax.Reg) :=
  if g = move.dest then move.value regs else regs g

/-- Remember the source registers of the first WEIGHTS assignment and update
the register file along the eight measured assignments at this CALL. -/
theorem weights_registers_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (source : ∀ {h s w}, Q h → Invariant installed h s w →
      Control.selected s → s.RIP = 0x40136d → s.regValue .rbx = 0x44e040 ∧ reg s .rcx ≤ 0x100010)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401398)
    (df : s.RFLAGS.DF = 0) : GcmRegisters .weights s := by
  let b := FirstCall.weights.block
  let start := b.steps-weightMoves.length
  let F (k : Nat) (t : KernelState) := ∃ old : Syntax.Reg → BitVec 64,
    old .rbx = 0x44e040 ∧ old .rsp = 0x4479d0 ∧ (old .rcx).toNat ≤ 0x100010 ∧
    t.regValue = (weightMoves.take (k-start)).foldl assignWeight old
  have table : ∀ j : Fin weightMoves.length, b.pc (start+j.val) = weightMoves[j].pc ∧
      ¬ ChildWindow (b.pc (start+j.val)).toNat ∧ b.pc (start+j.val+1) ≠ 0x400000 := by decide +kernel
  have length : start + weightMoves.length = b.steps := by decide +kernel
  have remaining (k : Fin b.steps) (le : start ≤ k.val) : k.val-start < weightMoves.length := by have := k.isLt; omega
  have row (k : Fin b.steps) (le : start ≤ k.val) : b.pc k.val = (weightMoves[k.val-start]'(remaining k le)).pc := by
    have eq := (table ⟨k.val-start,remaining k le⟩).1
    have canon : start + (k.val-start) = k.val := by omega
    simpa only [canon,Fin.getElem_fin] using eq
  have reached := field_of_path_steps_when (b := b.path) Q back
    (fun q iv => crypto_caller_of_prior (b := b) (List.getElem_mem ..) (transfers q iv) iv) start F
    (fun k le => by
      change ¬ ChildWindow (b.pc k.val).toNat ∧ b.pc (k.val+1) ≠ 0x400000
      have eq : start + (k.val-start) = k.val := by omega
      simpa only [eq] using (table ⟨k.val-start,remaining k le⟩).2)
    (fun view ⟨old,rbx,sp,len,same⟩ => ⟨old,rbx,sp,len,(funext (Receive.register_view view)).trans same⟩)
    (fun k le {h t w i u es} qpre prior active ip earlier step => by
      have before : F k.val t := by
        by_cases first : k.val = start
        · have entry : t.RIP = 0x40136d := ip.trans (first ▸ (show b.pc start = 0x40136d by decide +kernel))
          obtain ⟨rbx,len⟩ := source qpre prior active entry
          have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
            (prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
            (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [entry]; decide)))
          exact ⟨t.regValue,rbx,stack,len,by simp [first]⟩
        · exact earlier (by omega)
      obtain ⟨old,rbx,sp,len,same⟩ := before
      let d := k.val-start
      let move := weightMoves[d]'(remaining k le)
      obtain ⟨ext,registers⟩ := weights_move_run move prior.endpoint.refined.machine active (ip.trans (row k le)) step
      refine ⟨by unfold KernelTables; rw [ext],old,rbx,sp,len,?_⟩
      have next : k.val+1-start = d+1 := by dsimp [d]; omega
      rw [next,List.take_succ_eq_append_getElem (remaining k le),List.foldl_append]
      change u.regValue = assignWeight ((weightMoves.take d).foldl assignWeight old) move
      rw [←same]; exact funext registers)
    qh inv (k := b.steps) (by decide +kernel) (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc.trans (by decide +kernel)⟩
  obtain ⟨old,rbx,sp,len,done⟩ := reached.2
  have full : b.steps-start = weightMoves.length := by omega
  rw [full,List.take_length] at done
  have key : s.regValue .rdi = old .rbx+0x3060 := congrFun done .rdi
  have nonce : s.regValue .rsi = old .rsp+0x1e0 := congrFun done .rsi
  have buf : s.regValue .r8 = old .rbx+0x3080 := congrFun done .r8
  rw [rbx] at key buf
  rw [sp] at nonce
  exact ⟨congrArg BitVec.toNat key,congrArg BitVec.toNat nonce,congrArg BitVec.toNat (congrFun done .rdx),
    congrArg BitVec.toNat (congrFun done .rcx),congrArg BitVec.toNat buf,
    Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (congrFun done .r9))) len,df⟩

theorem weights_registers_forward (coverage : GateTransferCoverage) (source : WeightsBlockSource)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401398)
    (df : s.RFLAGS.DF = 0) : GcmRegisters .weights s :=
  weights_registers_when (fun _ => True) (fun _ => trivial) (fun _ iv => coverage.prior iv) (fun _ prior => source prior)
    trivial inv sel pc df

end ProvableZdr.Gate.Proof.CallSetup
