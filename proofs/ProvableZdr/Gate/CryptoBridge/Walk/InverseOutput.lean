import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelectCopy
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Field.Inverse.Tail.OutputResult
import P256.Proofs.Field.Inverse.Return
import P256.Proofs.Program.ScalarFrame.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field.Inverse Sec1
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At)
attribute [local instance] bodyBindings

private abbrev tag : ScalarStore := ⟨0x114226,4,.base 3 (.d8 32),8,.move (.reg 5)⟩

theorem outputRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first count s t value} {select : Bool}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (ran : Advances (returnBoundary initial) count s t)
    (pre : Pre s (returnBoundary initial)) (st : FrameState s t)
    (stack : ∀ a, (Stack.region s 880).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 40).Contains a → p256Owned w e a)
    (rip : t.RIP = 0x114204) (bp : t.regValue .rbp = if select then 1 else 0)
    (input : Nat256At t (stackPtr s - 168) value) (base : P256At image v (first+count) 0x114204 (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) (count+14) s u ∧ CalleeResult s u (returnBoundary initial) 40 880 ∧
      Nat256At u (s.regValue .rdi) value ∧ u.external[s.regValue .rdi+32]? = some (if select then 1 else 0) ∧
      P256At image v (first+(count+14)) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  obtain ⟨a,ten,frame,ip,resultBytes,resultFlag⟩ := output_stage_exact pre st rip bp input
  obtain ⟨marks,u,four,result,mem⟩ := finish_return_exact pre frame ip (ran.trans ten)
  have slot : registerRegion t .rsp 32 = MemoryRegion.mk (stackPtr s-168).toNat 32 := by
    change MemoryRegion.mk (stackPtr t).toNat 32 = _
    rw [st.rsp]
  have bounded : (MemoryRegion.mk (stackPtr s-168).toNat 32).Bounded :=
    stack_buffer_bounded pre.stack (offset := 168) (by decide) (by decide)
  have within (a : Nat) (hit : (MemoryRegion.mk (stackPtr s-168).toNat 32).Contains a) :=
    stack a (stack_buffer_contains pre.stack (offset := 168) (by decide) (by decide) hit)
  have cover := ownedRegisterCovers w v rc ep call fp src (child := t) (reg := .rsp) (bytes := 32)
    (by rwa [slot]) (fun a hit => within a (slot ▸ hit))
  have writable := ScalarFrame.output_writable pre (by decide) (fun _ h => h)
  obtain ⟨copied,ptr⟩ := FieldCopy.runKeeping image v rc ep call machine valid fp src entered (Nat.le_add_right _ _)
    (stackPtr s-168) (s.regValue .rdi) bounded (fun a hit => pre.stack.2.1 a
      (stack_buffer_contains pre.stack (offset := 168) (by decide) (by decide) hit))
    (slot ▸ cover) (by simpa using writable.add (len := 32) 0 (by decide))
    (fun i hi => output _ (output_contains pre (by omega)))
    (forWrapper image (fun tbl => FieldCopy tbl 4 3 8 0x114204 0x114226) inverseOutputCopy) base (by
      intro r q k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans ran))
      exact ⟨st.rsp,st.rbx⟩)
  have tagged : P256At image v (first+count+9) 0x11422a (fun _ => False) := by
    apply copied.advance src
    intro r p k here i
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have addr : tag.addr r = s.regValue .rdi+32 := by
      change r.GPR[gprIndex 3] + 32 = _
      rw [(ptr here).2]
    have word := writable.add (len := 1) 32 (by decide)
    have read := readable_of_grow word.toMemReadable (here.backedSince entered (by omega))
    have wr : DataWritable r (tag.addr r) (tag.bits/8) := by rw [addr]; exact ⟨read.low,read.mem,word.tables⟩
    have old := copied.paired.2 here
    have ready : KeyReady (ScalarStore.Incoming tag.op (fun _ => False)) r p k :=
      ⟨old.ram,old.shadow,old.kernel,fun f h => old.flags f h.1,fun f h => old.shadowFlags f h.1⟩
    obtain ⟨a,b,c,own,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here
      (forWrapper image (fun tbl => tag.Registered tbl) (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl))
      (cur.fullCPU.rip.symm.trans (copied.rip here)) ready (by trivial) (by trivial) (fun _ h => h.elim) wr (by
        intro z hit
        obtain ⟨j,hj,rfl⟩ := hit
        have zero : j = 0 := by change j < 1 at hj; omega
        subst j
        simpa [addr] using output _ (output_contains pre (i := 32) (by decide))) i
    exact ⟨a,b,c,own,after,held.rip⟩
  have moved : P256At image v (first+count+10) 0x11422d (fun _ => False) := tagged.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h)
  have pop : P256At image v (first+count+11) 0x114234 (fun _ => False) := moved.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h)
  obtain ⟨q,one,sp⟩ := marks.pop
  have toA := (entered.trans ran).trans ten
  have bx := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack pop (depth := 8)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x114234 1 3) (StackRow.register rfl rfl rfl)) (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toA.trans one))
      rw [sp,frame.rsp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl) (by decide)
  have bp' := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack bx.1 (depth := 0)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x114235 1 5) (StackRow.register rfl rfl rfl)) bx.2 (by decide)
  obtain ⟨z,three,spz,word⟩ := marks.ret
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack
    bp'.1 (target := (returnBoundary s).rip) (depth := 0)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x114236 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      have pos := bp'.2 here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toA.trans three))
      refine ⟨pos,?_⟩
      rw [word,frame.rsp,BitVec.sub_add_cancel]
      exact frame.saved.2.2) (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨u,ran.trans (ten.trans four),result,nat256At_copy resultBytes (fun i hi =>
    congrArg (fun m : Ram => m[_]?) mem),by rw [mem]; exact resultFlag,by simpa only [Nat.add_assoc] using returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
