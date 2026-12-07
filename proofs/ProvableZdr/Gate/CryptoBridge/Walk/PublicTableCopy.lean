import ProvableZdr.Gate.CryptoBridge.Walk.PublicTablePrepared
import ProvableZdr.Gate.CryptoBridge.Walk.CopySchedule
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.Copy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish
attribute [local instance] bodyBindings

/-- Pair the indirect memcpy CALL through the measured slot, its three REP phases,
and the RET to the first multiply-argument instruction at 0x10e938. -/
theorem publicTableCopy {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial t)
    (atCall : P256At image v tick 0x10e932 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (frame : FrameState s t 65 3352 1944) (pc : t.RIP = 0x10e932)
    (source : t.regValue .rsi = stackPtr s-1680) (destination : t.regValue .rdi = stackPtr s-912)
    (count : t.regValue .rdx = 768)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧ P256At image v (tick+fuel) 0x10e938 ∧
      FrameState s u 65 3352 1944 ∧ u.RIP = 0x10e938 ∧
      (∀ i < 768, u.external[stackPtr s-912+BitVec.ofNat 64 i]? = t.external[stackPtr s-1680+BitVec.ofNat 64 i]?) ∧
      (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = t.regValue r) ∧
      (∀ i < 65, u.external[stackPtr s-1784+BitVec.ofNat 64 i]? = t.external[stackPtr s-1784+BitVec.ofNat 64 i]?) := by
  let key := p256Key image
  obtain ⟨c,u,copy,post⟩ := copy_call_tracked pre frame pc source destination count
  have entered : P256At image v (tick+1) 0x11c930 (fun _ => False) := by
    apply atCall.advance src
    intro r p k reached i
    have same := RunResult.outOfFuel.inj (Option.some.inj (reached.rawAdvances.1.symm.trans path))
    subst r
    have addr : pushAddr t = stackPtr s-1952 := scalar_call_address frame
    have writable := writable_of_grow (stack_sub_writable8 pre.stack (offset := 1952)
      (fun a hit tab => pre.avoids _ (by simp) a hit (.inr tab)) (by decide) (by decide)) frame.allocated
    have data : DataWritable t (pushAddr t) 8 := by rw [addr]; exact ⟨writable.low,writable.mem,writable.tables⟩
    obtain ⟨row,word,_⟩ := IndirectCall.p256_checked (s := ⟨0x10e932,0xf5bc0,0x11c930⟩) (by decide)
    have measured : IndirectCall.MeasuredWord (operation w).2.image (IndirectCall.slot 0x10e932 0xf5bc0) 0x11c930 := by
      rw [image]; exact word
    obtain ⟨_,_,_,_,cur⟩ := reached.cursor src
    obtain ⟨r',p',k',owned,ready,target,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src reached
      (forWrapper image (fun b => IndirectCall.Registered b 0x10e932 0xf5bc0) row)
      (cur.fullCPU.rip.symm.trans pc) measured (atCall.paired.2 reached) data (fun a hit => by
        rw [addr] at hit
        exact inside _ (stack_contains pre (offset := 1952) (len := 8) (by decide) (by decide) hit)) i
    exact ⟨r',p',k',owned,ready,target⟩
  have entry := path.trans copy.enter
  have input := ownedRegisterCovers w v rc ep call fp src copy.valid.inputBounded
    (fun a hit => inside a (nestedRegisterRegion pre.stack copy.source (by decide) (by decide) hit))
  have toRet := copySchedulePrefix image v rc ep call machine valid fp src entry entered copy.valid copy.schedule
    (fun j short => by
      simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using input ⟨j,short⟩)
    (fun j short => by
      rw [copy.destination]
      exact inside _ (stack_contains pre (offset := 912) (len := 768) (by decide) (by decide) ⟨j,short,rfl⟩))
  obtain ⟨top,atTop,retState,_⟩ := copy.schedule.retAt
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entry (by omega)
    copy.valid.stack (fun a hit => inside a (nestedSubframe pre.stack copy.rsp (by decide) hit))
    toRet (depth := 0) (target := 0x10e938) (forWrapper image (fun b => ∃ row, b.lookup 0x11c95e = some row ∧ row.bytes = [0xc3])
      ⟨_,rfl,rfl⟩) (fun reached => by
        have same := RunResult.outOfFuel.inj (Option.some.inj (reached.rawAdvances.1.symm.trans (entry.trans atTop)))
        rw [same]
        exact ⟨by simpa using retState.stackPtr_eq,(retState.stackTop_eq copy.valid (Nat.le_refl _)).trans copy.word⟩)
    (by decide) (by decide)
  exact ⟨1+(tableCopyRetTick c+1),u,copy.enter.trans copy.returned,
    by simpa only [tableCopyRetTick,Nat.add_assoc] using returned,post⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
