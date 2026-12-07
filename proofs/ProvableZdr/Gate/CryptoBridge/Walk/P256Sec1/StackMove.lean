import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

/-- Preserve the current stack depth across an unaligned byte, dword or qword
store. The write stays within the original gate invocation's stack region. -/
theorem moveAtDepth {h e ret state initial f g n m j live depth offset displacement}
    {w : Wrapper} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) {value : StoreSource x.bits} (row : x.Registered (keyBodyTable w key)) (move : x.op = .move value)
    (start : StackPush.Located (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after j live x.pc depth)
    (address : ∀ s : RamState, x.addr s = stackPtr s + BitVec.ofNat 64 displacement)
    (slot : depth = offset + displacement) (kept : RegisterEffect.PreservesStack (keyBodyTable w key) x.pc)
    (avoids : (Stack.region initial w.stackBudget).Avoids
      (fun a => P256.Spec.Program.Routines.InProgram a ∨ P256.Spec.Program.Routines.InPageTables a))
    (fit : offset ≤ w.stackBudget) (extent : x.bits/8 ≤ offset) (positive : 0 < x.bits/8) :
    StackPush.Located (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (j+1) live (x.pc+BitVec.ofNat 64 x.length) depth := by
  have base : BodyAt w key v j x.pc live := ⟨start.paired,fun here => (start.position here).1⟩
  apply RegisterEffect.AtPC.withStack src start _ kept
  apply base.advance src
  intro t p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have addr : x.addr t = stackPtr initial - BitVec.ofNat 64 offset := by
    rw [address,(start.position here).2,slot,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have stack := stackOfValid w valid
  have wr := stack_buffer_writable stack avoids (fun a => (here.backed a).1) fit (by omega) positive
  have data : DataWritable t (x.addr t) (x.bits/8) := addr ▸ ⟨wr.low,wr.mem,wr.tables⟩
  have rd := base.paired.2 here
  have ready : KeyReady (ScalarStore.Incoming x.op live) t p k :=
    ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f h.1,fun f h => rd.shadowFlags f h.1⟩
  obtain ⟨u,q,z,own,next,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (base.rip here)) ready
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) data
    (fun a hit => stackBytesInsideEntry w v stack fit extent (addr ▸ hit)) i
  exact ⟨u,q,z,own,next,held.rip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
