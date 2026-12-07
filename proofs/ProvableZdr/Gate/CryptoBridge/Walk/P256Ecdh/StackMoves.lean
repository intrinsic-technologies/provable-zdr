import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards
import P256.Proofs.Program.StackBuffer
import P256.Proofs.Program.WrapperMemory
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev EcdhLocated {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat)
    (live : StatusFlag → Prop) (pc : BitVec 64) (depth : Nat) :=
  StackPush.Located table (EcdhFrame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick live pc depth

theorem ecdh_locate {e : Edge} {initial tick s pc depth live} (v : EntryView e.after initial)
    (base : EcdhAt v tick pc live) (path : Advances (returnBoundary initial) tick initial s)
    (ip : s.RIP = pc) (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 depth) :
    EcdhLocated v tick live pc depth :=
  ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
    (fun r => r.RIP = pc ∧ stackPtr r = stackPtr initial-BitVec.ofNat 64 depth) from ⟨s,path,ip,sp⟩).atState here.rawAdvances.1⟩

/-- Pair a scalar MOV store whose effective address lies in a known slot of the outer ECDH frame. -/
theorem ecdh_store_slot {h e ret state initial args f g n m tick off live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (row : x.Registered table) {value} (move : x.op = .move value)
    (start : EcdhAt v tick x.pc live) (pos : 0 < x.bits/8) (bottom : off ≤ 4104) (top : x.bits/8 ≤ off)
    (address : ∀ {r p k}, EcdhReach v tick r p k → x.addr r = stackPtr initial-BitVec.ofNat 64 off) :
    EcdhAt v (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have stack : Stack.Valid initial 4104 := raw.stackAvailable.1
  apply start.advance src
  intro r p k here i
  have addr := address here
  have word := stack_buffer_writable stack (fun a hit bad => call_stack_avoids raw a hit bad)
    (t := r) (fun a => (here.backed a).1) (offset := off) (len := x.bits/8) bottom (by omega) pos
  have data : DataWritable r (x.addr r) (x.bits/8) := by rw [addr]; exact ⟨word.low,word.mem,word.tables⟩
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := start.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming x.op live) r p k :=
    ⟨ready.ram,ready.shadow,ready.kernel,fun f q => ready.flags f q.1,fun f q => ready.shadowFlags f q.1⟩
  obtain ⟨t,q,u,owned,next,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (start.rip here)) rd
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) data
    (fun a hit => stackBytesInsideEntry (im := .p256) .ecdh v stack bottom top (addr ▸ hit)) i
  exact ⟨t,q,u,owned,next,held.rip⟩

/-- An arbitrary-width stack MOV may span two pages. The callee's contiguous
stack allocation supplies the data guard and bounds every byte of the store. -/
theorem ecdh_stack_move {h e ret state initial args f g n m tick depth disp off live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (row : x.Registered table) {value} (move : x.op = .move value)
    (base : EcdhLocated v tick live x.pc depth) (effective : ∀ s : RamState, x.addr s = stackPtr s + BitVec.ofNat 64 disp)
    (slot : depth = off + disp) (pos : 0 < x.bits/8) (bottom : off ≤ 4104) (top : x.bits/8 ≤ off)
    (keeps : RegisterEffect.PreservesStack table x.pc) : EcdhLocated v (tick+1) live (x.pc + BitVec.ofNat 64 x.length) depth := by
  have start : EcdhAt v tick x.pc live := ⟨base.paired,fun here => (base.position here).1⟩
  apply RegisterEffect.AtPC.withStack src base _ keeps
  apply ecdh_store_slot v rc ep call machine valid fp src x row move start pos bottom top
  intro r p k here
  rw [effective,(base.position here).2,slot,BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_add_cancel]

end ProvableZdr.Gate.CryptoBridge.P256Body
