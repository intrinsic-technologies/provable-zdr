import ProvableZdr.Gate.Contracts.CallSetup.PointTables
import ProvableZdr.Gate.Contracts.CallSetup.BufferPush
import ProvableZdr.Gate.Contracts.CallSetup.P256Arguments

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Crypto X86 Prelude P256.Spec.Program.Routines
set_option maxRecDepth 8192

theorem point_slice {k : PointSite} {h e ret} {data : ByteArray} (m : Control.MachineControl h e.before) (call : CryptoCall .p256 e ret)
    (pc : e.before.RIP.toNat = k.pc) (desc : PointDescriptors k e.before) (regs : PointEntryRegisters k e.after)
    (i : Fin k.inputs.length) (size : data.size = k.inputs[i].size) (rd : bytesAt e.before k.inputs[i].start data) :
    P256Slice e.after i.val k.inputs[i].start data := by
  have bounds : ∀ x ∈ k.inputs, 0x4479d0 ≤ x.start ∧ x.start+x.size ≤ 0x554728 := by cases k <;> decide +kernel
  have inside := bounds k.inputs[i] (List.getElem_mem i.isLt)
  have top : reg e.before .rsp ≤ 0x4479d0 := by rw [(call_stack m call).1]; split <;> decide
  obtain ⟨_,words⟩ := desc.after m call pc
  obtain ⟨p,l⟩ := words i
  refine ⟨by omega,?_,?_,call_preserves_buffer m call (by omega) (by omega) rd⟩
  · rw [regs.ptr]; exact p
  · rw [regs.len,size]; exact l

theorem point_valid {k : PointSite} {h e ret} (m : Control.MachineControl h e.before) (call : CryptoCall .p256 e ret)
    (pc : e.before.RIP.toNat = k.pc) (entry : e.after.RIP.toNat = k.fn.entryAddress.toNat)
    (desc : PointDescriptors k e.before) (regs : PointEntryRegisters k e.after)
    (data : List ByteArray) (count : reg e.after .rsi = data.length)
    (seen : slicesAt e.after (reg e.after .rdi) (reg e.after .rdx) data)
    (args : k.fn.arguments data.toArray = true)
    (bound : 8+k.fn.outputBytes data.toArray ≤ 73)
    (resultSize : k.fn.accepts data.toArray = true →
      8+k.fn.outputBytes data.toArray = if k.pc = 0x402288 then 40 else 73) :
    ∃ (r : Machine.RamState) (v : EntryView e.after r), MachineReady r ∧
      @ValidCall (Platform.Profile.bindings 0) k.fn r data ∧ Footprint v .p256 := by
  letI : Machine.Bindings := Platform.Profile.bindings 0
  have normal : e.before.RIP ≠ 0x40659f := by intro bad; rw [bad] at pc; cases k <;> contradiction
  have geo : CryptoImage.p256.output e.after = (0x447bb0,73) := by
    change (reg e.after .rcx,reg e.after .r8) = _; rw [regs.output,regs.capacity]
  obtain ⟨r,v,env⟩ := key_entry m call normal desc.direction (by rw [geo]; decide) (by rw [geo]; decide)
  obtain ⟨heap,words⟩ := desc.after m call pc
  obtain ⟨ss,contents,tables,used⟩ := k.tables env regs data (count.symm.trans regs.count) seen words
  have layout := k.layout env call data ss used ((call_push m call).df.trans desc.direction) regs.output regs.arena bound resultSize
  have retPC := return_pc call
  exact ⟨r,v,env.ready,p256ValidCall v entry ret (return_word call) (by omega) count regs.capacity heap
    (by cases k <;> rfl) args contents tables layout,env.footprint⟩

end ProvableZdr.Gate.Proof.CallSetup
