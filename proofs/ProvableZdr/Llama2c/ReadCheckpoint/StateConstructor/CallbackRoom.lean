import ProvableZdr.Llama2c.Musl.Stdio.WriteEntry
import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Llama2c.Calls.ErrorRoom

namespace ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

/-- Physical facts at the reached __stdio_write activation. -/
structure Callback (c : Call) (above : Nat) (timers : Prop := NoArmedTimer c.mem) : Prop where
  stack : Window c.mem c.rsp 992 above
  top : 8≤above
  user : c.rsp.toNat≤AddressSpace.userAddressLimit
  floor : 0x419000≤c.rsp.toNat-992
  file : WriteRequest.file c=stderr
  bytes : WriteRequest.bytes c=0x413000
  count : WriteRequest.count c=15
  cursors : WriteRequest.pos c=WriteRequest.base c
  literal : Readable c.mem 0x413000 15
  input : WriteRequest.Input c 2
  tls : Tls c.mem (word c.args 53) c.rsp 992 above
  errno : Musl.errnoSlot c.mem (word c.args 53)=0x4180ac
  ret : c.ret.toNat<Memory.userLimit
  sys : HeapSys c.mem
  timer : timers

theorem Callback.source {c above timers} (h : Callback c above timers) {space}
    (selected : c.mem.currentSpace?=some space) : WriteRequest.Source c space := by
  have vec : WriteRequest.entries c=[⟨0x413000,15⟩] := by
    simp only [WriteRequest.entries,h.cursors,ite_true,WriteRequest.callerVec,h.bytes,h.count];rfl
  refine ⟨selected,h.sys.allocated.mapped,?_,?_,?_,?_,?_⟩
  · rw [vec];simp only [WriteRequest.iovAddr,h.cursors,ite_true,List.length_cons,List.length_nil]
    change (c.rsp-72).toNat+16≤_
    have addr : (c.rsp-72).toNat=c.rsp.toNat-72 := h.stack.at_ (k:=72) (by decide)
    have := h.stack.low;have := h.user;omega
  · intro v hv;rw [vec] at hv;obtain rfl := List.mem_singleton.mp hv;decide
  · intro v hv;rw [vec] at hv;obtain rfl := List.mem_singleton.mp hv;exact h.literal
  · intro v hv r hr;rw [vec] at hv;obtain rfl := List.mem_singleton.mp hv
    apply h.stack.outApart (b:=0x413000) (len:=15) ⟨by decide,.inl (Nat.le_trans (by decide) h.floor)⟩
    exact slotsIn c rfl (by decide) h.top _ r hr
  · rw [WriteRequest.byteCount,WriteRequest.buffered,h.cursors,BitVec.sub_self,h.count];decide

theorem errnoRange {c : Call} {r} (hr : r∈WriteRequest.errnoRanges c) :
    (∃ k∈[112,128,144], r=(c.rsp-BitVec.ofNat 64 k,8)) ∨
    r=(Musl.errnoSlot (WriteRequest.prepared c) (word c.args 53),4) := by
  simp only [WriteRequest.errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact .inl ⟨112,by decide,Prod.ext (by unfold WriteRequest.linkSlot;bv_omega) rfl⟩
  · exact .inl ⟨128,by decide,Prod.ext (by unfold WriteRequest.linkSlot;bv_omega) rfl⟩
  · exact .inl ⟨144,by decide,Prod.ext (by unfold WriteRequest.linkSlot;bv_omega) rfl⟩
  · exact .inr rfl

theorem Callback.scratch {c above timers} (h : Callback c above timers) : WriteRequest.Scratch c := by
  have fr := WriteRequest.frame c
  have w := h.stack.of_space fr.space
  have t := h.tls.kept h.stack fr (slotsIn c rfl (by decide) h.top _)
  have addr : WriteRequest.linkSlot c=c.rsp-112 := by unfold WriteRequest.linkSlot;bv_omega
  refine ⟨fun u sp fs => syscallRetOk w t (k:=112) (by decide) h.top u (sp.trans addr) fs,t.fsRead,?_,?_⟩
  · rw [addr];exact w.outApart (x:=(c.rsp-112,8)) t.fsOut ⟨112,by decide,by change 8≤112+above;omega,rfl⟩
  · intro i live r hr
    rcases errnoRange hr with ⟨k,member,rfl⟩|rfl
    · have hi : i.val≤12 := by rcases live with a|rfl|rfl <;> first | omega | decide
      have lk : 112≤k ∧ k≤144 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member;omega
      apply w.apartAt (k:=8*i.val) (k':=k) <;> first | omega | exact Nat.le_trans h.top (Nat.le_add_left _ _)
    · exact (w.outApart (x:=(StackWords.slot c i,8)) t.errnoOut ⟨8*i.val,by have := i.isLt;omega,by change 8≤8*i.val+above;have := h.top;omega,rfl⟩).symm

end ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
