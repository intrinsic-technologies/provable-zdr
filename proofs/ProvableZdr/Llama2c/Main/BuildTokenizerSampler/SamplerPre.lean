import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerState
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- Main and the selected heap establish malloc’s public precondition at its native entry. -/
theorem samplerNativePreOfRoom {l H s}
    (here : At l .sampler s) (loc : MainLocals l H s (Composition.reg s .rsp+8))
    (room : DataRoom s.external H (Budget.need 256000)) :
    let hc := heapCallAt l H s
    (mallocSpec (HeapReply (some l.tid))).pre hc hc.call.args s.external := by
  let base := Composition.reg s .rsp+8
  let hc := heapCallAt l H s
  have w : Llama2c.Calls.Window s.external (base+968) 32712 56 := loc.heap.window
  have sp : hc.call.rsp = (base+968)-976 := by
    rw [show hc.call.rsp = Composition.reg s .rsp from heapCallAt_rsp l H s]
    dsimp only [base]
    bv_normalize
  have rdi : word hc.call.args 7 = 256000 := (heapCallAt_rdi l H s).trans here.2.1.2
  have rd : Readable s.external hc.call.rsp 8 := by
    rw [sp]
    exact w.readAt (by decide : 976≤32712) (by decide)
  have off : ((base+968)-976).toNat = (base+968).toNat-976 := w.at_ (by decide : 976≤32712)
  have bound : hc.call.rsp.toNat+8≤AddressSpace.userAddressLimit := by
    rw [sp,off]
    have : (base+968).toNat+56≤AddressSpace.userAddressLimit := loc.top
    omega
  have retword : Composition.Word s hc.call.rsp 8 0x401240 := by
    rw [show hc.call.rsp = Composition.reg s .rsp from heapCallAt_rsp l H s]
    exact here.2.1.1
  have ret : hc.call.ret=0x401240 := loadOfWord rd (by decide) bound retword (by decide)
  have aligned : hc.call.rsp.toNat%16=8 := by
    rw [sp,off]
    have : (base+968).toNat % 16 = 8 := loc.abi
    have : 32712≤(base+968).toNat := w.low
    omega
  refine ⟨?_, ?rule⟩
  case rule =>
    change HeapRuleAt s.external.current (HeapReply (some l.tid))
    rw [here.1.current]
    exact fun _ h => h
  apply loc.heap.pre loc.layout.codeEq (d:=hc.call) rfl sp (by decide) (by decide)
    ⟨rd,ret ▸ (by decide : (0x401240#64).toNat < LinuxUserProofs.Memory.userLimit)⟩
    loc.fs loc.df aligned (by
      exact ⟨by decide, Or.inl (Nat.le_trans
        (by decide : (errnoAddr (0x418078 : Musl.Stdio.Ptr)).toNat+4≤0x419000) loc.layout.stackBase)⟩)
  · intro n request _
    rw [←Option.some.inj request, rdi]
    exact room
  · exact keepOffScratch loc

/-- The R35 room bound, main's preserved local frame and the public malloc cut
construct the native precondition on the CALL's own register file and memory. -/
theorem nativePreWithLocals {l ds H} (roomR : HeapRoom accounts l)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (heap : HeapAt l ds H)
    (here : At l .sampler (atPrefix l ds))
    (loc : MainLocals l H (atPrefix l ds) (Composition.reg (atPrefix l ds) .rsp+8)) :
    let s := atPrefix l ds
    let hc := heapCallAt l H s
    (mallocSpec (HeapReply (some l.tid))).pre hc hc.call.args s.external := by
  obtain ⟨_,selected,_⟩ := here.2.1.1
  exact samplerNativePreOfRoom here loc (samplerRoomAt here heap roomR ex selected)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
