import ProvableZdr.Llama2c.Musl.Fmt.Print.SnFlush
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringArgInput

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

set_option maxRecDepth 4096

theorem flushInput {vf : Call} {mid : Output} {inner : Call} {B D L k q}
    (h : SnFile B D L k q mid.store) (child : Vfprintf.FlushAt vf mid inner)
    (stream : Vfprintf.stream vf=stringFile B) (link : Vfprintf.coreSlot vf=B+392#64)
    (df : inner.args[22].get 1=0) :
    SnInput inner (B+344#64) (stringCookie B) (snBuffer B) (D+u64 k) q (2147483646-k) ∧
    snBytes D (stringFile B) inner.mem=snBytes D (stringFile B) mid.store ∧
    memLoad inner.mem (stringFile B) 32=memLoad mid.store (stringFile B) 32 := by
  have low := h.frame.low
  have outLow := h.out.low
  have fit := h.fit; have small := h.small; have bound := h.bound
  have count : snCount inner=0 := by unfold snCount; rw [child.count]; rfl
  have sp : inner.rsp=B+392#64 := child.sp.trans link
  have fp := child.file.trans stream
  have mem : inner.mem=memStore mid.store (B+392#64) Vfprintf.writePC := child.memory.trans (by rw [link])
  have step : KeptBytes mid.store inner.mem [(B+392#64,8)] := by rw [mem]; exact KeptBytes.store ..
  obtain ⟨file,quiet,flags⟩ := h.keep step (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; sn_arith low)
  have ret : inner.ret=Vfprintf.writePC := by
    unfold Call.ret; rw [sp,mem]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (h.frame.writeAt 392 8 (by decide) (by decide))
  have dstN := offNat outLow k (by omega)
  have cap : snCapacity inner q=q+1 := by unfold snCapacity; rw [count,Nat.add_zero]
  have dstAway {x : BitVec 64} {r : Nat} (a : B.toNat≤x.toNat) (z : x.toNat+r≤B.toNat+1328) :
      Apart inner.mem x r (D+u64 k) (snCapacity inner q) :=
    (file.frame.apartIn file.apart a z).sub outLow (by omega) (by omega)
  refine ⟨⟨?_,⟨sp ▸ file.frame.readAt 392 8 (by decide) (by decide),ret ▸ (by decide : Vfprintf.writePC.toNat<Memory.userLimit)⟩,df,
    file.frame.sub 344 56 (by decide) (by decide),fp ▸ file.frame.sub 848 232 (by decide) (by decide),
    file.frame.sub 832 16 (by decide) (by decide),file.out.regionNat (by omega) (by omega),by omega,by omega,
    fp ▸ file.cookie,fp ▸ file.wbase,fp ▸ file.buf,?_,file.cursor,file.room,?_,?_,
    ?_,?_,dstAway (by sn_arith low) (by sn_arith low),?_,dstAway (by sn_arith low) (by sn_arith low),?_⟩,quiet,flags⟩
  · rw [sp]; bv_omega
  · rw [fp,file.wpos]; bv_omega
  · intro a ha
    simp only [snSources,child.source,count,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · apply file.frame.read.sub <;> sn_arith low
    · exact ⟨by decide,fun j hj => by contradiction⟩
  · intro a ha w hw
    simp only [snSources,child.source,count,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · simp only [snWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · apply file.frame.apartNat <;> sn_arith low
      · apply file.frame.apartNat <;> sn_arith low
      · exact dstAway (by sn_arith low) (by sn_arith low)
    · intro j hj; contradiction
  · rw [fp]; apply file.frame.apartNat <;> sn_arith low
  · apply file.frame.apartNat <;> sn_arith low
  · rw [fp]; apply file.frame.apartNat <;> sn_arith low
  · rw [fp]; exact (dstAway (by sn_arith low) (by sn_arith low)).symm

end ProvableZdr.Llama2c.Musl.Fmt.Print
