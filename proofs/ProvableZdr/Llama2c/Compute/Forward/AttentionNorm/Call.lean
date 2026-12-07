import ProvableZdr.Llama2c.Compute.Forward.AttentionNorm.Spill
import ProvableZdr.Llama2c.Img.Evals93

namespace ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
private noncomputable abbrev img := Img.image
set_option maxRecDepth 18000

noncomputable def pc := π.pc code 1358

/-- Check the call into the linked two-instruction sqrtf and its return to
    block 231. The five caller saves and the hardware return word are explicit. -/
theorem call {v m} (s : CallSpace m (word v 4)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 9 (atBlock 230 (b230 π) v m) (atBlock 231 (b231 π) w n) ∧
      word w 4=word v 4 ∧ CalleeSavedKept v w ∧ Saved v n ∧ KeptBytes m n (writes (word v 4)) := by
  let sp := word v 4
  let k := memStore (spill v m) (sp-8) pc
  have before := frame v m
  have f : KeptBytes m k (writes sp) := before.trans (KeptBytes.store ..)
  have w32 : Writable img.code m (word v 4+32) 4 := s.stack.writeAt 32 4 (by decide) (by decide)
  have w24 : Writable img.code m (word v 4+24) 4 := s.stack.writeAt 24 4 (by decide) (by decide)
  have w16 : Writable img.code m (word v 4+16) 8 := s.stack.writeAt 16 8 (by decide) (by decide)
  have w8 : Writable img.code m (word v 4+8) 8 := s.stack.writeAt 8 8 (by decide) (by decide)
  have w64 : Writable img.code m (word v 4+64) 4 := s.stack.writeAt 64 4 (by decide) (by decide)
  have push := s.push
  have entry : ∃ a, (atBlock 230 (b230 π) v m).blockStep img=.ofOption (Thread.enterFn img "sqrtf" a k [.call "forward" 231 (some ⟨64,pc⟩)]) ∧
      word a 4=sp-8 ∧ CalleeSavedKept v a := by
    simp only [word] at w32 w24 w16 w8 w64 push
    unfold atBlock; rw [Thread.blockStep_enter lookup,b230_eval]
    simp only [writable_memStore_iff,w32,w24,w16,w8,w64,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,move,asp,kept⟩ := entry
  let c : Call := ⟨a,k⟩
  have rsp : c.rsp=sp-8 := asp
  have ret : c.ret=pc := by unfold Call.ret; rw [rsp]; exact memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ (before.writable s.push)
  have user : pc.toNat<Memory.userLimit := by decide +kernel
  have pre : Musl.Libm.scalarSpec.pre c a k := ⟨⟨rfl,rfl⟩,⟨rsp ▸ f.readable s.ret,ret ▸ user⟩,kept.masked mx⟩
  have sqrt : img.func "sqrtf"=some (Img.Fn.sqrtf.ir Img.place_sqrtf) := Image.ofList_func (code:=Img.code) Img.namesNodup
    (e:=⟨Img.Fn.sqrtf.fn,Img.place_sqrtf⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "sqrtf")) rfl
  obtain ⟨o,⟨abi,same,_⟩,resume⟩ := StepsLe.call (Musl.Libm.sqrtf_within sqrt) lookup move pre
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag=true := by rw [abi.1,ret]; simp
  have dest : Thread.enter img "forward" 231 o.values o.store []=some (atBlock 231 (b231 π) o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have go := resume _ accept dest
  refine ⟨o.values,o.store,go.mono (by change max 1 ((counts 230).length-0)+(2+1)≤9; decide),?_,kept.trans abi.2.2,same ▸ saved s pc,same ▸ f⟩
  rw [abi.2.1,rsp]; exact BitVec.sub_add_cancel ..

end ProvableZdr.Llama2c.Compute.Forward.AttentionNorm
