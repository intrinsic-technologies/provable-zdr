import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Musl.Libm.Sqrt
import ProvableZdr.Llama2c.Musl.Libm.Scratch
import ProvableZdr.Llama2c.Img.Evals84
import ProvableZdr.Llama2c.Img.Evals91
import ProvableZdr.Llama2c.Img.Evals92

namespace ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

noncomputable abbrev π := Img.place_forward
theorem lookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

private theorem sqrtLookup : Img.image.func "sqrtf" = some (Img.Fn.sqrtf.ir Img.place_sqrtf) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.sqrtf.fn,Img.place_sqrtf⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "sqrtf")) rfl

noncomputable def slowOne := π.pc code 1308+8+(π.rel32 code 44).signExtend 64
def writes (sp : BitVec 64) : List Range := [(sp+8,4),(sp-8,8)]

structure Space (m : KernelData) (sp : BitVec 64) : Prop where
  one : Readable m slowOne 4
  slot : Readable m (sp+8) 4
  save : Writable Img.image.code m (sp+8) 4
  retRead : Readable m (sp-8) 8
  push : Writable Img.image.code m (sp-8) 8
  distinct : Apart m (sp+8) 4 (sp-8) 8
  width : Readable m (sp+92) 4
  dim : memLoad m (sp+92) 32 = 4096
  apart : ∀ r ∈ writes sp, Apart m (sp+92) 4 r.1 r.2

structure Post (v w : Regs) : Prop where
  sp : word w 4 = word v 4
  regs : CalleeSavedKept v w
  bound : word w 9 = 4095

inductive CallSite | ffn | finalNorm

def CallSite.label : CallSite → Nat | .ffn => 174 | .finalNorm => 217
noncomputable def CallSite.body : CallSite → Body KernelData | .ffn => b174 π | .finalNorm => b217 π
noncomputable def CallSite.target : CallSite → Body KernelData | .ffn => b175 π | .finalNorm => b218 π
noncomputable def CallSite.pc (s : CallSite) := π.pc code (match s with | .ffn => 1087 | .finalNorm => 1300)

structure CallSpace (m : KernelData) (sp : BitVec 64) : Prop where
  slot : Readable m (sp+8) 4
  save : Writable Img.image.code m (sp+8) 4
  retRead : Readable m (sp-8) 8
  push : Writable Img.image.code m (sp-8) 8
  distinct : Apart m (sp+8) 4 (sp-8) 8

/-- Both scalar fallback calls save R9D in the same caller stack slot before
    entering the linked sqrtf. Check the site's own return PC and continuation. -/
theorem invoke (s : CallSite) {v : Regs} {m} (p : CallSpace m (word v 4)) (mx : MxcsrMasked v) :
    ∃ w k, StepsLe Img.image 8 (atBlock s.label s.body v m) (atBlock (s.label+1) s.target w k) ∧
      word w 4 = word v 4 ∧ CalleeSavedKept v w ∧
      memLoad k (word v 4+8) 32 = (word v 9).setWidth 32 ∧ KeptBytes m k (writes (word v 4)) := by
  let pc := s.pc
  let spill := memStore m (word v 4+8) ((word v 9).setWidth 32)
  let k := memStore spill (word v 4-8) pc
  have f : KeptBytes m spill [(word v 4+8,4)] := KeptBytes.store ..
  have g : KeptBytes spill k [(word v 4-8,8)] := KeptBytes.store ..
  have frame := f.trans g
  have site : ∃ a, (atBlock s.label s.body v m).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "sqrtf" a k [.call "forward" (s.label+1) (some ⟨64,pc⟩)]) ∧
      word a 4 = word v 4-8 ∧ CalleeSavedKept v a := by
    have save := p.save
    have push := p.push
    simp only [word] at save push
    cases s <;> simp only [CallSite.label,CallSite.body,atBlock,Thread.blockStep_enter lookup,b174_eval,b217_eval,
      save,writable_memStore_iff,push,↓reduceIte,Thread.transfer_call_fn]
    all_goals
      refine ⟨?_,?step,?_,?_⟩
      case step => rfl
      · rfl
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,sp,kept⟩ := site
  let c : Call := ⟨a,k⟩
  have rsp : c.rsp = word v 4-8 := sp
  have ret : c.ret = pc := by
    unfold Call.ret; rw [rsp]
    exact memLoad_memStore_kernel Img.image.code spill _ (by decide) (by decide) pc (f.writable p.push)
  have user : pc.toNat < Memory.userLimit := by cases s <;> decide +kernel
  have pre : Musl.Libm.scalarSpec.pre c a k :=
    ⟨⟨rfl,rfl⟩,⟨rsp ▸ frame.readable p.retRead,ret ▸ user⟩,kept.masked mx⟩
  obtain ⟨o,⟨abi,same,_⟩,resume⟩ := StepsLe.call (Musl.Libm.sqrtf_within sqrtLookup) lookup step pre
  have accepts : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have entry : Thread.enter Img.image "forward" (s.label+1) o.values o.store [] = some (atBlock (s.label+1) s.target o.values o.store) := by
    cases s <;> rw [Thread.enter_of_func lookup] <;> rfl
  have saved : memLoad k (word v 4+8) 32 = (word v 9).setWidth 32 := by
    refine (g.load p.slot.1 ?_).trans (memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ p.save)
    intro r hr
    simp only [List.mem_singleton] at hr
    exact hr ▸ Apart.of_space' f.space p.distinct
  change o.store = k at same
  refine ⟨o.values,o.store,(resume _ accepts entry).mono (by change max 1 ((counts s.label).length-0)+(2+1) ≤ 8; cases s <;> decide),?_,kept.trans abi.2.2,same ▸ saved,same ▸ frame⟩
  rw [abi.2.1,rsp]; exact BitVec.sub_add_cancel ..

/-- The negative square-root branch executes the linked sqrtf, reloads R9D
    and computes the reciprocal in the caller. -/
theorem slow {v m} (p : Space m (word v 4)) (mx : MxcsrMasked v) (bound : word v 9 = 4095) :
    ∃ w k, StepsLe Img.image 19 (atBlock 217 (b217 π) v m) (atBlock 197 (b197 π) w k) ∧
      Post v w ∧ KeptBytes m k (writes (word v 4)) := by
  obtain ⟨a,k,invoke,sp,kept,saved,frame⟩ :=
    invoke .finalNorm ⟨p.slot,p.save,p.retRead,p.push,p.distinct⟩ mx
  have rd : Readable k (Value.get 64 a[4]+8) 4 := by
    change Readable k (word a 4+8) 4; rw [sp]; exact frame.readable p.slot
  have reload : ∃ b, (atBlock 218 (b218 π) a k).blockStep Img.image = .next (atBlock 221 (b221 π) b k) ∧
      word b 4 = word a 4 ∧ CalleeSavedKept a b ∧ word b 9 = (memLoad k (word a 4+8) 32).setWidth 64 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b218_eval]
    simp only [rd,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨b,load,stack,ab,r9⟩ := reload
  have sb := stack.trans sp
  have r9b : word b 9 = 4095 := by rw [r9,sp,saved,bound]; decide
  have dim : memLoad k (Value.get 64 b[4]+92) 32 = 4096 := by
    change memLoad k (word b 4+92) 32 = _
    rw [sb]
    exact (frame.load p.width.1 p.apart).trans p.dim
  have wd : Readable k (Value.get 64 b[4]+92) 4 := by
    change Readable k (word b 4+92) 4; rw [sb]; exact frame.readable p.width
  have one : Readable k (π.pc code 1308+8+(π.rel32 code 44).signExtend 64) 4 := frame.readable p.one
  have masks := (kept.trans ab).masked mx
  change (Value.get 32 b[39]).extractLsb' 7 6 = 63 at masks
  have ok : (!(cmpSpec (4096 : BitVec 32) 1).ZF) = true := by decide
  have leave : ∃ w, (atBlock 221 (b221 π) b k).blockStep Img.image = .next (atBlock 197 (b197 π) w k) ∧
      word w 4 = word b 4 ∧ CalleeSavedKept b w ∧ word w 9 = word b 9 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b221_eval]
    extract_lets
    simp only [one,wd,masks,dim,ok,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls b⟩,rfl⟩
  obtain ⟨w,exit_,sw,bw,r9w⟩ := leave
  have s1 := StepsLe.blockAt lookup load (by decide : max 1 (counts 218).length ≤ 3)
  have s2 := StepsLe.blockAt lookup exit_ (by decide : max 1 (counts 221).length ≤ 8)
  exact ⟨w,k,((invoke.trans s1).trans s2).mono (by decide),⟨sw.trans sb,(kept.trans ab).trans bw,r9w.trans r9b⟩,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.RMSNorm.Root
