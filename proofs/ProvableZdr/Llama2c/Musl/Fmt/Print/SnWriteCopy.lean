import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteEntry
import ProvableZdr.Llama2c.Musl.Fmt.Print.RegionCopy

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- The two memcpy sites share the callback stack slot and retain RBX
across the call for updating the cookie. -/
inductive SnSpan where | pending | fresh

def SnSpan.label : SnSpan → Nat | .pending => 4 | .fresh => 6
def SnSpan.pc : SnSpan → BitVec 64 | .pending => 0x4101fe | .fresh => 0x410221
noncomputable def SnSpan.body : SnSpan → Placement → Body KernelData
  | .pending => Fn.sn_write.b4 | .fresh => Fn.sn_write.b6
noncomputable def SnSpan.next : SnSpan → Placement → Body KernelData
  | .pending => Fn.sn_write.b5 | .fresh => Fn.sn_write.b7
def SnSpan.source (s : SnSpan) (v : Regs) := match s with | .pending => word v 6 | .fresh => word v 14
def SnSpan.amount (s : SnSpan) (v : Regs) := match s with | .pending => word v 3 | .fresh => word v 0

private theorem pendingPC : place_sn_write.pc Fn.sn_write.code 37=SnSpan.pending.pc := by decide +kernel
private theorem freshPC : place_sn_write.pc Fn.sn_write.code 47=SnSpan.fresh.pc := by decide +kernel

private theorem snCopyCall (which : SnSpan) {S v m} (sp : word v 4=S+8#64) (wr : Writable code m S 8)
    (s : List (Frame KernelData)) :
    ∃ d, CopyActivation d m (which.source v) (word v 7) (which.amount v) S which.pc ∧ CalleeSavedKept v d.args ∧
      d.args[22]=v[22] ∧ (snAt which.label which.body v m s).blockStep image=
        .ofOption (Thread.enterFn image "memcpy" d.args d.mem (.call "sn_write" (which.label+1) (some ⟨64,which.pc⟩)::s)) := by
  have slot : v[4].get 64-8=S := by change word v 4-8=S; rw [sp]; bv_omega
  cases which
  all_goals
    refine ⟨⟨?_,?_⟩,?facts,?saved,?df,?edge⟩
    case edge =>
      rw [Thread.blockStep_enter lookupSnWrite]
      simp only [SnSpan.body,SnSpan.label]
      first | rw [Fn.sn_write.b4_eval] | rw [Fn.sn_write.b6_eval]
      simp only [slot,image_code,wr,↓reduceIte,pendingPC,freshPC]; rfl
    case facts => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    case saved => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    case df => rfl

/-- Empty spans bypass these sites. Each reached site copies its full
span and resumes in the callback with the original source bytes and a
footprint confined to the return link and destination. -/
theorem snWriterCopy (which : SnSpan) {c S cookie v m} (r : SnRegisters c S cookie v)
    (window : CopyWindow m (which.source v) (word v 7) (which.amount v) S) (df : c.args[22].get 1=0)
    (s : List (Frame KernelData)) :
    ∃ o : CFG.Output Value KernelData Reg.count, StepsLe image (Memcpy.bound (which.amount v).toNat+4)
      (snAt which.label which.body v m s) (snAt (which.label+1) which.next o.values o.store s) ∧
      SnRegisters c S cookie o.values ∧ word o.values 3=word v 3 ∧
      KeptBytes m o.store [(S,8),(word v 7,(which.amount v).toNat)] ∧
      ∀ i<(which.amount v).toNat, memByte o.store (word v 7+BitVec.ofNat 64 i)=
        memByte m (which.source v+BitVec.ofNat 64 i) := by
  obtain ⟨d,a,saved,dir,edge⟩ := snCopyCall which r.sp window.linkWrite s
  have low : which.pc.toNat<Memory.userLimit := by cases which <;> decide
  have pre := a.pre window (dir ▸ r.df ▸ df) low
  obtain ⟨o,post,path⟩ := StepsLe.call memcpy_region_within (c:=d) lookupSnWrite edge pre
  have copied := a.copied window post
  obtain ⟨abi,_,direction,_,_⟩ := post
  have pc := a.ret window
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,which.pc⟩) o.tag=true := by rw [tag]; simp [Frame.accepts]
  have enter : Thread.enter image "sn_write" (which.label+1) o.values o.store s=some
      (snAt (which.label+1) which.next o.values o.store s) := by
    rw [Thread.enter_of_func lookupSnWrite]; cases which <;> rfl
  have keep := saved.trans abi.2.2
  refine ⟨o,(path _ accept enter).mono ?_,⟨?_,keep.2.1.trans r.file,keep.2.2.2.1.trans r.cookie,
    keep.2.2.2.2.1.trans r.fresh,keep.2.2.1.trans r.count,keep.2.2.2.2.2.1.trans r.high,
    keep.2.2.2.2.2.2.trans r.ctrl,(direction.trans dir).trans r.df⟩,keep.1,copied⟩
  · change max 1 (Fn.sn_write.counts which.label).length+(Memcpy.bound (word d.args 2).toNat+1)≤_
    rw [a.amount]; cases which <;> change _+(_+1)≤_ <;> simp [SnSpan.label,Fn.sn_write.counts] <;> omega
  · rw [abi.2.1,a.sp]; rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print
