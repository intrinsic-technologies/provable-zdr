import ProvableZdr.Llama2c.Compute.Forward.Softmax.Normalize
import ProvableZdr.Llama2c.Compute.Forward.Softmax.Frame

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Run one complete inlined attention softmax from the first maximum load
    through the last normalization store. The block 78 memset caller receives
    the original R9 and the zero-extended low half of the original RBX. -/
theorem head (look : Musl.Libm.Expf.Lookups img πe) {v : Regs} {m buf pos}
    (p : Division.Input img.code π m (word v 4) buf pos) (mx : MxcsrMasked v)
    (s : Exp.Space img.code π πe m (word v 4)) (inj : AllInjective m) (bottom : 12≤(word v 4).toNat)
    (last : memLoad m (word v 4+152) 64 = BitVec.ofNat 64 (4*pos))
    (stop : word v 13 = Exp.scoreAt buf (pos+1))
    (save : Writable img.code m (word v 4+80) 4) (maximum : Writable img.code m (word v 4+24) 4) :
    ∃ w n, StepsLe img (159+10*pos+72*(pos+1)+17*((pos+1)/4)) (atBlock 64 (b64 π) v m) (atBlock 78 (b78 π) w n) ∧
      word w 3 = ((word v 3).setWidth 32).setWidth 64 ∧ word w 4 = word v 4 ∧ word w 9 = word v 9 ∧
      word w 5 = word v 5 ∧ word w 12 = word v 12 ∧ word w 13 = word v 13 ∧ word w 14 = word v 14 ∧
      savedControls w = savedControls v ∧ KeptBytes m n (Scan.writes (word v 4) buf pos) := by
  have base : Maximum.base v m = buf := p.base
  have start : Maximum.Input v m pos :=
    ⟨p.bound,by simpa using (⟨by decide,by decide⟩ : Fits 0 160 168).read p.stack,p.count,last,base.symm ▸ p.scores⟩
  have apart : ∀ r ∈ (word v 4+24,4)::Scan.expWrites (word v 4) buf pos, Apart m (word v 4+80) 4 r.1 r.2 :=
    Scan.scratchApart p inj bottom (⟨by decide,by decide⟩ : Fits 80 4 168) (by decide)
  obtain ⟨a,k,scans,sp,_,r13,r15,bp,r12,r14,controls,saved,writes⟩ :=
    Scan.run lookup look start mx s (base.symm ▸ p.write) (base.symm ▸ stop) save maximum (base.symm ▸ apart)
  rw [base] at writes
  have pa : Division.Input img.code π k (word a 4) buf pos := by rw [sp]; exact Scan.divisionInput p inj bottom writes
  obtain ⟨w,n,divide,r,normalized⟩ := Division.normalize lookup pa (MxcsrMasked.of_saved controls mx)
  have member_ : (buf,4*(pos+1)) ∈ Scan.writes (word v 4) buf pos := by
    simp [Scan.writes,Scan.expWrites,Exp.stackWrites]
  exact ⟨w,n,(scans.trans divide).mono (by omega),by rw [r.bx,sp,saved],r.sp.trans sp,r.width.trans r15,
    (congrArg (Value.get 64) r.bp).trans bp,(congrArg (Value.get 64) r.r12).trans r12,
    (congrArg (Value.get 64) r.r13).trans r13,(congrArg (Value.get 64) r.r14).trans r14,r.controls.trans controls,
    writes.extend normalized member_ (Nat.le_refl _) (Nat.le_refl _) p.write.1⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax
