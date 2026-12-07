import ProvableZdr.Llama2c.Compute.Forward.Softmax.Dispatch
import ProvableZdr.Llama2c.Compute.Forward.Softmax.Tail

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Divide the entire nonempty score prefix in place. For short heads the
    frozen code uses only the scalar and two-lane tails. For longer prefixes
    the packed loop runs once per group of four before the remainder. -/
theorem normalize {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img (128+17*((pos+1)/4)) (atBlock 70 (b70 π) v m) (atBlock 78 (b78 π) w n) ∧
      Restored v w m ∧ KeptBytes m n [(buf,4*(pos+1))] := by
  obtain ⟨a,choose,va⟩ := restore lookup p
  have pa : Input img.code π m (word a 4) buf pos := by rw [va.sp]; exact p
  by_cases small : pos<3
  · rw [ite_eq_left small] at choose
    obtain ⟨b,init,ax,dx,ab⟩ := startSmall lookup (v:=a) (m:=m)
    have vb := va.after ab
    have pb : Input img.code π m (word b 4) buf pos := by rw [vb.sp]; exact p
    have zero : aligned pos=0 := by unfold aligned; omega
    have nz : remainder pos ≠ 0 := by unfold remainder; omega
    obtain ⟨w,n,finish,bw,frame⟩ := tail lookup pb (MxcsrMasked.of_saved vb.controls mx) nz
      (by rw [ax,zero]; rfl) (by rw [dx,zero]; rfl)
    exact ⟨w,n,((choose.trans init).trans finish).mono (by omega),vb.after bw,frame⟩
  rw [ite_eq_right small] at choose
  obtain ⟨b,init,ax,dx,ab⟩ := startPacked lookup pa
  have vb := va.after ab
  have positive : 0<(pos+1)/4 := by omega
  have within_ : 16*((pos+1)/4)≤4*(pos+1) := by omega
  have fit : Fits 0 (16*((pos+1)/4)) (4*(pos+1)) := ⟨by omega,by omega⟩
  obtain ⟨c,k,body,bc,write⟩ := packed lookup positive (by rw [ax]; exact dx)
    (MxcsrMasked.of_saved vb.controls mx) (by rw [ax]; simpa using fit.read p.scores)
    (by rw [ax]; simpa using fit.write p.write)
  rw [ax] at write
  have frame : KeptBytes m k [(buf,4*(pos+1))] :=
    (KeptBytes.refl ..).extend write (List.mem_singleton_self _) (Nat.le_refl _) (by omega) p.write.1
  have vc := vb.after bc
  have pc : Input img.code π k (word c 4) buf pos := by rw [vc.sp]; exact p.after frame
  obtain ⟨d,branch,rax,rdx,cd⟩ := endPacked lookup pc
  have vd := vc.after cd
  have path := ((choose.trans init).trans body).trans branch
  by_cases done_ : remainder pos=0
  · rw [ite_eq_left done_] at path
    exact ⟨d,k,path.mono (by omega),vd,frame⟩
  rw [ite_eq_right done_] at path
  have pd : Input img.code π k (word d 4) buf pos := by rw [vd.sp]; exact p.after frame
  obtain ⟨w,n,finish,dw,rest⟩ := tail lookup pd (MxcsrMasked.of_saved vd.controls mx) done_ rax rdx
  exact ⟨w,n,(path.trans finish).mono (by omega),vd.after dw,
    frame.extend rest (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _) p.write.1⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
