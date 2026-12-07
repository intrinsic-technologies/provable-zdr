import ProvableZdr.Llama2c.Compute.Forward.Softmax.TailSites

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Maximum (Live)

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Handle one, two or three remaining scores, including the path with a
    two-score division followed by a single scalar division. -/
theorem tail {v : Regs} {m buf pos} (p : Input img.code π m (word v 4) buf pos) (mx : MxcsrMasked v)
    (left : remainder pos ≠ 0) (start : word v 0 = BitVec.ofNat 64 (aligned pos))
    (index : word v 2 = BitVec.ofNat 64 (aligned pos)) :
    ∃ w n, StepsLe img 88 (atBlock 74 (b74 π) v m) (atBlock 78 (b78 π) w n) ∧
      Live v w ∧ KeptBytes m n [(buf,4*(pos+1))] := by
  obtain ⟨a,choose,ax,cnt,dx,va⟩ := selectTail lookup p start
  have sp : word a 4 = word v 4 := congrArg (Value.get 64) va.kept.2.1
  have pa : Input img.code π m (word a 4) buf pos := by rw [sp]; exact p
  have mask := MxcsrMasked.of_saved va.kept.2.2.2.2.2.2.2 mx
  have lastFit : Fits (4*pos) 4 (4*(pos+1)) := ⟨by decide,by omega⟩
  by_cases one : remainder pos=1
  · rw [ite_eq_left one] at choose
    have aligned_ : aligned pos=pos := by unfold aligned remainder at *; omega
    obtain ⟨w,n,finish,aw,store⟩ := scalar lookup pa mask (by rw [dx,index,aligned_])
    exact ⟨w,n,(choose.trans finish).mono (by omega),liveTrans va aw,p.extendScores lastFit (KeptBytes.refl ..) store⟩
  have two : 2≤remainder pos := by omega
  rw [ite_eq_right one] at choose
  obtain ⟨b,k,divide,cnt',dx',ab,write⟩ := pair lookup pa mask (ax.trans start) cnt two
  have fit : Fits (4*aligned pos) 8 (4*(pos+1)) := ⟨by decide,by unfold aligned remainder at *; omega⟩
  have frame := p.extendScores fit (KeptBytes.refl ..) write
  by_cases even : remainder pos=2
  · rw [ite_eq_left even] at divide
    exact ⟨b,k,(choose.trans divide).mono (by omega),liveTrans va ab,frame⟩
  have limit : remainder pos<4 := Nat.mod_lt _ (by decide)
  have three : remainder pos=3 := by omega
  rw [ite_eq_right even] at divide
  obtain ⟨c,step,atLast,bc⟩ := advancePair lookup p.bound three (dx'.trans (dx.trans index)) (by rw [cnt',cnt,three])
  have vc := liveTrans (liveTrans va ab) bc
  have csp : word c 4 = word v 4 := congrArg (Value.get 64) vc.kept.2.1
  have pc : Input img.code π k (word c 4) buf pos := by rw [csp]; exact p.after frame
  obtain ⟨w,n,finish,cw,store⟩ := scalar lookup pc (MxcsrMasked.of_saved vc.kept.2.2.2.2.2.2.2 mx) atLast
  exact ⟨w,n,(((choose.trans divide).trans step).trans finish).mono (by omega),liveTrans vc cw,
    p.extendScores lastFit frame store⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Division
