import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteCopy

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

def snAdvance (which : SnSpan) (m : KernelData) (cookie next left : BitVec 64) :=
  match which with
  | .pending => memStore (memStore m cookie next) (cookie+8#64) left
  | .fresh => memStore (memStore m (cookie+8#64) left) cookie next

theorem snAdvanceFields (which : SnSpan) {m cookie} (area : Region m cookie 16) (next left : BitVec 64) :
    let k := snAdvance which m cookie next left
    KeptBytes m k [(cookie,16)] ∧ memLoad k cookie 64=next ∧ memLoad k (cookie+8#64) 64=left := by
  cases which <;> dsimp only [snAdvance]
  all_goals
    refine ⟨?frame,?ptr,?room⟩
    case frame => kept_chain area
    case ptr => scan_simp [area.hit0L,area.skipA0L]
    case room => scan_simp [area.hitL,area.skipB0L]

/-- After the pending copy, update both cookie fields and test the fresh
length. After the fresh copy, update the fields in the instruction order
of the other site and continue to the terminating NUL. -/
theorem snWriteAdvance (which : SnSpan) {c S cookie m v dst room n}
    (r : SnRegisters c S cookie v) (area : Region m cookie 16)
    (cursor : memLoad m cookie 64=dst) (left : memLoad m (cookie+8#64) 64=room) (size : word v 3=n)
    (s : List (Frame KernelData)) :
    ∃ w, (snAt (which.label+1) which.next v m s).blockStep image=.next
        (match which with
         | .pending => snAt 2 Fn.sn_write.b2 w (snAdvance which m cookie (dst+n) (room-n)) s
         | .fresh => snAt 3 Fn.sn_write.b3 w (snAdvance which m cookie (dst+n) (room-n)) s) ∧
      SnRegisters c S cookie w ∧ word w 7=dst+n ∧ (which=.pending → word w 0=room-n) := by
  have ptr := r.cookie
  unfold word at ptr size
  cases which
  all_goals
    refine ⟨?_,?step,?fields⟩
    case step =>
      rw [Thread.blockStep_enter lookupSnWrite]
      simp only [SnSpan.next,SnSpan.label]
      first | rw [Fn.sn_write.b5_eval] | rw [Fn.sn_write.b7_eval]
      scan_simp [ptr,size,cursor,left,area.rd0L,area.rdL,area.wr0L,area.wrL,snAdvance,
        Thread.enter_of_func lookupSnWrite,Fn.sn_write.ir]; rfl
    case fields =>
      refine ⟨⟨r.sp,r.file,r.cookie,r.fresh,r.count,r.high,r.ctrl,r.df⟩,rfl,?_⟩
      intro e; first | rfl | contradiction

end ProvableZdr.Llama2c.Musl.Fmt.Print
