import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsBase
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch

/-! # PID 1 takes the parent arm of the fork test -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census Sub.Kept

private def forkReturn : Row where
  anchors := [Span.at 0x400216 [0x4037a5]]
  live := [Span.at 0x4037aa]
  regs := [.rax]

set_option maxRecDepth 100000 in
private theorem closed : forkReturn.closed = true := by kept_closed forkReturn

private theorem nonzero_at_ret {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400216) : s.regValue .rax ≠ 0 := by
  obtain ⟨g,e,tail,t,en,v,cut,_,found,carries,ctx,vis,_⟩ := setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  obtain ⟨row,dest⟩ := complete_row old.machine found carries v
  rw [← ctx] at dest
  change s.RIP.toNat = _ at dest
  rw [pc] at dest
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x400214 := by
    change 0x400216 = _ + 2 at dest
    omega
  rw [issue] at row
  have nr := row_number row (m := 57) (by decide +kernel)
  exact Sub.MTruncate.fork_complete_rax prior (fun x member => by
    obtain ⟨pre,post,sp⟩ := List.append_of_mem member
    exact (src_at old sp).machine) old.machine (step_at inv cut) found carries nr vis

private theorem nonzero_at_test {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4037aa) : s.regValue .rax ≠ 0 := by
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,active,anchor,regs,_⟩ :=
    Row.holds_of_regs forkReturn closed (by simp [forkReturn]) rfl (by simp [forkReturn])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on)
      ⟨Span.at 0x4037aa,List.mem_cons_self,by change 0x4037aa ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ 0x4037aa; rw [pc]; decide,List.nil_prefix⟩
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,no,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x400216 := Nat.le_antisymm hi lo
    have keep := reg_kept (pc := 0x400216) (reg := .rax) (by decide +kernel) prior active ip (dec ▸ step_at inv cut)
    have same : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    rw [same,keep]
    exact nonzero_at_ret prior (src_at src cut) active (BitVec.eq_of_toNat_eq ip)
  · cases no

/-- The forked child can receive zero, while PID 1's result makes the JE fall through. -/
theorem fork_je_parent {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4037b3) (run : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x4037b9 := by
  obtain ⟨_,a,_,_,_,_,ia,sa,_,oa,ma,ra,va,_⟩ := own_back (Q := [0x4037ad]) inv src on
    (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
  have pa : a.before.RIP = 0x4037ad := BitVec.eq_of_toNat_eq (List.mem_singleton.mp ma)
  obtain ⟨ext,flags⟩ := Cleanup.fork_sign_preserves ia oa pa ra
  have oa' := Receive.selected_of_tables oa (by unfold CryptoBridge.KernelTables; rw [ext])
  have capA := Option.some.inj ((Control.activeContext oa'.1 oa'.2).symm.trans va)
  obtain ⟨_,b,_,j,_,_,ib,sb,_,ob,mb,rb,vb,_⟩ := own_back (Q := [0x4037aa]) ia sa oa
    (by rw [pa]; decide +kernel) (by rw [pa]; decide +kernel)
  have pb : b.before.RIP = 0x4037aa := BitVec.eq_of_toNat_eq (List.mem_singleton.mp mb)
  have nz := nonzero_at_test ib sb ob pb
  obtain ⟨t,st,_,extB,_,_,zf⟩ := Cleanup.fork_test_step ib ob pb j
  obtain rfl := (Step.Result.next.inj (st.symm.trans rb)).1
  have ob' := Receive.selected_of_tables ob (by unfold CryptoBridge.KernelTables; rw [extB])
  have capB := Option.some.inj ((Control.activeContext ob'.1 ob'.2).symm.trans vb)
  have regA : a.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS capA
  have regB : b.after.RFLAGS = a.before.RFLAGS := congrArg ThreadContext.RFLAGS capB
  have clear : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
    rw [← regA,flags,← regB,zf]
    exact beq_eq_false_iff_ne.mpr nz
  simpa only [clear,Bool.false_eq_true,↓reduceIte] using (Cleanup.fork_zero_run inv on pc run).2

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
