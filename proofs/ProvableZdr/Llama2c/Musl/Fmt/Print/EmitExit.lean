import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitHead
import ProvableZdr.Llama2c.Musl.Fmt.Print.DryExit

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

/-- The seven words needed to return after writes to the output stream. -/
structure SavedFrame (c : Call) (B : BitVec 64) (m : KernelData) : Prop where
  region : Region m B 336
  sp : c.rsp = B+328#64
  ret : memLoad m (B+328#64) 64 = c.ret
  rbx : memLoad m (B+280#64) 64 = word c.args 3
  r12 : memLoad m (B+288#64) 64 = word c.args 12
  r13 : memLoad m (B+296#64) 64 = word c.args 13
  r14 : memLoad m (B+304#64) 64 = word c.args 14
  r15 : memLoad m (B+312#64) 64 = word c.args 15
  rbp : memLoad m (B+320#64) 64 = word c.args 5

theorem CoreFrame.savedFrame {c B m} (f : CoreFrame c B m) : SavedFrame c B m :=
  ⟨f.region.ofSpace f.kept.space,f.sp,f.ret,f.rbx,f.r12,f.r13,f.r14,f.r15,f.rbp⟩

/-- Blocks 554 and 567 return the accumulated count for a nonnull FILE.
The caller can have changed the stream, including its kernel output. -/
theorem emitReturn {c B v m n} (f : SavedFrame c B m) (ret : c.Returnable)
    (file : memLoad m (B+144#64) 64 ≠ 0#64) (fits : n ≤ intMax)
    (bp : v[5].get 64 = B+320#64) (cnt : v[8].get 64 = u64 n)
    (ctl : savedControls v = savedControls c.args) :
    Runs 28 (block 554 Fn.printf_core.b554 v m) (fun o =>
      c.Returns o ∧ o.store=m ∧ word o.values 0 = u64 n ∧ o.values[22]=v[22]) := by
  have fr := f.region
  have low := ret.2
  apply Scan.Runs.mono (B' := 16+12)
  core_step Fn.printf_core.b554_eval [bp,fr.rdL,file]
  apply Scan.Runs.doneK lookupCore 12
  · rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b567_eval]
    scan_simp [bp,fr.rdL,f.ret,low]
    rfl
  · refine ⟨⟨rfl,?_,?_⟩,rfl,?_,rfl⟩
    · change B+336#64 = c.rsp+8
      rw [f.sp]; bv_omega
    · exact ⟨f.rbx,f.rbp,f.r12,f.r13,f.r14,f.r15,ctl⟩
    · change ((v[8].get 64).setWidth 32).setWidth 64 = _
      rw [cnt,narrowCount,widenCount fits]
  all_goals decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
