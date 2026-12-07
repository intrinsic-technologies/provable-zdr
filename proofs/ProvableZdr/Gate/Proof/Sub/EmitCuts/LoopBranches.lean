import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryBranch
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census Kept

inductive ResultTest | firstSign | laterSign | errno | wake

namespace ResultTest
def testPc : ResultTest → Nat
  | .firstSign => 0x4008ce | .laterSign => 0x400905 | .errno => 0x40090a | .wake => 0x400920
def branchPc : ResultTest → Nat
  | .firstSign => 0x4008d1 | .laterSign => 0x400908 | .errno => 0x40090e | .wake => 0x400923
def cc : ResultTest → BitVec 4
  | .firstSign => 8 | .laterSign => 9 | .errno => 5 | .wake => 4
def disp : ResultTest → BitVec 8
  | .firstSign => 0x13 | .laterSign => 0xc9 | .errno => 0x15 | .wake => 0xdb
def take : ResultTest → BitVec 64 → Bool
  | .firstSign,r => r.msb | .laterSign,r => !r.msb | .errno,r => r != -2 | .wake,r => r == 0
def target : ResultTest → BitVec 64
  | .firstSign => 0x4008e6 | .laterSign => 0x4008d3 | .errno => 0x400925 | .wake => 0x400900
def fall : ResultTest → BitVec 64
  | .firstSign => 0x4008d3 | .laterSign => 0x40090a | .errno => 0x400910 | .wake => 0x400925

private theorem flags (k : ResultTest) : SlotLoops.OwnStep k.testPc (fun s u =>
    condHolds k.cc (StatusFlags.ofRFLAGS u.RFLAGS) = k.take (s.regValue .rax)) := by
  cases k with
  | firstSign =>
    apply SlotLoops.ownStep_of_row F4005f0.row4008ce rfl
    intro t u bits eff
    have sign : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (t.regValue .rax &&& t.regValue .rax).msb := eff.flags.2.2.2.2.1
    simp only [cc,take,condHolds_8,sign,BitVec.and_self]
  | laterSign =>
    apply SlotLoops.ownStep_of_row F4005f0.row400905 rfl
    intro t u bits eff
    have sign : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (t.regValue .rax &&& t.regValue .rax).msb := eff.flags.2.2.2.2.1
    simp only [cc,take,condHolds_9,sign,BitVec.and_self]
  | errno =>
    apply SlotLoops.ownStep_of_row F4005f0.row40090a rfl
    intro t u bits eff
    have zero : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (t.regValue .rax) ((0xfe : BitVec 8).signExtend 64)).ZF :=
      eff.flags.2.2.2.1
    rw [Receive.cmpSpec_zf] at zero
    simp only [cc,take,condHolds_5,zero]; rfl
  | wake =>
    apply SlotLoops.ownStep_of_row F4005f0.row400920 rfl
    intro t u bits eff
    have zero : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (t.regValue .rax &&& t.regValue .rax == 0) := eff.flags.2.2.2.1
    simp only [cc,take,condHolds_4,zero,BitVec.and_self]

/-- The branch uses the flags of the immediately preceding comparison, including
across intervening scheduler turns. Both instructions preserve the tested RAX. -/
theorem branch (k : ResultTest) {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP.toNat = k.branchPc)
    (step : Engine.step P s (.run i) = .next u es) : Control.selected u ∧ u.regValue .rax = s.regValue .rax ∧
    u.RIP = if k.take (s.regValue .rax) then k.target else k.fall := by
  have combined : SlotLoops.OwnStep k.testPc (fun _ y =>
      condHolds k.cc (StatusFlags.ofRFLAGS y.RFLAGS) = k.take (y.regValue .rax)) := by
    constructor
    intro g t v j y ev prior on ip st
    obtain ⟨on',fl⟩ := (flags k).step prior on ip st
    have kept := Pid1FdSources.reg_kept (pc := k.testPc) (reg := .rax) (by cases k <;> decide +kernel) prior on ip st
    exact ⟨on',kept ▸ fl⟩
  obtain ⟨_,_,_,_,_,_,_,_,fl,cap⟩ := SlotLoops.prev_step_src inv src active pc
    (by cases k <;> decide +kernel) combined
  rw [← SlotLoops.flags_of_cap cap,← SlotLoops.reg_of_cap cap .rax] at fl
  let form := JumpForm.jcc8 k.cc k.disp
  have ip : s.RIP = BitVec.ofNat 64 k.branchPc := BitVec.eq_of_toNat_eq (by rw [pc]; cases k <;> rfl)
  obtain ⟨_,ext,gpr,landed⟩ := Receive.jumpForm_step_exact form inv.endpoint.refined.machine active
    (by rw [pc]; cases k <;> decide) (by rw [pc]; cases k <;> decide)
    (by rw [ip]; cases k <;> decide +kernel) step
  refine ⟨by simpa only [Control.selected,ext] using active,congrArg (fun r => r[0]) gpr,?_⟩
  change u.RIP = if condHolds k.cc _ then form.target s.RIP else s.RIP.add 2 at landed
  rw [fl,ip] at landed
  cases k <;> exact landed

end ResultTest
end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
