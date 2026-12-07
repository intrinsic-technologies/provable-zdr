import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineSnapshot

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86.Helpers X86Proofs CryptoBridge
open CallSetup Census Census.Prov Sub.Kept Plain
set_option maxRecDepth 100000

def highProduct (due : BitVec 64) : BitVec 64 := (imulWideResult due (0x112e0be826d694b3 : BitVec 64)).2

/-- A register or an eight-byte memory word still represents this attempt's sampled reply time. -/
def Represents (f : BitVec 64 → BitVec 64) (h : List Edge) (v : BitVec 64) : Prop :=
  ∃ due, SampledReply h due ∧ due < 2^63 ∧ v = f (BitVec.ofNat 64 due)

theorem Represents.along {f pre h v} (val : Represents f pre v)
    (keep : ∀ due, SampledReply pre due → SampledReply h due) : Represents f h v := by
  obtain ⟨due,sampled,bound,rfl⟩ := val
  exact ⟨due,keep _ sampled,bound,rfl⟩

private theorem branch_kept {r : Row} (holds : KeptHolds r) (noReturns : r.returns = [])
    (anchor : r.anchors = [.at 0x40379f]) (allowed : SamplesKept r) (keep : regsOK r 0x40379f = true)
    {reg : X86.Syntax.Reg} (inRegs : reg ∈ r.regs) {f : BitVec 64 → BitVec 64}
    (seed : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40379f →
      Represents f h (s.regValue reg))
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : Represents f h (s.regValue reg) := by
  obtain ⟨_,e,_,_,_,_,ia,on,run,⟨p,mem,lo,hi,_⟩,eq,_,pres⟩ := sampleAtAnchor holds noReturns allowed inv sel live
  rw [anchor] at mem
  cases List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x40379f := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  rw [eq _ inRegs,own_regs keep ia on (congrArg BitVec.toNat ip) run _ inRegs]
  exact (seed ia on ip).along pres

theorem r12BeforePush (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ beforeR12Push.live, onSpan h (ThreadContext.capture s) p) : Represents id h (s.regValue .r12) := by
  apply branch_kept (r := beforeR12Push) (fun ia => Row.holds_regs_src _ beforeR12Push_closed
    (by simp [beforeR12Push]) rfl (by simp [beforeR12Push]) ia (source ia)) rfl rfl
    (by unfold SamplesKept; decide +kernel) (by decide +kernel) (by simp [beforeR12Push]) _ inv sel on
  intro pre t v ia active pc
  obtain ⟨due,ws,bound,r12,_⟩ := sampledReply_at_branch spill ia (source ia) active pc
  exact ⟨due,ws,bound,r12⟩

theorem highBeforeSave (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ beforeHighSave.live, onSpan h (ThreadContext.capture s) p) :
    Represents highProduct h (s.regValue .rbp) := by
  apply branch_kept (r := beforeHighSave) (fun ia => Row.holds_regs_src _ beforeHighSave_closed
    (by simp [beforeHighSave]) rfl (by simp [beforeHighSave]) ia (source ia)) rfl rfl
    (by unfold SamplesKept; decide +kernel) (by decide +kernel) (by simp [beforeHighSave]) _ inv sel on
  intro pre t v ia active pc
  obtain ⟨due,ws,bound,r12,high⟩ := sampledReply_at_branch spill ia (source ia) active pc
  exact ⟨due,ws,bound,by simpa only [highProduct,← r12] using high⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
