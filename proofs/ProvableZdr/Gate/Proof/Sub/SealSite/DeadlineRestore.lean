import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineSavedWords

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov WriteCensus Sub.Kept Plain
set_option maxRecDepth 100000

private theorem register_since {r : Row} (hold : KeptHolds r) (noReturns : r.returns = [])
    (allowed : SamplesKept r) {reg : X86.Syntax.Reg} (inRegs : reg ∈ r.regs)
    {f : BitVec 64 → BitVec 64}
    (after : ∀ {h s w i u es p}, Invariant installed h s w → Control.selected s →
      p ∈ r.anchors → onSpan h (ThreadContext.capture s) p →
      Engine.step P s (.run i) = .next u es → Represents f h (u.regValue reg))
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : Represents f h (s.regValue reg) := by
  obtain ⟨_,e,_,_,_,_,ia,on,step,⟨p,mem,pos⟩,regs,_,pres⟩ := sampleAtAnchor hold noReturns allowed inv sel live
  rw [regs _ inRegs]
  exact (after ia on mem pos step).along pres

private theorem r12AtJoin (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x403a69) :
    Represents id h (s.regValue .r12) := by
  have live : onSpan h (ThreadContext.capture s) (.at 0x403a69) :=
    ⟨Nat.le_of_eq (congrArg BitVec.toNat pc).symm,Nat.le_of_eq (congrArg BitVec.toNat pc),List.nil_prefix⟩
  apply register_since (r := afterR12Pop) (fun ia => Row.holds_regs_src _ afterR12Pop_closed
    (by simp [afterR12Pop]) rfl (by simp [afterR12Pop]) ia (source ia)) rfl
    (by unfold SamplesKept; decide +kernel) (by simp [afterR12Pop]) _ inv sel ⟨_,by decide,live⟩
  intro pre t v i u es p ia active mem pos step
  have eq : ∀ p ∈ afterR12Pop.anchors, p.lo = 0x400500 ∧ p.hi = 0x400500 := by decide
  have ip := atPc (eq _ mem) pos
  have sp : t.regValue .rsp = 0x4479a0 := BitVec.toNat_inj.mp (stackAt ia active ip (by decide +kernel))
  obtain ⟨val,rep,word⟩ := r12Saved source spill ia active (on_included (ps := afterR12Pop.anchors)
    (by unfold Includes; decide +kernel) mem pos)
  have load : u.regValue .r12 = memLoad t.external (t.regValue .rsp) 64 :=
    (KfSigkill.SessionRbxParts.effectAt F400400.row400500 ia active step (BitVec.toNat_inj.mp ip)).writes.1
  rwa [load,sp,WordAt.memLoad_eq (addr := 0x4479a0) (val := val) active word]

private theorem highAtJoin (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x403a69) :
    Represents highProduct h (s.regValue .rbp) := by
  have live : onSpan h (ThreadContext.capture s) (.at 0x403a69) :=
    ⟨Nat.le_of_eq (congrArg BitVec.toNat pc).symm,Nat.le_of_eq (congrArg BitVec.toNat pc),List.nil_prefix⟩
  apply register_since (r := afterHighReload) (fun ia => Row.holds_regs_src _ afterHighReload_closed
    (by simp [afterHighReload]) rfl (by simp [afterHighReload]) ia (source ia)) rfl
    (by unfold SamplesKept; decide +kernel) (by simp [afterHighReload]) _ inv sel ⟨_,by decide,live⟩
  intro pre t v i u es p ia active mem pos step
  simp only [afterHighReload,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · have ip : t.RIP.toNat = 0x400508 := atPc ⟨rfl,rfl⟩ pos
    have sp : t.regValue .rsp = 0x4479c0 := BitVec.toNat_inj.mp (stackAt ia active ip (by decide +kernel))
    obtain ⟨val,rep,word⟩ := highSaved source spill ia active
      (on_included (ps := [.at 0x400508 [0x403a64]]) (by unfold Includes; decide +kernel) List.mem_cons_self pos)
    have load : u.regValue .rbp = memLoad t.external (t.regValue .rsp) 64 :=
      (KfSigkill.SessionRbxParts.effectAt F400400.row400508 ia active step (BitVec.toNat_inj.mp ip)).writes.1
    rwa [load,sp,WordAt.memLoad_eq (addr := 0x4479c0) (val := val) active word]
  · have ip : t.RIP = 0x405d78 := BitVec.toNat_inj.mp (atPc ⟨rfl,rfl⟩ pos)
    have sp := phaseRsp_eq ia.endpoint.refined.machine active ip (.inr (by decide))
    obtain ⟨val,rep,word⟩ := highSpilled source spill ia active
      (on_included (ps := [.at 0x405d78]) (by unfold Includes; decide +kernel) List.mem_cons_self pos)
    have load : u.regValue .rbp = memLoad t.external (t.regValue .rsp + 0x1d0) 64 :=
      (F4011a0P19.row405d78.step ia.endpoint.refined.machine active ip step).1.writes
    rw [load,sp]
    exact (WordAt.memLoad_eq (addr := 0x447ba0) (val := val) active word).symm ▸ rep

/-- On both forks the first arithmetic instruction receives the deadline and the high word of the
product computed from the very same sample. -/
theorem deadlineRegisters_at_join (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x403a69) :
    ∃ due, SampledReply h due ∧ due < 2^63 ∧ s.regValue .r12 = BitVec.ofNat 64 due ∧
      s.regValue .rbp = highProduct (BitVec.ofNat 64 due) := by
  obtain ⟨due,sample,bound,word⟩ := r12AtJoin source spill inv sel pc
  obtain ⟨high,other,_,prod⟩ := highAtJoin source spill inv sel pc
  cases sameSample sample other
  exact ⟨due,sample,bound,word,prod⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
