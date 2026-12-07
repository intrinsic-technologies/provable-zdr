import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineRegisterOrigin
import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineWordCalls

namespace ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86Proofs
open CallSetup Census Census.Prov WriteCensus Sub.Kept Plain
set_option maxRecDepth 100000

theorem atPc {h ctx p pc} (eq : p.lo = pc ∧ p.hi = pc) (on : onSpan h ctx p) : ctx.RIP.toNat = pc := by
  obtain ⟨lo,hi,_⟩ := on
  omega

def Includes (ps qs : List Span) : Prop := ∀ p ∈ ps, ∃ q ∈ qs,
  q.lo ≤ p.lo ∧ p.hi ≤ q.hi ∧ q.chain <+: p.chain

theorem on_included {ps qs p h ctx} (sub : Includes ps qs) (mem : p ∈ ps) (on : onSpan h ctx p) :
    ∃ q ∈ qs, onSpan h ctx q := by
  obtain ⟨q,member,lo,hi,chain⟩ := sub p mem
  exact ⟨q,member,Nat.le_trans lo on.1,Nat.le_trans on.2.1 hi,chain.trans on.2.2⟩

theorem stackAt {h s w pc value} (inv : Invariant installed h s w) (sel : Control.selected s)
    (ip : s.RIP.toNat = pc) (single : Sub.Pid1Stack.rspIn pc = (value,value)) :
    (s.regValue .rsp).toNat = value := by
  have b := KfSigkill.SessionRbxParts.rsp_in (parts_of_inv inv).frames.2.1 sel
  rw [ip,single] at b
  exact Nat.le_antisymm b.2 b.1

abbrev Saved (f : BitVec 64 → BitVec 64) (h : List Edge) (s : KernelState) (addr : Nat) :=
  ∃ v : BitVec 64, Represents f h v ∧ WordAt s addr v.toNat

private theorem saved_since {r : Row} (hold : KeptHolds r) (noReturns : r.returns = [])
    (allowed : SamplesKept r) {addr : Nat} (slot : (addr,addr+8) ∈ r.bytes)
    {f : BitVec 64 → BitVec 64}
    (store : ∀ {h s w i u es p}, Invariant installed h s w → Control.selected s →
      p ∈ r.anchors → onSpan h (ThreadContext.capture s) p →
      Engine.step P s (.run i) = .next u es → Saved f h u addr)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) : Saved f h s addr := by
  obtain ⟨_,e,_,_,_,_,ia,on,step,⟨p,mem,pos⟩,_,bytes,pres⟩ := sampleAtAnchor hold noReturns allowed inv sel live
  obtain ⟨val,rep,word⟩ := store ia on mem pos step
  refine ⟨val,rep.along pres,word.1,word.2.1,fun k hk => ?_⟩
  exact (bytes _ ⟨_,slot,by dsimp; omega⟩).trans (word.2.2 k hk)

theorem r12Saved (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ stackedR12.live, onSpan h (ThreadContext.capture s) p) : Saved id h s 0x4479a0 := by
  apply saved_since (stackedR12_holds source spill) rfl (by unfold SamplesKept; decide +kernel)
    (by decide) _ inv sel on
  intro pre t v i u es p ia active mem pos step
  have eq : ∀ p ∈ stackedR12.anchors, p.lo = 0x400407 ∧ p.hi = 0x400407 := by decide
  have pc := atPc (eq _ mem) pos
  have ip : t.RIP = 0x400407 := BitVec.toNat_inj.mp pc
  have sp : t.regValue .rsp = 0x4479a8 := BitVec.toNat_inj.mp (stackAt ia active pc (by decide +kernel))
  have val := r12BeforePush source spill ia active (on_included (ps := stackedR12.anchors)
    (by unfold Includes; decide +kernel) mem pos)
  have eff := gateStepExactBacking F400400.row400407 ia.endpoint.refined.machine active ip step
  have store : memLoad u.external (t.regValue .rsp - 8) 64 = t.regValue .r12 := eff.1.writes.2
  rw [sp] at store
  exact ⟨_,val,WordAt.of_bss_load (addr := 0x4479a0) ia.endpoint.refined.machine active (by rw [eff.2])
    (by decide) (by decide) store⟩

theorem highSaved (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ stackedHigh.live, onSpan h (ThreadContext.capture s) p) : Saved highProduct h s 0x4479c0 := by
  apply saved_since (stackedHigh_holds source spill) rfl (by unfold SamplesKept; decide +kernel)
    (by decide) _ inv sel on
  intro pre t v i u es p ia active mem pos step
  cases List.mem_singleton.mp mem
  have pc : t.RIP.toNat = 0x400400 := atPc ⟨rfl,rfl⟩ pos
  have ip : t.RIP = 0x400400 := BitVec.toNat_inj.mp pc
  have sp : t.regValue .rsp = 0x4479c8 := BitVec.toNat_inj.mp (stackAt ia active pc (by decide +kernel))
  have val := highBeforeSave source spill ia active (on_included (ps := stackedHigh.anchors)
    (by unfold Includes; decide +kernel) List.mem_cons_self pos)
  have eff := gateStepExactBacking F400400.row400400 ia.endpoint.refined.machine active ip step
  have store : memLoad u.external (t.regValue .rsp - 8) 64 = t.regValue .rbp := eff.1.writes.2
  rw [sp] at store
  exact ⟨_,val,WordAt.of_bss_load (addr := 0x4479c0) ia.endpoint.refined.machine active (by rw [eff.2])
    (by decide) (by decide) store⟩

theorem highSpilled (source : ReachedSource) (spill : SlotCalls.OutputSpill)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ spilledHigh.live, onSpan h (ThreadContext.capture s) p) : Saved highProduct h s 0x447ba0 := by
  apply saved_since (spilledHigh_holds source spill) rfl (by unfold SamplesKept; decide +kernel)
    (by decide) _ inv sel on
  intro pre t v i u es p ia active mem pos step
  cases List.mem_singleton.mp mem
  have pc : t.RIP = 0x40382f := BitVec.toNat_inj.mp (atPc ⟨rfl,rfl⟩ pos)
  have sp := phaseRsp_eq ia.endpoint.refined.machine active pc (.inl (by decide))
  have val := highBeforeSave source spill ia active (on_included (ps := spilledHigh.anchors)
    (by unfold Includes; decide +kernel) List.mem_cons_self pos)
  have eff := fastStepExactBacking F4011a0P09.row40382f ia.endpoint.refined.machine active pc step
  have store : memLoad u.external (t.regValue .rsp + 0x1d0) 64 = t.regValue .rbp := eff.1.writes
  rw [sp] at store
  exact ⟨_,val,WordAt.of_bss_load (addr := 0x447ba0) ia.endpoint.refined.machine active (by rw [eff.2])
    (by decide) (by decide) store⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineProof
