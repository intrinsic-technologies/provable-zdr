import ProvableZdr.Gate.Proof.Sub.EmitCuts.OpenPipes
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F400330

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Kept

private def regRow (pc : Nat) (chain : List Nat) (live : List Span) (r : X86.Syntax.Reg) : Row where
  anchors := [Span.at pc chain]
  live := live
  regs := [r]

/-- The register at a saved or running position was assigned at the anchor.
The CALL chain at the assignment distinguishes the shared sleep wrapper's callers. -/
private theorem assigned {h s w ctx pc chain live r value}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (inside : ∃ p ∈ live, onSpan h ctx p)
    (closed : (regRow pc chain live r).closed = true)
    (write : ∀ {g t v i u es}, Invariant installed g t v → SourceFacts g t →
      Control.selected t → t.RIP.toNat = pc → chain <+: callSites g →
      Engine.step P t (.run i) = .next u es → u.regValue r = value) :
    ctx.get r = value := by
  obtain ⟨g,e,_,rest,i,cut,prior,dec,sel,anchor,kept,_⟩ :=
    Row.holds_regs_src _ closed (by simp [regRow]) rfl (by simp [regRow]) inv src _ here inside
  rcases anchor with ⟨_,p,mem,lo,hi,stack⟩ | ⟨p,mem,_⟩
  · obtain rfl : p = Span.at pc chain := List.mem_singleton.mp mem
    exact (kept _ List.mem_cons_self).trans (write prior (src_prefix src cut) sel (Nat.le_antisymm hi lo) stack
      (dec ▸ (PhaseSrc.reached_link inv.reached cut).2.2))
  · simp [regRow] at mem

private theorem spanAt {h ctx pc lo hi chain}
    (atPc : ctx.RIP.toNat = pc) (bounds : lo ≤ pc ∧ pc ≤ hi) (stack : chain <+: callSites h) :
    onSpan h ctx ⟨lo,hi,chain⟩ := ⟨atPc ▸ bounds.1, atPc ▸ bounds.2, stack⟩

private abbrev inRetry : List Nat := [0x400951]
private abbrev baseSpans : List Span :=
  [⟨0x4008eb,0x40090e,[]⟩,⟨0x400920,0x400970,[]⟩,
   ⟨0x4003d0,0x4003e8,[0x400900]⟩,⟨0x400330,0x40034b,inRetry⟩]

private def requestBase := regRow 0x4008e6 [] baseSpans .rbx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem base_closed : requestBase.closed = true := by
  refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
  change baseSpans.all (liveOK requestBase) = true
  kept_spans

private theorem savedBase {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40094b) : s.regValue .rbx = 0x44dfb8 := by
  apply assigned inv src (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x400920,0x400970,[]⟩,by decide,spanAt pc (by decide) List.nil_prefix⟩ base_closed
  intro g t v i u es prior facts selected atPc _ step
  have written := (F4005f0.row4008e6.step prior.endpoint.refined.machine selected (BitVec.toNat_inj.mp atPc) step).1.writes
  change u.regValue .rbx = t.regValue .rsp + 8 at written
  have bounds := PhaseSrc.rsp_in (parts_of_src facts).frames.2.1 selected
  have fixed : Pid1Stack.rspIn 0x4008e6 = (0x44dfb0,0x44dfb0) := by decide +kernel
  rw [atPc,fixed] at bounds
  have sp : t.regValue .rsp = 0x44dfb0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm bounds.2 bounds.1)
  rw [written,sp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem beforeMode {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400336) (stack : inRetry <+: callSites h) :
    s.regValue .rdi = 0 := by
  let live : List Span := [⟨0x40094b,0x400951,[]⟩,⟨0x400330,0x400336,inRetry⟩]
  apply assigned (pc := 0x400949) (chain := []) (live := live) inv src (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x400330,0x400336,inRetry⟩,by decide,spanAt pc (by decide) stack⟩ (by decide +kernel)
  intro g t v i u es prior _ active atPc _ step
  have eq := (F4005f0.row400949.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPc) step).1.writes
  change u.regValue .rdi = (((t.regValue .rdi).setWidth 32 ^^^ (t.regValue .rdi).setWidth 32).setWidth 64) at eq
  rw [BitVec.xor_self] at eq
  exact eq.trans (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem beforeRequest {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400333) (stack : inRetry <+: callSites h) :
    s.regValue .rsi = 0x44dfb8 := by
  let live : List Span := [⟨0x40094e,0x400951,[]⟩,⟨0x400330,0x400333,inRetry⟩]
  apply assigned (pc := 0x40094b) (chain := []) (live := live) inv src (.inl (Control.activeContext sel.1 sel.2))
    ⟨⟨0x400330,0x400333,inRetry⟩,by decide,spanAt pc (by decide) stack⟩ (by decide +kernel)
  intro g t v i u es prior facts active atPc _ step
  have eq := (F4005f0.row40094b.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPc) step).1.writes
  change u.regValue .rsi = t.regValue .rbx at eq
  exact eq.trans (savedBase prior facts active atPc)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The measured clock, flags and request pointer at the saved cleanup sleep.
These facts hold both while the entry is pending and while its timer is blocked. -/
theorem sleep_args_at {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (found : s.external.task? pid1 = some task)
    (saved : Coverage.Carries task.phase entry) (pc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349)
    (stack : [0x400951] <+: callSites h) :
    (Engine.syscallArguments entry.context).arg1 = 1 ∧ (Engine.syscallArguments entry.context).arg2 = 0 ∧
      (Engine.syscallArguments entry.context).arg3 = 0x44dfb8 := by
  let ctx := Pid1Prov.savedIssueContext entry
  have here : Here s ctx := .inr ⟨_,_,found,saved,rfl⟩
  change ctx.get .rdi = 1 ∧ ctx.get .rsi = 0 ∧ ctx.get .rdx = 0x44dfb8
  refine ⟨?_,?_,?_⟩
  · apply assigned (pc := 0x400339) (chain := []) (live := [⟨0x40033e,0x400349,[]⟩]) inv src here
      ⟨_,List.mem_cons_self,spanAt pc (by decide) List.nil_prefix⟩ (by decide +kernel)
    intro g t v i u es prior _ active atPc _ step
    exact (F400330.row400339.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPc) step).1.writes
  · apply assigned (pc := 0x400336) (chain := inRetry) (live := [⟨0x400339,0x400349,inRetry⟩]) inv src here
      ⟨_,List.mem_cons_self,spanAt pc (by decide) stack⟩ (by decide +kernel)
    intro g t v i u es prior facts active atPc chain step
    have moved : u.regValue .rsi = t.regValue .rdi :=
      (F400330.row400336.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPc) step).1.writes
    exact moved.trans (beforeMode prior facts active atPc chain)
  · apply assigned (pc := 0x400333) (chain := inRetry) (live := [⟨0x400336,0x400349,inRetry⟩]) inv src here
      ⟨_,List.mem_cons_self,spanAt pc (by decide) stack⟩ (by decide +kernel)
    intro g t v i u es prior facts active atPc chain step
    have moved : u.regValue .rdx = t.regValue .rsi :=
      (F400330.row400333.step prior.endpoint.refined.machine active (BitVec.toNat_inj.mp atPc) step).1.writes
    exact moved.trans (beforeRequest prior facts active atPc chain)

theorem cleanup_sleep_args {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (site : siteAt h s = .cleanup) (found : s.external.task? pid1 = some task)
    (saved : Coverage.Carries task.phase entry) (nr : (Engine.syscallNumber entry.context).toNat = 230) :
    (Engine.syscallArguments entry.context).arg1 = 1 ∧ (Engine.syscallArguments entry.context).arg2 = 0 ∧
      (Engine.syscallArguments entry.context).arg3 = 0x44dfb8 := by
  obtain ⟨pc,stack⟩ := cleanup_sleep_position inv src site found saved nr
  exact sleep_args_at inv src found saved pc stack

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
