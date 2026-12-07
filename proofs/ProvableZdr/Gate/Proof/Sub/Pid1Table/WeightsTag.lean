import ProvableZdr.Gate.Proof.Sub.Pid1Table.RequestKind
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsLoadOrigin
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude Census Census.Prov CallSetup
open Sub.Kept Sub.Pid1FdSources

/-- A PID-1 instruction in the actual history, with no successful descriptor close after it. -/
def CloseFreeOrigin (P : KernelState → Prop) (h : List Edge) : Prop :=
  ∃ pre e tail v i, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
    SourceFacts pre e.before ∧ e.decision = .run i ∧ Control.selected e.before ∧
    P e.before ∧ ∀ x ∈ tail, ∀ n, ¬ ClosedSlot n x

theorem CloseFreeOrigin.bind {P Q : KernelState → Prop} {h} (a : CloseFreeOrigin P h)
    (f : ∀ {pre t w}, Invariant installed pre t w → SourceFacts pre t → Control.selected t →
      P t → CloseFreeOrigin Q pre) : CloseFreeOrigin Q h := by
  obtain ⟨pre,e,tail,v,i,cut,inv,src,dec,on,p,quiet⟩ := a
  obtain ⟨g,y,rest,u,j,split,old,source,dy,sel,q,first⟩ := f inv src on p
  refine ⟨g,y,rest ++ e :: tail,u,j,by simp [cut,split],old,source,dy,sel,q,?_⟩
  intro x mem n
  rcases List.mem_append.mp mem with m | m
  · exact first x m n
  · rcases List.mem_cons.mp m with rfl | m
    · rintro ⟨c,seen,_⟩
      simp [Edge.call,dec] at seen
    · exact quiet x m n

theorem closeFree_of_row_suffix {R : Row} {h s w g e tail} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (cut : h = g ++ e :: tail)
    (stay : ∀ pre x post, tail = pre ++ x :: post → ∀ ctx, Here x.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ R.live ++ R.anchors, onSpan (g ++ e :: pre) ctx p)
    (apart : (R.live ++ R.anchors).all (fun p => !p.has 0x400232) = true) :
    ∀ x ∈ tail, ∀ n, ¬ ClosedSlot n x := by
  intro x mem n close
  obtain ⟨pre,post,split⟩ := List.append_of_mem mem
  have full : h = (g ++ e :: pre) ++ x :: post := by simp [cut,split]
  obtain ⟨_,ix⟩ := inv_at inv full
  obtain ⟨_,_,call,_,_,rip,_,_⟩ := close_site_of_event ix (src_at src full) close
  obtain ⟨p,pm,pos⟩ := stay pre x post split _ (here_pending call) (by rw [rip]; decide +kernel)
  have hp := has_of_on pos
  rw [rip] at hp
  have no := List.all_eq_true.mp apart _ pm
  change p.has 0x400232 = true at hp
  change !p.has 0x400232 = true at no
  simp [hp] at no

private def phaseIndex : Row where
  anchors := [Span.at 0x4011b4]
  live := [⟨0x4011b7,0x4011c0,[]⟩]
  regs := [.rax]

private def phaseTag : Row where
  anchors := [0x400d40,0x400db6,0x400e3e,0x400e97,0x400ec3,0x400fc6].map (Span.at · [])
  live := [⟨0x400d45,0x400d48,[]⟩,⟨0x400dbb,0x400dbe,[]⟩,⟨0x400e43,0x400e45,[]⟩,
    ⟨0x400e9a,0x400e9d,[]⟩,⟨0x400ec8,0x400eca,[]⟩,⟨0x400fcb,0x400fce,[]⟩,
    ⟨0x400014,0x400020,[]⟩,⟨0x4011a0,0x4011b4,[]⟩]
  regs := [.rdx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem phaseIndex_closed : phaseIndex.closed = true := by kept_closed phaseIndex

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem phaseTag_closed : phaseTag.closed = true := by kept_closed phaseTag

private theorem weights_index_tag {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4011c0) (idx : s.regValue .rax = 2) :
    CloseFreeOrigin (fun t => t.RIP = 0x4011b4 ∧ (t.regValue .rdx).setWidth 32 = 3) h := by
  have site : ∃ p ∈ phaseIndex.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4011b7,0x4011c0,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,regs,_,stay,_⟩ :=
    Row.holds_of_regs phaseIndex phaseIndex_closed (by simp [phaseIndex]) rfl (by simp [phaseIndex])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x4011b4 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have run := step_at inv cut
    rw [dec] at run
    have ax := (dispatcher_lea_effect prior.endpoint.refined.machine active ip run).2.1
    have endReg : s.regValue .rax = e.after.regValue .rax := regs .rax (by decide)
    rw [endReg,ax] at idx
    refine ⟨g,e,tail,v,i,cut,prior,src_at src cut,dec,active,⟨ip,?_⟩,
      closeFree_of_row_suffix inv src cut stay (by decide +kernel)⟩
    change (((e.before.regValue .rdx).setWidth 32 - 1).zeroExtend 64) = 2 at idx
    have narrowed := congrArg (BitVec.setWidth 32) idx
    have sub : (e.before.regValue .rdx).setWidth 32 - 1 = 2 := by simpa using narrowed
    rw [← BitVec.sub_add_cancel ((e.before.regValue .rdx).setWidth 32) 1,sub]
    rfl
  · cases bad

private theorem weights_phase_tag_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4011b4) (tag : (s.regValue .rdx).setWidth 32 = 3) :
    CloseFreeOrigin (fun t => t.RIP = 0x400db6) h := by
  have site : ∃ p ∈ phaseTag.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4011a0,0x4011b4,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,regs,_,stay,_⟩ :=
    Row.holds_of_regs phaseTag phaseTag_closed (by simp [phaseTag]) rfl (by simp [phaseTag])
      inv (parts_of_src src) (fun sp => parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp pm
    have ip : e.before.RIP = BitVec.ofNat 64 j := by
      have eq : e.before.RIP.toNat = j := Nat.le_antisymm hi lo
      rw [← eq]; simp
    have run := step_at inv cut
    rw [dec] at run
    have endReg : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
    rw [endReg] at tag
    refine ⟨g,e,tail,v,i,cut,prior,src_at src cut,dec,active,?_,
      closeFree_of_row_suffix inv src cut stay (by decide +kernel)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · have written : e.after.regValue .rdx = 1 := (F400980P1.row400d40.step prior.endpoint.refined.machine active ip run).1.writes
      rw [written] at tag; contradiction
    · exact ip
    · have written : e.after.regValue .rdx = 0x85 := (F400980P1.row400e3e.step prior.endpoint.refined.machine active ip run).1.writes
      rw [written] at tag; contradiction
    · have written : e.after.regValue .rdx = ((e.before.regValue .r12).setWidth 32).setWidth 64 :=
        (F400980P1.row400e97.step prior.endpoint.refined.machine active ip run).1.writes
      rw [written] at tag
      exact (request_kind_ne_three prior (src_at src cut) active ip (by simpa using tag)).elim
    · have written : e.after.regValue .rdx = 0x82 := (F400980P1.row400ec3.step prior.endpoint.refined.machine active ip run).1.writes
      rw [written] at tag; contradiction
    · have written : e.after.regValue .rdx = 4 := (F400980P2.row400fc6.step prior.endpoint.refined.machine active ip run).1.writes
      rw [written] at tag; contradiction
  · cases bad

/-- The tag producer for an actual WEIGHTS fd load is uniquely the immediate
three in the WEIGHTS caller. Neither the REQ/END tag nor any other caller can reach it. -/
theorem weights_caller_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4031cb) :
    CloseFreeOrigin (fun t => t.RIP = 0x400db6) h := by
  obtain ⟨g,e,tail,v,i,cut,prior,source,dec,active,ip,idx,_,quiet⟩ := weights_load_origin inv src on pc
  have start : CloseFreeOrigin (fun t => t.RIP = 0x4011c0 ∧ t.regValue .rax = 2) h :=
    ⟨g,e,tail,v,i,cut,prior,source,dec,active,⟨ip,idx⟩,quiet⟩
  exact (start.bind (fun iv sf sel hit => weights_index_tag iv sf sel hit.1 hit.2)).bind
    (fun iv sf sel hit => weights_phase_tag_origin iv sf sel hit.1 hit.2)

end ProvableZdr.Gate.Proof.Sub.Pid1Table
