import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanRowCore
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.Sub.Kept.PipeLoopAtSrc

/-! # Entry and close-return patterns for the three PID-1 descriptor scans -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The bound permits transport of all recorded bytes across idle steps. -/
def PatternAt (ctx : ThreadContext) (s : KernelState) : Prop :=
  ctx.RIP.toNat ∈ nodes → HasPattern (patterns ctx.RIP.toNat) ctx s

theorem small {n p} (inside : n ∈ nodes) (mem : p ∈ patterns n) : p.cleared ≤ 6 := by
  have cert : nodes.all (fun n => (patterns n).all (fun p => decide (p.cleared ≤ 6))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert n inside) p mem)

theorem returned (l : Loop) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = l.caller+5)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → At nodes PatternAt x.before) :
    HasPattern (patterns (l.caller+5)) (ThreadContext.capture s) s := by
  obtain ⟨pre,e,tail,cut,active,ip,regs,bytes⟩ := l.after_close bss inv src on pc
  have inside : l.caller ∈ nodes := by cases l <;> decide
  have atCaller : (ThreadContext.capture e.before).RIP.toNat ∈ nodes := ip ▸ inside
  have old := past cut _ (Control.activeContext active.1 active.2) atCaller atCaller
  change HasPattern (patterns e.before.RIP.toNat) _ _ at old
  rw [ip] at old
  have member : l.caller ∈ sources := by cases l <;> decide
  have edge : (l.caller+5,none) ∈ (action l.caller).edges := by cases l <;> decide
  have cert := List.all_eq_true.mp (List.all_eq_true.mp transfers _ member) _ edge
  have ret : returnNodes.contains (l.caller+5) = true := by cases l <;> decide
  simp only [ret,Bool.or_true,↓reduceIte] at cert
  apply advance cert (by trivial) (effect_preserves ?_ ?_) ?_ old
  · intro r off
    apply regs
    revert off
    cases l <;> cases r <;> decide
  · cases l <;> exact measured_nil _ _
  · intro p m held
    have zero : (action l.caller).store.isSome = false := by cases l <;> rfl
    simpa only [zero,Bool.toNat_false,Nat.add_zero] using held.1.keep (small inside m) bytes

def entries : List Nat := [0x40045f,0x400648,0x4039ce]

theorem initial {h s w a} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = a) (entry : a ∈ entries) :
    HasPattern (patterns a) (ThreadContext.capture s) s := by
  have zero : Cleared s 0 := fun _ no => (Nat.not_lt_zero _ no).elim
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at entry
  rcases entry with rfl | rfl | rfl
  · have rip : s.RIP = 0x40045f := BitVec.eq_of_toNat_eq pc
    have base := LibStores.rbp_body_src inv src on (by rw [rip]; decide) (by rw [rip]; decide)
    refine ⟨⟨0,[(.reg .rbp,0x451080)]⟩,by decide,zero,?_⟩
    intro b hit
    obtain rfl := List.mem_singleton.mp hit
    exact base
  · exact ⟨⟨0,[]⟩,by decide,zero,fun _ m => nomatch m⟩
  · have fact := PhaseLoops.Pipe.pipeInvS inv src _ (Control.activeContext on.1 on.2)
    change PhaseLoops.Clause _ _ s.RIP.toNat _ at fact
    rw [pc] at fact
    have regs : (s.regValue .r14).toNat = 0x451080 ∧ (s.regValue .rbx).toNat = 0x451088 := fact
    refine ⟨⟨0,[(.reg .r14,0x451080),(.reg .rbx,0x451088)]⟩,by decide,zero,?_⟩
    intro b hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact BitVec.eq_of_toNat_eq regs.1
    · obtain rfl := List.mem_singleton.mp tail
      exact BitVec.eq_of_toNat_eq regs.2

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
