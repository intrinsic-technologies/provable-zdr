import ProvableZdr.Gate.Contracts.CallSetup.FallthroughHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

private def visibleAt (p : InstructionPath) (ii : Nat) (h : List Edge) :=
  ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range ii).map p.pc ∧
    ∀ e ∈ suffix, ∃ pc, parentAt e.before pc

private theorem visible_reached (p : InstructionPath) {h s} (reach : Reached installed h s)
    (good : ∀ e ∈ h, ∀ j : Fin p.steps, parentAt e.after (p.pc (j.val+1)) → p.arrival e j.val)
    (away : ∀ j < p.steps, p.pc (j+1) ≠ 0x400000) {k} (bound : k ≤ p.steps)
    (atTarget : parentAt s (p.pc k)) : visibleAt p k h := by
  induction reach generalizing k with
  | boot ok loaded =>
    cases k with
    | zero => exact ⟨[],[],rfl,rfl,by simp⟩
    | succ j =>
      obtain ⟨ctx,found,ip⟩ := atTarget
      have start := (boot_machine (img := Img.image) rfl loaded).entry
      exact (away j (by omega) (ip.symm.trans (Control.bootContext start (boot_pid1_process loaded).2 _ found))).elim
  | @snoc h s d t es old step ih =>
    let e : Edge := ⟨s,d,t,es⟩
    have earlier : ∀ a ∈ h, ∀ j : Fin p.steps, parentAt a.after (p.pc (j.val+1)) → p.arrival a j.val :=
      fun a mem => good a (List.mem_append_left _ mem)
    cases k with
    | zero => exact ⟨_,[],(List.append_nil _).symm,rfl,by simp⟩
    | succ j =>
      have now := good e (by simp [e]) ⟨j,by omega⟩ atTarget
      have attach {a b : List Edge} {pc} (prior : h = a ++ b) (before : parentAt s pc)
          (all : ∀ x ∈ b, ∃ y, parentAt x.before y) :
          h ++ [e] = a ++ (b ++ [e]) ∧ ∀ x ∈ b ++ [e], ∃ y, parentAt x.before y := by
        refine ⟨by rw [prior,List.append_assoc],?_⟩
        intro x mem
        rcases List.mem_append.mp mem with inB | last
        · exact all x inB
        · cases List.mem_singleton.mp last
          exact ⟨pc,before⟩
      rcases now with ⟨quiet,before⟩ | ⟨ran,before⟩
      · obtain ⟨a,b,prior,pcs,vis⟩ := ih earlier bound before
        obtain ⟨eq,seen⟩ := attach prior before vis
        exact ⟨a,b ++ [e],eq,by simp [List.filterMap_append,quiet,pcs],seen⟩
      · obtain ⟨a,b,prior,pcs,vis⟩ := ih earlier (by omega : j ≤ p.steps) before
        obtain ⟨eq,seen⟩ := attach prior before vis
        exact ⟨a,b ++ [e],eq,by simp [List.filterMap_append,ran,pcs,List.range_succ],seen⟩

/-- The actual suffix of a protected path includes a visible parent context
before every edge, including all idle decisions between instructions. -/
theorem noExceptional_visible_history {p : InstructionPath} {h s w} (safe : ¬ ExceptionalIncoming h p)
    (inv : Invariant installed h s w) (away : ∀ j < p.steps, p.pc (j+1) ≠ 0x400000)
    {k} (bound : k ≤ p.steps) (atTarget : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  apply visible_reached p inv.reached _ away bound atTarget
  intro e mem j target
  apply Classical.byContradiction
  intro bad
  obtain ⟨pre,tail,rfl,_⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨cursor,src⟩ := inv.prefix pre.length e (by simp)
  exact safe ⟨pre,e,tail,cursor,rfl,by simpa using src,j,target,bad⟩

theorem NoExceptionalIncoming.visible_history {p : InstructionPath} (safe : NoExceptionalIncoming p)
    {h s w} (inv : Invariant installed h s w) (away : ∀ j < p.steps, p.pc (j+1) ≠ 0x400000)
    {k} (bound : k ≤ p.steps) (atTarget : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc :=
  noExceptional_visible_history (safe inv) inv away bound atTarget

end ProvableZdr.Gate.Proof.CallSetup
