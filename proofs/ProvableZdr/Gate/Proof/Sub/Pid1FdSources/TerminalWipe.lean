import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.FdCalls
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Proof.Machine.PauseAbsorbed
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs

/-! # Executing the terminal wipe rules out later serving and cleanup calls -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Census

private def InWipe (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ctx.RIP = 0x4000a7

private theorem wipe_step {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP = 0x4000a7) (step : Engine.step P s (.run i) = .next u es) :
    InWipe u ∨ Absorbed u := by
  obtain ⟨row,_,_,_,_,back | next⟩ := SpecialRows.step4000a7 inv on pc step
  all_goals have active : Control.selected u := ⟨row.current.trans on.1,row.task ▸ on.2⟩
  · exact .inl fun ctx here => here_selected active here ▸ back.trans pc
  · exact .inr (Absorbed.of_atPause ⟨_,Control.activeContext active.1 active.2,
      by change u.RIP.toNat ∈ ReleasePC.pauseLoop; rw [next]; decide⟩)

private theorem wipe_idle {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : InWipe s) (step : Engine.step P s d = .next u es)
    (idle : ∀ i, d = .run i → ¬ Control.selected s) : InWipe u := by
  obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step idle
  have none {t entry} (was : s.external.task? pid1 = some t) (carried : Coverage.Carries t.phase entry) : False := by
    have ip := old _ (.inr ⟨t,entry,was,carried,rfl⟩)
    have row := (complete_row src.machine was carried 0).1
    rw [ip] at row
    exact (show ∀ r ∈ Coverage.syscallRows, r.1 ≠ (0x4000a7 : BitVec 64).toNat from by decide +kernel) _ row rfl
  rintro ctx (showing | ⟨t,entry,got,phase,rfl⟩)
  · rcases frame.visible ctx showing with shown | ⟨t,entry,v,was,carried,_⟩
    · exact old _ (.inl shown)
    · exact (none was carried).elim
  · obtain ⟨t,was,carried⟩ := frame.carries t entry got phase
    exact (none was carried).elim

/-- A selected source outside the terminal scrub and its pause loop has never
executed the scrub. This holds even if PID 1 was parked between iterations. -/
theorem before_wipe {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat ∉ 0x4000a7 :: ReleasePC.pauseLoop) : ¬ Sub.MTruncate.Wiped h := by
  have tracked := SourceFacts.carried (X := fun h s => Sub.MTruncate.Wiped h → InWipe s ∨ Absorbed s)
    (fun _ _ ⟨_,mem,_⟩ => nomatch mem)
    (fun {h s w d u es} prior old prev run wiped => by
      obtain ⟨e,mem,act⟩ := wiped
      rcases List.mem_append.mp mem with earlier | last
      · rcases prev ⟨e,earlier,act⟩ with atWipe | ended
        · by_cases own : ∃ i, d = .run i ∧ Control.selected s
          · obtain ⟨i,rfl,sel⟩ := own
            exact wipe_step prior sel (atWipe _ (here_capture sel)) run
          · exact .inl (wipe_idle prior old atWipe run (fun i eq sel => own ⟨i,eq,sel⟩))
        · exact .inr (ended.step prior old.machine run)
      · obtain rfl := List.mem_singleton.mp last
        obtain ⟨⟨i,eq⟩,sel,rip⟩ := act
        change d = .run i at eq
        exact wipe_step prior sel rip (eq ▸ run)) inv src
  intro wiped
  rcases tracked wiped with atWipe | ended
  · have rip : s.RIP = 0x4000a7 := atWipe _ (here_capture on)
    exact pc (by rw [rip]; exact List.mem_cons_self)
  · exact pc (List.mem_cons_of_mem _ (ended.live on))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
