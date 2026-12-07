import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Census.Rows.F400083

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Pid1OpenSites.Launch

/-- Once the last wipe reaches the pause loop, every visible or saved parent
continuation remains in the three-instruction loop. -/
private structure PauseOnly (s : KernelState) : Prop where
  visible : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ ReleasePC.pauseLoop
  saved : ∀ t en, s.external.task? pid1 = some t → Coverage.Carries t.phase en →
    en.returnPoint.rip.toNat ∈ ReleasePC.pauseLoop

private theorem hidden_of_carries {s : KernelState} {t en} (row : s.external.task? pid1 = some t)
    (carried : Coverage.Carries t.phase en) : Control.scrubContext s = none := by
  rcases carried with ph | ⟨_,ph⟩ | ⟨_,ph⟩ <;> simp [Control.scrubContext,row,ph,bind,Option.bind]

private theorem PauseOnly.atPause {s} (pause : Control.AtPause s) : PauseOnly s := by
  obtain ⟨ctx,visible,pc⟩ := pause
  refine ⟨fun c h => Option.some.inj (visible.symm.trans h) ▸ pc, ?_⟩
  intro t en row ph
  rw [hidden_of_carries row ph] at visible
  contradiction

private theorem PauseOnly.peer {s u} (p : PauseOnly s) (frame : Census.NonPid1Frame s u) : PauseOnly u := by
  constructor
  · intro ctx vis
    rcases frame.visible ctx vis with prev | ⟨t,en,_,row,ph,rfl⟩
    · exact p.visible _ prev
    · exact p.saved _ _ row ph
  · intro t en row ph
    obtain ⟨old,found,kept⟩ := frame.carries _ _ row ph
    exact p.saved _ _ found kept

private theorem PauseOnly.step {h s w d u es} (p : PauseOnly s) (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s d = .next u es) : PauseOnly u := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,on⟩ := own
    have pcs : s.RIP.toNat ∈ ReleasePC.pauseLoop := p.visible _ (Control.activeContext on.1 on.2)
    have ordinary (row : Pid1Phase.RunRow s u) (next : u.RIP.toNat ∈ ReleasePC.pauseLoop) : PauseOnly u := by
      have on' : Control.selected u := ⟨row.current.trans on.1,by rw [row.task]; exact on.2⟩
      exact .atPause ⟨_,Control.activeContext on'.1 on'.2,next⟩
    simp only [ReleasePC.pauseLoop,List.mem_cons,List.not_mem_nil,or_false] at pcs
    rcases pcs with mov | sys | jump
    · obtain ⟨row,_,next⟩ := Census.F400083.step4000a9 inv on (BitVec.eq_of_toNat_eq mov) step
      exact ordinary row (by rw [next.1]; decide)
    · have ip : s.RIP = 0x4000ae := BitVec.eq_of_toNat_eq sys
      obtain ⟨t,en,row,ph,issue,_,_⟩ := Census.F400083.step4000ae inv on ip step
      refine ⟨?_, ?_⟩
      · intro c vis
        rw [hidden_of_carries row (.inl ph)] at vis
        contradiction
      · intro t' en' found carried
        cases Option.some.inj (row.symm.trans found)
        rw [ph] at carried
        rcases carried with same | ⟨_,impossible⟩ | ⟨_,impossible⟩
        · cases Task.Phase.syscall.inj same
          rw [issue.ret,ip]; decide
        · cases impossible
        · cases impossible
    · obtain ⟨row,_,next⟩ := Census.F400083.step4000b0 inv on (BitVec.eq_of_toNat_eq jump) step
      rcases next.2.2.2.2 with taken | ⟨_,impossible,_⟩
      · exact ordinary row (by rw [taken]; decide)
      · cases impossible
  · apply p.peer (Census.nonPid1Frame_step Pid1Stack.handlers inv mi step _).1
    intro i dec on
    exact own ⟨i,dec,on⟩

private theorem pause_history {h s w} (inv : Invariant installed h s w)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s) (past : ∃ e ∈ h, Control.AtPause e.before) :
    PauseOnly s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp at past
  | @snoc h s d u es _ step ih =>
    let e := Edge.mk s d u es
    obtain ⟨cur,snap⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s cur := by simpa using snap
    obtain ⟨z,member,paused⟩ := past
    apply PauseOnly.step _ prior (machine prior) step
    rcases List.mem_append.mp member with old | final
    · exact ih prior ⟨z,old,paused⟩
    · obtain rfl := List.mem_singleton.mp final
      exact .atPause paused

/-- A terminal wipe preceding a launch wrapper would force its saved return PC
into the pause loop. None of the eight measured wrapper returns is a pause-loop PC. -/
theorem no_pause_at_wrapper {h s w task en nr} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (saved : SavedCall h s task en nr) (allowed : nr ∈ launchNumbers) :
    ¬(Control.AtPause s ∨ ∃ z ∈ h, Control.AtPause z.before) := by
  have held : Coverage.Carries task.phase en := saved.saved.imp_right Or.inl
  intro seen
  have only : PauseOnly s := seen.elim PauseOnly.atPause (pause_history inv @machine)
  have apart : ∀ n ∈ wrapperRets, n ∉ ReleasePC.pauseLoop := by decide
  exact apart _ (wrapperRet_of_saved mi saved allowed) (only.saved task en saved.found held)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
