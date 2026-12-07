import ProvableZdr.Gate.Proof.Sub.KfProvenance.WriterStep
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePipe
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A pipe recorded by the observer starts with a unique writable description and descriptor. -/
theorem sole_writer_at_birth (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h w e c p} (inv : Invariant installed h e.before w) (target : MachineInv e.after)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (who : c.tid = pid1) (created : createdPipe e c = some p) :
    HandlerWalks.SoleWriter e.after.external p := by
  have nr : c.nr = 293 := by
    apply Classical.byContradiction
    intro bad
    simp [createdPipe,bad,guard,failure,Alternative.failure] at created
  obtain ⟨_,_,result,_,_,_⟩ := Pid1OpenSites.Marker.created_descriptor nr created
  have src := sources inv
  cases e with | mk s d u es =>
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨ref,pending,num,_,_⟩ := Contracts.Attempt.call_reply rfl seen
    let ref1 : KernelData.PendingSyscall s.external pid1 := who ▸ ref
    have number : Engine.syscallNumber ref1.entry.context = 293 := by
      cases c; cases who; exact BitVec.eq_of_toNat_eq (num.symm.trans nr)
    obtain ⟨_,which,_,body,_⟩ := Pid1FdSources.PipeSlots.pending_allocation inv src ref1 number
    obtain ⟨c',n,actual,_,_,_,res,_,_,_,kind⟩ := HandlerWalks.prepare_pipe_frame inv src.machine target which body step
    cases Option.some.inj (seen.symm.trans actual)
    cases Option.some.inj (result.symm.trans res)
    rcases kind with bad | ⟨_,fresh,_⟩
    · exact (by omega : False).elim
    · have same := Option.some.inj (created.symm.trans fresh)
      apply HandlerWalks.pipeAllocSole (fun prior => Extra.OpenPipe.of_source prior (sources prior))
        which inv src.machine body step p
      exact fun ne => (ne same).elim
  · change d = .resume c.tid a at dec
    subst d
    obtain ⟨_,t,en,wait,found,blocked,num,_,_⟩ := Contracts.Attempt.call_resume
      (e := ⟨s,.resume c.tid a,u,es⟩) rfl seen
    have allowed := src.extra.stop.pid1_blocked_number (who ▸ found) blocked
    rw [show Engine.syscallNumber en.context = 293 from BitVec.eq_of_toNat_eq (num.symm.trans nr)] at allowed
    exact ((by decide : (293 : BitVec 64) ∉ [0,1,20,34,42,61,230]) allowed).elim

end ProvableZdr.Gate.Proof.Sub.KfProvenance
