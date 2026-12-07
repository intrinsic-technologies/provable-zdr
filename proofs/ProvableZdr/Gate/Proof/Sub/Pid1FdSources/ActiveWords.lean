import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ServingLow
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair

/-! # Descriptor word lower bounds outside the serving loop -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept Sub.Pid1OpenSites Sub.MTruncate

/-- The lower bounds continue through gate_stop and its cleanup. Only a pipe
reply needs the two occupied boot slots, and it runs inside the serving loop. -/
theorem activated_words_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (act : Activated h)
    (before : ¬ Wiped h) : LowBytes s := by
  let X := fun g t => ∀ v, Invariant installed g t v → Activated g → ¬ Wiped g → LowBytes t
  refine SourceFacts.carried (X := X) ?_ ?_ inv src w inv act before
  · rintro _ _ _ _ _ _ ⟨e,mem,_⟩
    cases mem
  · intro hist t v d u es prior old ih step v' after active unwiped
    let e : Edge := ⟨t,d,u,es⟩
    by_cases init : (∃ i, d = .run i) ∧ Control.selected t ∧ t.RIP = 0x400b56
    · obtain ⟨⟨i,rfl⟩,on,pc⟩ := init
      exact activated_low prior old on pc step
    obtain ⟨x,mem,exec⟩ := active
    rcases List.mem_append.mp mem with early | last
    · refine lowBytes_step_of_pipe_of_agreement agree bss prior old step after.endpoint.refined.machine (fun i eq on pc =>
        unwiped ⟨e,List.mem_append_right _ List.mem_cons_self,⟨i,eq⟩,on,pc⟩) ?_
        (ih v prior ⟨x,early,exec⟩ (fun wiped => unwiped (wiped.mono [e])))
      intro _ call _ _ nr
      have ip := (PipeSlots.pending_allocation prior old call nr).1
      have low := serving_low_of_agreement agree bss prior old (here_pending call)
        ⟨⟨0x4000e0,0x400117,[]⟩,by decide +kernel,
          by change 0x4000e0 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat; omega,
          by change (Pid1Prov.savedIssueContext call.entry).RIP.toNat ≤ 0x400117; omega,List.nil_prefix⟩
      exact ⟨low.zero,low.one⟩
    · obtain rfl := List.mem_singleton.mp last
      exact (init exec).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
