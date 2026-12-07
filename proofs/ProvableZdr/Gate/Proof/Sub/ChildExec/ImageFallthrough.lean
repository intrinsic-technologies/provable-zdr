import ProvableZdr.Gate.Proof.Sub.ChildExec.ImagePosition

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

private def follows : Place → Place → Bool
  | .before n,.before m | .test n,.branch m => n == m
  | .past,.past => true
  | _,_ => false

private theorem fall_table {addr site} (found : postBody? addr = some site) :
    follows (place addr) (place (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat) = true := by
  unfold postBody? at found
  split at found <;> cases found <;> rfl

private theorem test_sign {s u : KernelState} {i : StepInputs} {addr site n}
    (found : postBody? addr = some site) (effect : (site.row.effect (attemptState s i.bits)).Holds s u)
    (test : place addr = .test n) : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by
  have sign (bits : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb) :
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by simpa using bits
  unfold postBody? at found
  split at found <;> cases found
  all_goals first
    | exact sign effect.flags.2.2.2.2.1
    | change Place.before _ = .test _ at test; cases test
    | change Place.past = .test _ at test; cases test

/-- At all seven TEST instructions the sign flag records the value returned
by the wrapper. Ordinary instructions preserve the required history length. -/
theorem body_position {s u tid p i es addr site xs} (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid xs) (pc : s.RIP.toNat = addr) (found : postBody? addr = some site)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  have access := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) found path ref pc
  obtain ⟨_,ran,_,ip,eff,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have seen := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at seen
  rw [pc] at seen
  have next := fall_table found
  have view := live_frame ref (written.trans (CallSetup.applyWrites_byteStores _ _))
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip]
  cases a : place addr <;> cases b : place (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat <;>
    simp only [a,b,follows,beq_iff_eq] at next <;> try contradiction
  · rw [a] at seen
    subst_vars; exact seen
  · subst_vars
    rw [a] at seen
    intro sf
    exact seen ((test_sign found eff a).symm.trans sf)
  · trivial

private theorem jump_targets {addr site} (found : postJump? addr = some site) : place (site.form.target addr).toNat = .past := by
  unfold postJump? at found; split at found <;> cases found <;> rfl

private theorem jump_fall {addr site} (found : postJump? addr = some site) (s : KernelState)
    (notTaken : jumpTaken s site.form = false) :
    ∃ n, place addr.toNat = .branch n ∧ place (addr + BitVec.ofNat 64 site.form.length).toNat = .before n ∧
      (StatusFlags.ofRFLAGS s.RFLAGS).SF = false := by
  unfold postJump? at found
  split at found <;> cases found <;> first | exact ⟨_,rfl,rfl,notTaken⟩ | cases notTaken

theorem jump_position {s u tid i es site xs} (path : PathState s tid) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid xs) (found : postJump? s.RIP = some site)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨_,ran,_,same,_,ip⟩ := region_jump site.form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  rw [ip]
  cases take : jumpTaken s site.form with
  | true => simp only [ite_true,jump_targets found]; trivial
  | false =>
    obtain ⟨n,source,target,ok⟩ := jump_fall found s take
    simp only [Bool.false_eq_true,ite_false,target]
    have before := old _ (resume_live ref)
    change At s tid xs (live s) (place s.RIP.toNat) at before
    rw [source] at before
    exact before ok

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
