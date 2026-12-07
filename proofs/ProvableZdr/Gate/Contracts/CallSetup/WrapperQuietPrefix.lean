import ProvableZdr.Gate.Contracts.CallSetup.WrapperFirst
import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86 X86Proofs

private theorem split_path {s pre e post t} (path : DispatcherPath s (pre ++ e :: post) t) :
    DispatcherPath s pre e.before ∧ Engine.step P e.before e.decision = .next e.after e.events ∧
      DispatcherPath e.after post t := by
  induction pre generalizing s with
  | nil => cases path with | cons run _ later => exact ⟨.nil,run,later⟩
  | cons x xs ih =>
    cases path with
    | cons step allowed tail =>
      obtain ⟨earlier,one,later⟩ := ih tail
      exact ⟨.cons step allowed earlier,one,later⟩

/-- A push records a selected parent run. If every recorded PC at this edge
preserves the stack, an unrecorded peer cannot be a younger push either. -/
theorem no_push_of_record {e : Edge}
    (sites : ∀ pc, parentInstruction e = some pc → gateKeepsFrames pc.toNat = true) :
    ∀ f, stackChange e ≠ .push f := by
  intro f action
  have member : f ∈ callStack [e] := by
    change f ∈ adjustStack [] (stackChange e)
    rw [action]
    exact List.mem_cons_self
  obtain ⟨pos,i,run,sel,_,_⟩ := callStack_origin member
  have atEdge := List.mem_singleton.mp pos
  rw [atEdge] at run sel
  have yes : parentInstruction e = some e.before.RIP := by simp [parentInstruction,run,sel.1,sel.2]
  rw [stackChange_of_keepPC (sites _ yes)] at action
  contradiction

/-- No prologue instruction, syscall issue, pending delay or first reply
pushes a younger frame. The issue and reply are the actual edges of the
matched invocation. Intervening Linux decisions can include peers. -/
theorem wrapper_prefix_no_younger (p : SyscallPrelude) {s body t setup issue delay reply rest answers task entry}
    (path : DispatcherPath s body t) (split : body = setup ++ issue :: delay ++ reply :: rest)
    (source : ∀ e ∈ body, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 s) (start : s.RIP = p.entry)
    (keep : ∀ pc ∈ p.issue :: p.sites, gateKeepsFrames pc.toNat = true)
    (first : ∀ e ∈ setup, parentInstruction e ≠ some p.issue) (record : parentInstruction issue = some p.issue)
    (cur : issue.after.external.current = some pid1) (found : issue.after.external.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (waiting : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a)
    (decision : reply.decision = .reply answers) :
    ∀ e ∈ (setup ++ issue :: delay ++ [reply]), ∀ g, stackChange e ≠ .push g := by
  rw [split] at path source
  simp only [List.append_assoc,List.cons_append] at path source
  obtain ⟨setupPath,_,tailPath⟩ := split_path (pre := setup) (e := issue) path
  obtain ⟨delayPath,_,_⟩ := split_path (pre := delay) (e := reply) tailPath
  intro e member
  simp only [List.append_assoc,List.cons_append] at member
  rcases List.mem_append.mp member with inSetup | later
  · obtain ⟨before,after,place⟩ := List.append_of_mem inSetup
    obtain ⟨earlier,_,_⟩ := split_path (pre := before) (e := e) (place ▸ setupPath)
    have sub (x : Edge) (hx : x ∈ before) : x ∈ setup := place ▸ List.mem_append_left _ hx
    obtain ⟨_,pos,_⟩ := wrapper_before_issue p earlier
      (fun x mem => source x (List.mem_append_left _ (sub x mem))) solo (.inl (start ▸ p.begins))
      (fun x mem => first x (sub x mem))
    apply no_push_of_record
    intro pc yes
    obtain ⟨_,_,_,ip⟩ := parentInstruction_source yes
    have inside := pos.resolve_right (fun eq => first e inSetup (yes.trans (congrArg some (ip.symm.trans eq))))
    exact keep _ (List.mem_cons_of_mem _ (ip ▸ inside))
  · rcases List.mem_cons.mp later with rfl | remaining
    · exact no_push_of_record (fun pc seen => Option.some.inj (record.symm.trans seen) ▸ keep _ List.mem_cons_self)
    rcases List.mem_append.mp remaining with inDelay | last
    · obtain ⟨before,after,place⟩ := List.append_of_mem inDelay
      obtain ⟨earlier,run,_⟩ := split_path (pre := before) (e := e) (place ▸ delayPath)
      obtain ⟨selected,lookup,_⟩ := pending_before_reply earlier cur found ph
        (fun x mem => waiting x (place ▸ List.mem_append_left _ mem))
      apply no_push_of_record
      intro pc yes
      obtain ⟨i,choice,_,_⟩ := parentInstruction_source yes
      rw [choice,VM.engine_run_pending i selected lookup ph] at run
      contradiction
    · obtain rfl := List.mem_singleton.mp last
      apply no_push_of_record
      intro pc yes
      simp [parentInstruction,decision] at yes

end ProvableZdr.Gate.Proof.CallSetup
