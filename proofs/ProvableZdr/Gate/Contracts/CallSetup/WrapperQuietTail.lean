import ProvableZdr.Gate.Contracts.CallSetup.WrapperQuietPrefix
import ProvableZdr.Gate.Contracts.CallSetup.FirstFramePop
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.WrapperBackward

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86 X86Proofs

/-- Once a singleton wrapper replies at its RET, no PID-1 instruction can
intervene before the matched RET. An earlier RET would pop an unpushed frame. -/
theorem matched_ret_tail_idle {body above before s rest t} (span : FrameInterval body above)
    (split : body = before ++ rest) (path : DispatcherPath s rest t)
    (clean : ∀ e ∈ before, ∀ g, stackChange e ≠ .push g)
    (source : ∀ e ∈ rest, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 s) (site : WrapperRetSite s.RIP) : ∀ e ∈ rest, parentInstruction e = none := by
  induction path generalizing before with
  | nil => simp
  | @cons s d u es tail t step _ _ ih =>
    let x : Edge := ⟨s,d,u,es⟩
    obtain ⟨task,found,phase⟩ := solo.user
    have selected : Control.selected s := ⟨solo.current,by simp [found,phase,Task.Phase.isUser]⟩
    by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      obtain ⟨_,m⟩ := source x List.mem_cons_self
      have pop := (gate_ret_execution m selected site.1 site.2.1 site.2.2 step).2.1
      obtain ⟨e,mem,g,pushed⟩ := span.pop_after_push split pop
      exact (clean e mem g pushed).elim
    · obtain view | bad := solo.interleaving (fun _ _ => False) (fun i eq => (run ⟨i,eq⟩).elim) step
      · have stable : u.RIP = s.RIP := (congrArg (·.RIP) view.cpu).trans rfl
        have none : parentInstruction x = none := by
          cases choice : d <;> simp [parentInstruction,x,choice] <;> exact (run ⟨_,choice⟩).elim
        have kept := stackChange_of_nonrun (e := x) (fun i eq => run ⟨i,eq⟩)
        have next : body = (before ++ [x]) ++ tail := by simpa [List.append_assoc,x] using split
        have prior (e : Edge) (member : e ∈ before ++ [x]) (g : CallFrame) : stackChange e ≠ .push g := by
          rcases List.mem_append.mp member with old | last
          · exact clean _ old _
          · obtain rfl := List.mem_singleton.mp last
            rw [kept]; intro eq; contradiction
        have quiet := ih next prior (fun e mem => source e (List.mem_cons_of_mem _ mem)) (view.solo solo) (stable ▸ site)
        intro e mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact none
        · exact quiet e later
      · contradiction

set_option maxRecDepth 8192 in
theorem measured_prelude_keeps (p : SyscallPrelude) (member : p ∈ measuredPreludes) :
    ∀ pc ∈ p.issue :: p.sites, gateKeepsFrames pc.toNat = true := by
  have checked : ((p.issue :: p.sites).map BitVec.toNat).all gateKeepsFrames = true := by
    simp only [measuredPreludes,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact fun pc mem => List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨pc,mem,rfl⟩)

/-- Use the original issue, pending interval and first reply of an unmatched
wrapper frame to prove that the remainder of a returning reply is idle.
This is the post-reply condition in GetrandomContinuation. -/
theorem wrapper_reply_rest_idle (p : SyscallPrelude) (measured : p ∈ measuredPreludes)
    {s body t setup issue delay reply rest answers task entry above}
    (span : FrameInterval body above) (path : DispatcherPath s body t)
    (split : body = setup ++ issue :: delay ++ reply :: rest)
    (source : ∀ e ∈ body, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 s) (start : s.RIP = p.entry)
    (first : ∀ e ∈ setup, parentInstruction e ≠ some p.issue) (record : parentInstruction issue = some p.issue)
    (cur : issue.after.external.current = some pid1) (found : issue.after.external.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (waiting : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a)
    (decision : reply.decision = .reply answers) (suffix : DispatcherPath reply.after rest t)
    (returned : Solo pid1 reply.after) (retPC : reply.after.RIP = p.issue + (2 : BitVec 64)) :
    ∀ e ∈ rest, parentInstruction e = none := by
  have clean := wrapper_prefix_no_younger p path split source solo start (measured_prelude_keeps p measured)
    first record cur found ph waiting decision
  let before := setup ++ issue :: delay ++ [reply]
  have cut : body = before ++ rest := by simp [before,split,List.append_assoc]
  exact matched_ret_tail_idle span cut suffix clean (fun e mem => source e (cut ▸ List.mem_append_right _ mem))
    returned (retPC ▸ p.retSite)

end ProvableZdr.Gate.Proof.CallSetup
