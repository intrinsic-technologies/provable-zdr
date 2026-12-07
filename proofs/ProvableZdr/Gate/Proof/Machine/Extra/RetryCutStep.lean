import ProvableZdr.Gate.Proof.Machine.Extra.IoRetry
import ProvableZdr.Gate.Proof.Machine.Extra.CloseReply
import ProvableZdr.Gate.Proof.Sub.IoRetry.Cut
import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyAll
import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewCore

/-! The stop field across the retry of a blocked pipe or VSOCK transfer, without a descriptor that
holds the wait's description. `Sub.IoRetry.resume_cut` gives the frame up to the kernel before the
retry's final release; `retry_formed` forms the stop field there; the release of the wait's one
description is `release_checked_stop`. What is left to the caller is `Reblocked`: the facts of a
wait the retry installs again. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The stop field reads the last edge only through the task rows at its two ends. An edge that
issues no call may therefore record the state the field holds at as its target. -/
theorem stop_edge_after {h : List Edge} {s a v : KernelState} {d : Decision} {es : List Event}
    (stop : KernelStop (h ++ [⟨s,d,a,es⟩]) v) (quiet : ∀ i, d ≠ .run i) :
    KernelStop (h ++ [⟨s,d,v,es⟩]) v := by
  refine ⟨stop.debug, ?_, stop.files, stop.sockets, stop.held, stop.blocked, stop.signals,
    stop.exitWork, stop.ownership⟩
  intro tid t e row saved
  obtain ⟨pre, x, tail, i, owner, mid, eq, run, attempt, capture, carried⟩ := stop.issue tid t e row saved
  rcases List.eq_nil_or_concat tail with rfl | ⟨init, last, shape⟩
  · have «ends» : (⟨s,d,a,es⟩ : Edge) = x := by
      have both := congrArg List.getLast? eq
      simpa using both
    subst «ends»
    exact absurd run (quiet i)
  · rw [List.concat_eq_append] at shape
    subst shape
    have split : h ++ [(⟨s,d,a,es⟩ : Edge)] = (pre ++ x :: init) ++ [last] := by
      rw [eq]; simp
    obtain ⟨front, back⟩ := List.append_inj' split rfl
    cases back
    refine ⟨pre, x, init ++ [⟨s,d,v,es⟩], i, owner, mid, by rw [front]; simp, run, attempt, capture, ?_⟩
    intro y member k endpoint
    rcases List.mem_append.mp member with old | final
    · exact carried y (List.mem_append_left _ old) k endpoint
    · obtain rfl := List.mem_singleton.mp final
      simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
      rcases endpoint with rfl | rfl
      · exact carried ⟨s,d,a,es⟩ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) _ (by simp)
      · exact ⟨t, row, saved⟩

/-- The final release of a retried transfer keeps the stop field: the wait references one
description, which stays if anything holds it and otherwise takes one checked release. -/
theorem release_wait_stop {h s k events} {wait : Wait} (transfer : TransferWait wait)
    (stop : KernelStop h s) (tables : ReleaseTables s.external)
    (released : s.external.releaseOpenFilesChecked (wait.releaseOrder s.external.openFileHeld) =
      .ok (k, events)) :
    KernelStop h {s with external := k} := by
  obtain ⟨f, order⟩ : ∃ f, wait.releaseOrder s.external.openFileHeld =
      [f].filter (fun f => !s.external.openFileHeld f) := by
    rcases transfer with ⟨f,_,_,rfl⟩ | ⟨f,_,_,rfl⟩ | ⟨f,_,_,_,rfl⟩ | ⟨f,_,_,_,rfl⟩ | ⟨it,rfl⟩ | ⟨it,rfl⟩ <;>
      exact ⟨_, rfl⟩
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok released
  rw [order] at fold
  cases held : s.external.openFileHeld f with
  | true =>
    simp only [held, Bool.not_true, List.filter_cons_of_neg, Bool.false_eq_true, not_false_eq_true,
      List.filter_nil, List.foldlM_nil, pure, Except.pure] at fold
    cases fold
    exact stop
  | false =>
    cases one : s.external.releaseOpenFileChecked f with
    | error err =>
      simp [held, List.foldlM, one, bind, Except.bind] at fold
    | ok m =>
      simp [held, List.foldlM, one, bind, Except.bind, pure, Except.pure] at fold
      subst fold
      exact release_checked_stop stop tables (KernelData.releaseOpenFileCheckedE_of_ok one)

/-- The facts of a wait a retried transfer installs again (the retry ran `body` from the grown
kernel `g` and blocked on `w'`): the same description, a valid socket wait, no connect wait, and in
the record's scope the copy ranges and the caller's wait shape. -/
def Reblocked (s : KernelState) (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) : Prop :=
  ∀ {g : KernelData} {body : SysM Outcome} {c mid : Context} {t : Task} {w' : Wait},
    KernelFrame.Grows s.external g → Sub.IoRetry.Grown task.space s.external g →
    Resume.ChosenBody tid task entry wait body → c.kernel = Resume.started g tid task entry →
    body.run c = .ok (.blocked, mid) → Sub.IoRetry.BodyPost g tid task entry .blocked mid.kernel →
    mid.kernel.current = some tid → mid.kernel.task? tid = some t → t.phase = .blocked entry w' →
    w'.references = wait.references ∧
    (∀ sw, w' = .socket sw →
      mid.kernel.sockets.socketWaitValid mid.kernel.openFiles mid.kernel.nextPidIdentity sw = true) ∧
    (∀ f, w' ≠ .socket (.vsock (.connect f))) ∧
    ((tid = pid1 ∨ childExecutable s tid ≠ some 4) →
      waitArgs {s with external := mid.kernel} tid t entry w' ∧ (tid ≠ pid1 → childWait entry w') ∧
        (tid = pid1 → ParentWaitArgs entry w'))

/-- A retried pipe or VSOCK transfer keeps the stop field, given the facts of a wait it installs
again. No descriptor has to hold the wait's description. -/
theorem transfer_retry_of {h s u w tid task entry wait answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s) (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) (transfer : TransferWait wait)
    (childPipe : tid ≠ pid1 → (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d))
    (operands : Reblocked s tid task entry wait)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    KernelStop (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  obtain ⟨_, facts⟩ := mi.procs
  have carried : Sub.IoRetry.Carried s.external :=
    ⟨mi.peerPages, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm,
      mi.sockets⟩
  obtain ⟨g, grown, grows, pre, es', frame, free, socks, release, reblock⟩ :=
    Sub.IoRetry.resume_cut Sub.IoRetry.bodyFrames Sub.IoRetry.retryGrowthOwn carried found blocked transfer
      (Sub.IoRetry.solo_of_leaders facts.leaders found) childPipe body
  obtain ⟨rows, sockF, descs⟩ := Sub.IoRetry.IoRetryFrame.under grown frame
  have rowsK : IoRetryRows s.external pre tid task entry :=
    ⟨rows.current, rows.groups, rows.exe, rows.others, rows.peers, rows.fs, rows.ident, rows.self,
      rows.sockets⟩
  have sockK : IoRetrySockets s.external pre := ⟨sockF.next, sockF.present, sockF.errors, sockF.waits⟩
  have seed := retry_seed stop descs sockK rowsK.ident
    (retry_resets stop descs sockK.next found blocked transfer rowsK.sockets)
  have formed := retry_formed (d := .resume tid answers) (es := es) inv mi stop seed found blocked
    rowsK (by
      intro t w' got ph
      obtain ⟨body', c, mid, pick, start, ran', post, on, row, rfl⟩ := reblock t w' got ph
      obtain ⟨refs, valid, -, args⟩ := operands grows grown pick start ran' post on row ph
      refine ⟨?_, valid, trivial, fun scope => ?_⟩
      · intro id member
        exact seed.held tid task wait found (by simp [Task.heldWait, blocked]) id (refs ▸ member)
      · obtain ⟨a, c', p⟩ := args scope
        exact ⟨waitArgs_of_space (s := {s with external := mid.kernel}) rfl rfl a, c', p⟩)
  have tables : ReleaseTables pre := ⟨formed.files, formed.ownership.1, formed.ownership.2, socks, free⟩
  have done := release_wait_stop transfer formed tables release
  rw [kernel]
  exact stop_edge_after done (by intro i eq; cases eq)

end ProvableZdr.Gate.Proof.Extra.KernelStop
