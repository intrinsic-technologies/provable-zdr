import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeOpen
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketCreate
import ProvableZdr.Gate.Contracts.Wire.SendPacketLoop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Walk Transfers Procs.Retry.Write

/-- Error packets can supply only an errno on this particular operation's list. -/
theorem allowedErrors {α : Type} {post : α → Prop} (allowed : List Errno)
    {tail : Option Errno → SysM α} (none_ : Produces (tail none) post)
    (some_ : ∀ e ∈ allowed, Produces (tail (some e)) post) : Produces (readErrorAnswer? allowed >>= tail) post := by
  intro ctx last value ran
  obtain ⟨answer, mid, read, more⟩ := run_bind_ok ran
  rcases Contracts.Wire.error_answer_cases ctx allowed with ⟨_, _, r⟩ | ⟨e, _, mem, _, r⟩ | ⟨_, _, r⟩
  · cases read.symm.trans r; exact none_ more
  · cases read.symm.trans r; exact some_ e mem more
  · cases read.symm.trans r

theorem normalMember {es : List Errno} (valid : es.all (fun e => (Errno.restartCode? e.result).isNone) = true)
    {e} (member : e ∈ es) : Errno.restartCode? e.result = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp valid e member)

theorem producesIte {α : Type} {post : α → Prop} (cond : Prop) [Decidable cond] (a b : SysM α)
    (yes : Produces a post) (no : Produces b post) : Produces (if cond then a else b) post := by
  split <;> assumption

/-- lean-x86: the setup errnos depend on whether a socket is open (`EAFNOSUPPORT` only
while none is); both lists are restart-free. -/
private theorem setupNormal {k : KernelData} {e : Errno} (member : e ∈ Socket.Create.setupErrnos k) :
    Errno.restartCode? e.result = none := by
  unfold Socket.Create.setupErrnos at member
  split at member <;> exact normalMember (by decide) member

private def createdValue : Except Errno LinuxUser.Socket → Prop
  | .ok _ => True
  | .error e => Errno.restartCode? e.result = none

set_option maxHeartbeats 900000 in
private theorem socketCreationValue (args : Socket.Create.Arguments) :
    Produces (Socket.Create.sockCreate args) createdValue := by
  unfold Socket.Create.sockCreate
  repeat' first
    | with_reducible apply producesIte
    | (with_reducible apply produces_ret; first | trivial | decide | (apply normalMember _ (by assumption); decide))
    | with_reducible apply produces_throw
    | with_reducible refine allowedErrors _ ?_ (fun e member => ?_)
    | with_reducible refine produces_bind (fun _ => ?_)
    | split
    | dsimp only
    | simp only [pure_bind]
  all_goals apply produces_ret
  all_goals simp only [createdValue]
  all_goals first
    | trivial
    | decide
    | (rename_i h; cases h; apply normalMember _ (by assumption); decide)
    | (apply normalMember _ (by assumption); decide)
    | (rename_i h; cases h; exact setupNormal (by assumption))
    | (exact setupNormal (by assumption))
    | (rename_i h; exact (h _ rfl).elim)
    | contradiction

private theorem socketValue {s : KernelState} {c last : Context} {v} (args : Socket.Create.Arguments)
    (base : c.kernel = s.external) (call : KernelData.PendingSyscall s.external pid1) (free : Pid1SlotFree s 8)
    (run : (Socket.Create.execute args).run c = .ok (v, last)) : Errno.restartCode? v = none := by
  unfold Socket.Create.execute at run
  split at run
  · cases run; decide
  obtain ⟨created, mid, made, rest⟩ := run_bind_ok run
  have kept := (Installs.Reads.sockCreate args made).trans base
  have createdOk := socketCreationValue args made
  cases created with
  | error e => cases rest; exact createdOk
  | ok sock =>
    dsimp only at rest
    obtain ⟨tab, c2, got, afterTable⟩ := run_bind_ok rest
    obtain ⟨rfl, table⟩ := run_getFileTable got
    have tabAt : s.external.fileTable? call.task.fileTable = some tab := by
      simpa only [kept, KernelData.currentFileTable?, KernelData.currentTask?, call.selected,
        Option.bind_some, (pendingSyscall_lookup call).2.1] using table
    obtain ⟨limit, c3, limits, afterLimit⟩ := run_bind_ok afterTable
    have frame := (Reads.limit _ limits).trans kept
    obtain ⟨ctx, c4, gotCtx, afterGet⟩ := run_bind_ok afterLimit
    cases gotCtx
    obtain ⟨choice, c5, choose, afterChoice⟩ := run_bind_ok afterGet
    have _ := (Reads.reservation _ _ _ _ choose).trans frame
    cases choice with
    | failed failure => cases afterChoice; exact reservationNormal _
    | reserved res =>
      -- lean-x86: a file-allocation failure after the reservation is a gap (the
      -- answer is read and discarded), so the reserved branch always returns the descriptor.
      obtain ⟨_, _, _, afterTask⟩ := run_bind_ok afterChoice
      obtain ⟨_, _, _, afterAlloc⟩ := run_bind_ok afterTask
      obtain ⟨_, _, _, afterGet⟩ := run_bind_ok afterAlloc
      obtain ⟨_, _, _, returned⟩ := run_bind_ok afterGet
      cases returned
      have small : res.descriptor ≤ 8 := reservation_le_free (free _ _ (pendingSyscall_lookup call).2.1 tabAt) res
      apply VM.restartCode?_eq_none_of_lt
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))]
      exact Nat.lt_of_le_of_lt small (by decide)

theorem socketCompleted : Completed 41 := by
  intro h s w tid answers r inv src call pending turn nr ran ready nonrestore check
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  let args := Socket.Create.Arguments.decode (Engine.syscallArguments call.entry.context)
  obtain ⟨v, mid, space, post, body, out, sweep, final⟩ := Files.dispatch_return
    (body := fun a => Socket.Create.execute (.decode a)) rfl ran
  have ordinary := socketValue args rfl call (eighthSlotFree inv src) body
  have preserved : mid.kernel.tasks = s.external.tasks ∧ mid.kernel.current = some pid1 ∧ VM.NoKvm mid.kernel := by
    apply Installs.socket_preserves (fun k => k.tasks = s.external.tasks ∧ k.current = some pid1 ∧ VM.NoKvm k)
      _ _ args ⟨rfl, call.selected, src.machine.pid1.noKvm⟩ body
    · intro k table fd h
      exact ⟨h.1, h.2.1, h.2.2.files, h.2.2.vms⟩
    · intro k owner fd sockets id status flag h
      refine ⟨h.1, h.2.1, ?_, h.2.2.vms⟩
      intro n file hit driver
      rw [openFiles_installOpenFile] at hit
      split at hit
      · cases hit; intro bad; cases bad
      · exact h.2.2.files _ _ hit driver
  change Kvm.releaseUnheld space mid = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ preserved.2.2.allKvmReferenced] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  apply False.elim (check (parentReturn src call out ordinary (final ▸ preserved.2.1) ?_))
  simpa only [final, KernelData.task?, preserved.1] using (pendingSyscall_lookup call).2.1

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
