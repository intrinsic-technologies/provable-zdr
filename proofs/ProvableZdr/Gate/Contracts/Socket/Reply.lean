import ProvableZdr.Gate.Proof.Files.DefaultDelivery
import ProvableZdr.Gate.Proof.Files.Notify
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Files.SignalActions
import ProvableZdr.Gate.Contracts.Socket.KeepsDefs
import ProvableZdr.Gate.Contracts.Socket.Keeps.Low
import ProvableZdr.Gate.Contracts.Socket.Keeps.High

/-! # Socket protocols across a reply decision

`OnlyVsockSockets` after an accepted `.reply` decision. The reply either completes the
current task's pending call (the observed call of the edge, checked by `permittedCall`) or
advances a task that is exiting, finishing an `execve`, or starting.

The pending case splits into the dispatch of the permitted number (`execute_protocols`) and
its completion (`complete_protocols`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open Files

namespace SocketReply

/-- An accepted reply to a pending call dispatches that call, the observed call of the edge,
and completes it. A task with no seccomp filter allows every call. -/
theorem pending_dispatch {s u : KernelState} {answers es tid}
    (filters : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (current : s.external.current = some tid)
    (pending : (s.external.pendingSyscall? tid).isSome = true)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = tid ∧
      ∃ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args answers (Engine.cpuInfo P) = .ok r ∧
        Engine.completeSyscall P s tid r = .next u es := by
  obtain ⟨call, found⟩ := Option.isSome_iff_exists.mp pending
  have observed : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    simp [Edge.call, current, found]
  obtain ⟨c, observed⟩ := observed
  have pid : c.tid = tid := by
    have actor := actor_of_call observed
    simp only [Edge.actor, current] at actor
    exact (Option.some.inj actor).symm
  refine ⟨c, observed, pid, ?_⟩
  apply reply_dispatch_of_allow _ step observed pid
  intro call' _
  unfold Engine.seccompVerdict
  rw [filters tid call'.task (Option.get_mem call'.present)]

/-- Every number a gate, child or engine task may call. -/
def replyNumbers : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 12, 16, 19, 20, 33, 34, 42, 57, 59, 61, 62, 117, 119, 158, 218, 228, 230, 231, 293, 302, 318]

theorem permitted_number {e : Edge} {c : Call} (permitted : permittedCall installed e c) :
    c.nr ∈ replyNumbers ∨ c.nr = 41 := by
  have numbers := permitted.1
  have covers (l : List Nat) (all : l.all (fun n => replyNumbers.contains n || n == 41) = true)
      (mem : c.nr ∈ l) : c.nr ∈ replyNumbers ∨ c.nr = 41 := by
    have := List.all_eq_true.mp all _ mem
    simpa using this
  split at numbers
  · exact covers _ (by decide +kernel) numbers
  · split at numbers
    · exact covers _ (by decide +kernel) numbers
    · exact covers _ (by decide +kernel) numbers

/-! Per-number leaves `keeps_n`: see `Socket/Keeps/Low.lean` and `Socket/Keeps/High.lean`. -/

/-- `socket` keeps every socket VSOCK given the permitted creation arguments. -/
theorem keeps_socket {k raw answers cpu r} (family : raw.arg1 = 40) (type : raw.arg2 = 0x80001)
    (protocol : raw.arg3 = 0) (old : OnlyVsockSockets k) (actions : defaultActions k)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) :
    OnlyVsockSockets r.kernel ∧ defaultActions r.kernel ∧ ∀ context fp, r.outcome ≠ .restores context fp := by
  have which : catalog.lookup 41 = some (Handler.returning (fun a =>
      Socket.Create.execute (Socket.Create.Arguments.decode a))) := rfl
  obtain ⟨_, _, _, _, body, out, sweep, finish⟩ := dispatch_return which ran
  exact ⟨socket_dispatch_protocols family type protocol old ran,
    actions_of_processes actions (finish ▸ (driver_processes sweep).trans
      (socket_call_process_tables family type protocol body).2),
    returns_no_restore out⟩

theorem execute_keeps {e : Edge} {c : Call} (permitted : permittedCall installed e c)
    {k answers cpu r} (old : OnlyVsockSockets k) (actions : defaultActions k)
    (ran : Syscalls.execute k (BitVec.ofNat 64 c.nr) c.args answers cpu = .ok r) :
    OnlyVsockSockets r.kernel ∧ defaultActions r.kernel ∧ ∀ context fp, r.outcome ≠ .restores context fp := by
  rcases permitted_number permitted with mem | socket
  case inr =>
    obtain ⟨_, family, type, protocol⟩ := permitted.2.1 socket
    rw [socket] at ran
    exact keeps_socket family type protocol old actions ran
  simp only [replyNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at ran
  · exact keeps_0 old actions ran
  · exact keeps_1 old actions ran
  · exact keeps_2 old actions ran
  · exact keeps_3 old actions ran
  · exact keeps_8 old actions ran
  · exact keeps_9 old actions ran
  · exact keeps_10 old actions ran
  · exact keeps_11 old actions ran
  · exact keeps_12 old actions ran
  · exact keeps_16 old actions ran
  · exact keeps_19 old actions ran
  · exact keeps_20 old actions ran
  · exact keeps_33 old actions ran
  · exact keeps_34 old actions ran
  · exact keeps_42 old actions ran
  · exact keeps_57 old actions ran
  · exact keeps_59 old actions ran
  · exact keeps_61 old actions ran
  · exact keeps_62 old actions ran
  · exact keeps_117 old actions ran
  · exact keeps_119 old actions ran
  · exact keeps_158 old actions ran
  · exact keeps_218 old actions ran
  · exact keeps_228 old actions ran
  · exact keeps_230 old actions ran
  · exact keeps_231 old actions ran
  · exact keeps_293 old actions ran
  · exact keeps_302 old actions ran
  · exact keeps_318 old actions ran

private theorem fatalProtocols {s u : KernelState} {pid status es out}
    (old : SocketKeep.Kept s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    OnlyVsockSockets u.external := by
  rw [Files.fatal_delivery_eq] at ran
  change (match runOutcome s.external [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = _ at ran
  cases h : runOutcome s.external [] (Exit.fatal pid status) with
  | error stop => rw [h] at ran; cases stop <;> contradiction
  | ok r =>
    rw [h] at ran
    cases ran
    obtain ⟨last, body, eq⟩ := Walk.runOutcome_ok h
    exact eq ▸ (Low.IO.fatal pid status old body).1.1

private theorem deliveryPass {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (old : SocketKeep.Kept s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : OnlyVsockSockets u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact protocols_of_sockets old.1 ((privconst% ProvableZdr.Gate.Proof.Files.DefaultDelivery
      ProvableZdr.Gate.Proof.Files.finish_wake) ran).sockets
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact protocols_of_sockets old.1 ((privconst% ProvableZdr.Gate.Proof.Files.DefaultDelivery
      ProvableZdr.Gate.Proof.Files.finish_wake) ran).sockets
    rename_i task isTask
    split at ran <;> try exact protocols_of_sockets old.1 ((privconst% ProvableZdr.Gate.Proof.Files.DefaultDelivery
      ProvableZdr.Gate.Proof.Files.finish_wake) ran).sockets
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := dequeueSignal s.external t task info
    have next : SocketKeep.Kept k := by
      unfold k dequeueSignal
      split
      · exact old
      · exact old.modifyProcess task.process (fun p => {p with sharedPending := p.sharedPending.erase info}) (fun _ => rfl)
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :=
      ih next later
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases old.2 _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [isDefault,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact fatalProtocols (s := {s with external := k}) next ran

/-- Signal delivery as a task returns to user mode keeps every socket VSOCK: dequeuing and
handler frames leave the socket table alone, and a fatal default action releases descriptors
only through the exit stages. -/
theorem deliver_protocols {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (old : OnlyVsockSockets s.external) (actions : defaultActions s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    OnlyVsockSockets u.external := by
  have refresh {result : Step.Result} (h : Rseq.onUserReturn t result = .next u out)
      (before : ∀ {v es}, result = .next v es → OnlyVsockSockets v.external) : OnlyVsockSockets u.external := by
    cases result with
    | next v es => exact protocols_of_sockets (before rfl) (user_return_frame h).sockets
    | _ => cases h
  unfold Engine.deliverSignals at ran
  apply refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact deliveryPass _ ⟨old, actions⟩ dispatch
    · exact protocols_of_sockets old ((privconst% ProvableZdr.Gate.Proof.Files.DefaultDelivery
        ProvableZdr.Gate.Proof.Files.finish_frame) dispatch).sockets
  · exact protocols_of_sockets old ((privconst% ProvableZdr.Gate.Proof.Files.DefaultDelivery
      ProvableZdr.Gate.Proof.Files.finish_frame) dispatch).sockets

/-- Completion of a dispatched call keeps every socket VSOCK. Only `rt_sigreturn`, which no
gate or engine task may call, restores a context. -/
theorem complete_protocols {p : Machine.Platform} {s u : KernelState} {r : Syscalls.Result} {tid es}
    (old : OnlyVsockSockets r.kernel) (actions : defaultActions r.kernel) (noRestore : ∀ context fp, r.outcome ≠ .restores context fp)
    (ran : Engine.completeSyscall p s tid r = .next u es) : OnlyVsockSockets u.external := by
  simp only [Engine.completeSyscall, Rseq.guardTransition] at ran
  split at ran <;> try contradiction
  cases out : r.outcome with
  | returns value =>
    simp only [out] at ran
    split at ran
    · first
        | exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
        | (split at ran <;> contradiction)
    cases caller : r.kernel.pendingSyscall? tid with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      exact deliver_protocols (s := Engine.resumeSyscall {s with external := r.kernel} c _) old actions ran
  | executes entry sp =>
    simp only [out] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    exact deliver_protocols old actions ran
  | restores context fpstate =>
    simp only [out] at ran
    exact (noRestore context fpstate out).elim
  | blocked =>
    simp only [out] at ran
    split at ran
    · cases ran; exact old
    · split at ran <;> try contradiction
      split at ran <;> try contradiction
      cases ran
      intro id sock found
      exact old id sock (by simpa [KernelData.socket?, Rseq.scheduleRefreshFor, KernelData.modifyTask] using found)
  | exits =>
    simp only [out] at ran
    split at ran <;> try contradiction
    cases ran; exact old

/-- A parent notification with no current task leaves the socket table alone. -/
theorem notify_keeps {k next : KernelData} {answers events}
    (old : OnlyVsockSockets k) (notified : k.notifyParent answers = some (next, events)) :
    OnlyVsockSockets next := by
  have frame := (privconst% ProvableZdr.Gate.Proof.Files.Notify ProvableZdr.Gate.Proof.Files.notify_resources) notified
  have same := congrArg KernelData.sockets frame
  exact protocols_of_sockets old same

/-- Advancing an exiting task or finishing an `execve`. -/
theorem advance_keeps {k answers cpu r} {body : Syscalls.SysM Syscalls.Outcome}
    (which : (∃ work, body = Syscalls.advanceExit work) ∨ body = Syscalls.finishExec)
    (old : OnlyVsockSockets k) (actions : defaultActions k)
    (ran : Syscalls.runOutcome k answers body cpu = .ok r) :
    OnlyVsockSockets r.kernel ∧ defaultActions r.kernel ∧ ∀ context fp, r.outcome ≠ .restores context fp := by
  let safe (out : Outcome) := ∀ context fp, out ≠ .restores context fp
  have grow {op : SysM Outcome} (keep : Low.IO.Post safe op) : Low.IO.Post safe (growingStacks op) := by
    intro ctx last out prior ok
    refine Contracts.Attempt.growing_stacks_post op SocketKeep.Kept (fun o k => SocketKeep.Kept k ∧ safe o)
      (fun _ _ _ kept body => keep kept body) ?_ prior ok
    intro k id start count perm kind kept
    unfold StackGrowth.grow
    split <;> exact kept
  obtain ⟨last, executed, eq⟩ := Walk.runOutcome_ok ran
  suffices h : Low.IO.Post safe body by
    obtain ⟨kept, result⟩ := h (ctx := {kernel := k, answers, cpu}) ⟨old, actions⟩ executed
    exact ⟨eq ▸ kept.1, eq ▸ kept.2, result⟩
  rcases which with ⟨work, rfl⟩ | rfl
  · apply grow
    intro ctx last value kept ok
    refine ⟨Low.IO.advance work none kept ok, ?_⟩
    have exited : value = .exits := by
      unfold Exit.advance at ok
      repeat' first
        | (cases ok; rfl)
        | contradiction
        | (with_reducible obtain ⟨_, _, _, ok⟩ := run_bind_ok ok)
        | dsimp only at ok
        | split at ok
    subst value
    exact fun _ _ => nofun
  · apply grow
    repeat' first
      | with_reducible apply (privconst% ProvableZdr.Gate.Contracts.Socket.Keeps.HighCommon
          ProvableZdr.Gate.Proof.SocketReply.High.execComplete)
      | with_reducible apply Low.IO.postThrow
      | with_reducible refine Low.IO.postAct ?_ (fun _ => ?_)
      | (rintro ctx v last kept ⟨⟩; exact kept)
      | high_step

/-- A task starting after `clone`. -/
theorem start_keeps {k answers cpu r address}
    (old : OnlyVsockSockets k) (actions : defaultActions k)
    (ran : Syscalls.run k answers (Syscalls.Clone.start address) cpu = .ok r) :
    OnlyVsockSockets r.kernel ∧ defaultActions r.kernel := by
  have body : SocketKeep.KeepsAct (Clone.start address) := by
    unfold Clone.start
    apply High.retry
    repeat' first | with_reducible apply Low.IO.store32 | high_step
  obtain ⟨last, executed, eq⟩ := Walk.runOutcome_ok ran
  have kept := (Low.IO.finalMap body (ctx := {kernel := k, answers, cpu}) ⟨old, actions⟩ executed).1
  exact eq ▸ kept

/-- `OnlyVsockSockets` after an accepted reply decision. -/
theorem reply_protocols {s u : KernelState} {answers es}
    (actions : defaultActions s.external)
    (filters : ∀ tid task, s.external.task? tid = some task → task.seccompFilters = [])
    (calls : ∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c)
    (old : OnlyVsockSockets s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : OnlyVsockSockets u.external := by
  cases current : s.external.current with
  | none =>
    simp only [Engine.step, current, Option.isNone_none, Bool.true_and] at step
    split at step
    · split at step
      · rename_i next events notified
        cases step
        exact notify_keeps old notified
      · contradiction
    · contradiction
  | some tid =>
    cases pending : s.external.pendingSyscall? tid with
    | some call =>
      obtain ⟨c, observed, _, r, ran, done⟩ :=
        pending_dispatch filters current (by simp [pending]) step
      obtain ⟨keeps, kept, noRestore⟩ := execute_keeps (calls c observed) old actions ran
      exact complete_protocols keeps kept noRestore done
    | none =>
      simp only [Engine.step, current, pending, Option.isNone_some, Bool.false_and,
        Bool.false_eq_true, ite_false] at step
      split at step
      · split at step
        · rename_i r ran
          obtain ⟨keeps, kept, noRestore⟩ := advance_keeps (.inl ⟨_, rfl⟩) old actions ran
          exact complete_protocols keeps kept noRestore step
        · rename_i stop _
          cases stop <;> contradiction
      · split at step
        · rename_i r ran
          obtain ⟨keeps, kept, noRestore⟩ := advance_keeps (.inr rfl) old actions ran
          exact complete_protocols keeps kept noRestore step
        · rename_i stop _
          cases stop <;> contradiction
      · split at step
        · rename_i stop _
          cases stop <;> contradiction
        · rename_i r ran
          simp only [Rseq.guardTransition] at step
          split at step <;> try contradiction
          obtain ⟨keeps, kept⟩ := start_keeps old actions ran
          exact deliver_protocols (s := _) keeps kept step
      · contradiction

end SocketReply

end ProvableZdr.Gate.Proof
