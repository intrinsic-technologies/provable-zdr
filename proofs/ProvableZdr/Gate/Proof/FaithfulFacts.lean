import ProvableZdr.Spec.Gate.Statements
import ProvableZdr.Gate.Contracts.Launch.ChildBridge

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- A path from the authenticated weights suffix to the requested REQ. Each
skipped frame is legal in the ready phase. Only an authenticated request consumes
a counter, and a valid END has no successor. -/
inductive RequestPath (keys : Keys) (wanted : Nat) : Nat → List Frame → ByteArray → Prop where
  | accept {f fs req} : lengthOk (.ready keys wanted) f.kind f.body.size = true →
      validEnd keys wanted f = false → openReq keys wanted f = some req →
      RequestPath keys wanted wanted (f :: fs) req
  | skip {n f fs req} : lengthOk (.ready keys n) f.kind f.body.size = true →
      validEnd keys n f = false → openReq keys n f = none → RequestPath keys wanted n fs req →
      RequestPath keys wanted n (f :: fs) req
  | advance {n f fs req prev} : lengthOk (.ready keys n) f.kind f.body.size = true →
      validEnd keys n f = false → n ≠ wanted → openReq keys n f = some prev →
      RequestPath keys wanted (n+1) fs req → RequestPath keys wanted n (f :: fs) req

def childExits (tid : Tid) (e : Edge) := e.events.filterMap fun
  | .exit pid st => if pid == tid.toProcessId then some st else none
  | _ => none

theorem frameOf_marker (status : UInt32) (byte : UInt8) (out : ByteArray) :
    frameOf (observedEnding status (some byte)) out = frameOf .notStarted .empty := rfl

theorem decode_exit (status : UInt32) (h : status.toNat % 128 = 0) :
    observedEnding status none = .exited (UInt8.ofNat (status.toNat / 256)) := by
  simp [observedEnding, h]

theorem decode_signal (status : UInt32) (h : status.toNat % 128 ≠ 0) :
    observedEnding status none = .signaled (status.toNat % 128) := by
  simp [observedEnding, h]

/-- Both searches in deadlinePrefix are bounded by the same attempt lifetime. The
delivery edge itself exists and is the first edge excluded from the projected prefix. -/
theorem deadlinePrefix_cut {tid : Tid} {edges cut : List Edge}
    (h : deadlinePrefix tid edges = some cut) :
    cut = edges.take cut.length ∧ cut.length < edges.length := by
  unfold deadlinePrefix at h
  dsimp only at h
  generalize hp : edges.takeWhile _ = before at h
  generalize hr : edges.drop before.length = rest at h
  generalize hd : rest.takeWhile _ = pending at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, delivery, atDelivery, _, _, rfl⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp atDelivery).choose
  have p : before = edges.take before.length := List.prefix_iff_eq_take.mp (hp ▸ List.takeWhile_prefix ..)
  have d : pending = rest.take pending.length := List.prefix_iff_eq_take.mp (hd ▸ List.takeWhile_prefix ..)
  constructor
  · rw [List.length_append, List.take_add, ← p, hr, ← d]
  · rw [← hr, List.length_drop] at lt
    simp only [List.length_append]
    omega

/-- The projection changes the open-file filter. It uses the upstream projection
unchanged for both named pipe queues. -/
theorem projected_pipe (c : ChildKernel.Child) (k : KernelData)
    (reader source sink id : Nat) (named : id = source ∨ id = sink) :
    (projectKernel c k reader source sink).pipe? id = k.pipe? id :=
  (ChildBridge.up c).pipe_kernel k pid1.toProcessId reader source sink id named

theorem projectStart_pipeBytes {joint start : KernelState} {tid : Tid} {source sink id : PipeId}
    (hp : projectStart joint tid source sink = some start) (named : id = source ∨ id = sink) :
    Llama2c.pipeBytes start id = Llama2c.pipeBytes joint id := by
  unfold projectStart at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
  obtain ⟨_, _, task, _, proc, _, space, _, fds, _, fs, _, reader, _, rfl⟩ := hp
  unfold Llama2c.pipeBytes
  rw [projected_pipe _ _ _ _ _ _ named]

end ProvableZdr.Gate.Proof
