import ProvableZdr.Gate.Contracts.Reply.SessionPackets

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

set_option quotPrecheck false
local notation "Route" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.route
local notation "EmitOp" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit
local notation "Acquire" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire
local notation "Agrees" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.Agrees
local notation "AtIssue" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquired
local notation "AtOutput" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emitted
local notation "AppendOps" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append
expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.route as channelOp_def

private def FirstLifetime (h : SocketHistory) (s : Channels) : Prop :=
  h.valid = true → h.creations ≤ 1 → s.session = .empty

private theorem first_issue (m : Model) (h : SocketHistory) (s : Channels) (e : Edge)
    (first : FirstLifetime h s) : FirstLifetime (Acquire m h e) s := by
  intro ok count
  rw [socketAcquire_def] at ok count
  dsimp only [Id.run,bind,pure] at ok count
  apply first
  · repeat' split at ok
    all_goals simp_all [Bool.and_eq_true]
  · repeat' split at count
    all_goals simp_all <;> omega

private theorem first_op (e : Edge) (op : SocketOp) (h : SocketHistory) (s : Channels)
    (agree : Agrees h s) (first : FirstLifetime h s) : FirstLifetime (EmitOp e h op) (Route s e.actor op) := by
  intro ok count
  have old : h.valid = true := by
    cases op <;> simp only [socketOp_def,Id.run,bind,pure] at ok
    all_goals repeat' split at ok
    all_goals simp_all [Bool.and_eq_true]
  have early : h.creations ≤ 1 := by
    cases op <;> simp only [socketOp_def,Id.run,bind,pure] at count
    all_goals repeat' split at count
    all_goals exact count
  have empty := first old early
  have other (id : Nat) (session : s.active.lookup id = some 5000) : False := by
    obtain ⟨a,b,cut,_⟩ := List.lookup_eq_some_iff.mp session
    have member : (id,5000) ∈ s.active := by simp [cut]
    obtain one | two := (agree old id 5000 member).2.2
    · exact (by decide : (5000 : Nat) ≠ 9000) one.1
    · omega
  cases op <;> simp only [channelOp_def]
  all_goals repeat' split
  all_goals first | exact empty | exact (other _ (by assumption)).elim

private theorem first_ops (e : Edge) (ops : List SocketOp) (h : SocketHistory) (s : Channels)
    (agree : Agrees h s) (first : FirstLifetime h s) :
    Agrees (ops.foldl (EmitOp e) h) (ops.foldl (fun c op => Route c e.actor op) s) ∧
    FirstLifetime (ops.foldl (EmitOp e) h) (ops.foldl (fun c op => Route c e.actor op) s) := by
  induction ops generalizing h s with
  | nil => exact ⟨agree,first⟩
  | cons op ops ih => exact ih _ _ (AtOutput e op h s agree) (first_op e op h s agree first)

/-- A stream byte on port 5000 requires the second socket, even if that
socket has closed by the end of the recorded history. -/
theorem session_empty_at_first_socket (m : Model) (h : List Edge)
    (valid : (socketHistory m (history h)).valid = true)
    (first : (socketHistory m (history h)).creations ≤ 1) : rawAt m h = .empty := by
  have all (xs : List Edge) : Agrees (socketHistory m (history xs.reverse)) (channels (vsockOut m.vsock (history xs.reverse))) ∧
      FirstLifetime (socketHistory m (history xs.reverse)) (channels (vsockOut m.vsock (history xs.reverse))) := by
    induction xs with
    | nil => exact ⟨fun _ _ _ ix => by contradiction, fun _ _ => rfl⟩
    | cons e xs ih =>
      rw [List.reverse_cons,AppendOps]
      unfold channels vsockOut
      simp only [history,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.foldl_append,List.foldl_map]
      exact first_ops e _ _ _ (AtIssue m _ _ e ih.1) (first_issue m _ _ e ih.2)
  have atEnd := (all h.reverse).2
  simp only [List.reverse_reverse] at atEnd
  exact atEnd valid first

theorem tail_excludes_heartbeat {h s w f} (inv : Invariant installed h s w) (held : w.tail = some f) :
    (socketHistory installed (history h)).creations ≠ 1 := by
  intro one
  have src := inv.endpoint.tail
  rw [held] at src
  have positive := src.1
  rw [session_empty_at_first_socket _ _ inv.endpoint.channels.sockets (Nat.le_of_eq one)] at positive
  exact Nat.not_lt_zero _ positive

end ProvableZdr.Gate.Contracts.Reply
