import ProvableZdr.Gate.Contracts.Wire.SocketRoute
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

set_option quotPrecheck false
local notation "EmitOp" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit
local notation "Acquire" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire
local notation "AppendOps" => privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append

expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.emit as socketOp_def
expose_eqn ProvableZdr.Gate.Contracts.Wire.SocketRoute ProvableZdr.Gate.Contracts.Wire.SocketRoute.acquire as socketAcquire_def

private theorem valid_before_ops (e : Edge) (ops : List SocketOp) (s : SocketHistory)
    (ok : (ops.foldl (EmitOp e) s).valid = true) : s.valid = true := by
  induction ops generalizing s with
  | nil => exact ok
  | cons op ops ih =>
    have one := ih (EmitOp e s op) ok
    cases op <;> simp [socketOp_def,Id.run,bind,pure,Bool.and_eq_true] at one
    all_goals repeat' split at one
    all_goals simp_all [Bool.and_eq_true]

private theorem no_ops_after_close (e : Edge) (ops : List SocketOp) (s : SocketHistory)
    (closed : s.live = none) (ok : (ops.foldl (EmitOp e) s).valid = true) : ops = [] := by
  cases ops with
  | nil => rfl
  | cons op ops =>
    have one := valid_before_ops e ops (EmitOp e s op) ok
    cases op <;> simp [socketOp_def,Id.run,bind,pure,closed] at one
    all_goals split at one <;> simp_all

/-- The session write may present a list of observations to the parser. Socket
history forces every stream in it to use the same active socket. A close, if
present, follows all those streams. -/
private theorem session_ops {e : Edge} (ops : List SocketOp) (s : SocketHistory) (id : Nat)
    (actor : e.actor = some pid1) (live : s.live = some id) (connected : s.connected = true)
    (second : s.creations = 2) (ok : (ops.foldl (EmitOp e) s).valid = true) :
    ∃ chunks : List ByteArray, ∃ closed : Bool,
      ops = chunks.map (SocketOp.stream id ·) ++ (if closed then [SocketOp.close id] else []) := by
  induction ops generalizing s with
  | nil => exact ⟨[],false,rfl⟩
  | cons op ops ih =>
    have one := valid_before_ops e ops (EmitOp e s op) ok
    cases op with
    | connect | other | shutdown => simp [socketOp_def,connected,actor,Id.run,bind,pure] at one
    | close sock =>
      have cond : s.valid = true ∧ id = sock := by
        simpa [socketOp_def,live,actor,Id.run,bind,pure,Bool.and_eq_true] using one
      have same := cond.2
      subst sock
      have empty := no_ops_after_close e ops (EmitOp e s (.close id)) rfl ok
      exact ⟨[],true,by rw [empty]; rfl⟩
    | stream sock data =>
      have cond : s.valid = true ∧ id = sock := by
        simpa [socketOp_def,live,second,connected,actor,Id.run,bind,pure,Bool.and_eq_true] using one
      obtain ⟨valid,rfl⟩ := cond
      have unchanged : EmitOp e s (.stream id data) = s := by
        simp [socketOp_def,valid,live,second,connected,actor,Id.run,bind,pure]
        cases s <;> simp_all
      rw [List.foldl_cons,unchanged] at ok
      obtain ⟨chunks,closed,hist⟩ := ih s live connected second ok
      exact ⟨data :: chunks,closed,by simp only [hist,List.map_cons,List.cons_append]⟩

theorem session_write_ops {m h e c w pre issued old ch f next b j}
    (p : PendingSend m h e c w pre issued old ch f next b j) (inv : Invariant m h e.before w)
    (call : e.call = some c) (actor : e.actor = some pid1) (write : c.nr = 1)
    (valid : (socketHistory m (history (h ++ [e]))).valid = true) :
    ∃ chunks : List ByteArray, ∃ closed : Bool, e.events.filterMap m.vsock.output =
      chunks.map (.stream ch.socket ·) ++ (if closed then [.close ch.socket] else []) := by
  let past := socketHistory m (history h)
  obtain ⟨connected,live,second⟩ := Wire.SocketRoute.live_session_socket m h inv.endpoint.channels.sockets p.channel
  have same : Acquire m past e = past := by simp [socketAcquire_def,call,write,Id.run,bind,pure]
  rw [AppendOps] at valid
  change ((_ : List SocketOp).foldl (EmitOp e) (Acquire m past e)).valid = true at valid
  exact session_ops _ past _ actor live connected second (same ▸ valid)


def joinPackets : List ByteArray → ByteArray
  | [] => .empty
  | x :: xs => x ++ joinPackets xs

private theorem routed_packets (base : List (Option Tid × SocketOp)) {id : Nat}
    (route : (channels base).active.lookup id = some 5000) (chunks : List ByteArray) (close : Bool) :
    (channels (base ++ ((chunks.map (SocketOp.stream id ·) ++ (if close then [SocketOp.close id] else [])).map (some pid1,·)))).session =
      (channels base).session ++ joinPackets chunks := by
  induction chunks generalizing base with
  | nil =>
    cases close with
    | false => simp [joinPackets]
    | true =>
      simp only [joinPackets,List.map_nil,List.nil_append,ite_true,List.map_cons,
        ByteArray.append_empty,channels,List.foldl_append,List.foldl_cons,List.foldl_nil]
      split <;> rfl
  | cons x xs ih =>
    let past := channels base
    have one : channels (base ++ [(some pid1,.stream id x)]) = {past with session := past.session ++ x} := by
      unfold channels
      rw [List.foldl_append]
      change (match past.active.lookup id with
        | some 9000 => {past with heartbeat := past.heartbeat ++ x}
        | some 5000 => {past with session := past.session ++ x}
        | _ => {past with valid := false}) = _
      change past.active.lookup id = some 5000 at route
      rw [route]
      rfl
    have later := ih (base ++ [(some pid1,.stream id x)]) (by rw [one]; exact route)
    rw [one] at later
    simpa only [joinPackets,List.map_cons,List.cons_append,List.append_assoc,
      List.singleton_append,List.nil_append,past,ByteArray.append_assoc] using later

/-- A returned or resumed write contributes precisely the joined stream bytes
to the port-5000 parser, even if the edge also closes the socket. -/
theorem session_write_bytes {m h e c w pre issued old ch f next b j}
    (p : PendingSend m h e c w pre issued old ch f next b j) (inv : Invariant m h e.before w)
    (call : e.call = some c) (actor : e.actor = some pid1) (write : c.nr = 1)
    (valid : (socketHistory m (history (h ++ [e]))).valid = true) :
    ∃ chunks : List ByteArray, ∃ closed : Bool, e.events.filterMap m.vsock.output =
      chunks.map (.stream ch.socket ·) ++ (if closed then [.close ch.socket] else []) ∧
      rawAt m (h ++ [e]) = rawAt m h ++ joinPackets chunks := by
  obtain ⟨chunks,closed,ops⟩ := session_write_ops p inv call actor write valid
  refine ⟨chunks,closed,ops,?_⟩
  simpa only [rawAt,vsockOut,history,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,actor,ops] using routed_packets (vsockOut m.vsock (history h)) p.channel chunks closed

end ProvableZdr.Gate.Contracts.Reply
