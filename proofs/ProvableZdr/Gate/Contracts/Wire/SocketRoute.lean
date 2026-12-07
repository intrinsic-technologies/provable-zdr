import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Wire.SocketRoute
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude

private def route (s : Channels) (t : Option Tid) (op : SocketOp) : Channels :=
  let invalid := {s with valid := false}
  match op with
  | .connect id cid port toHost =>
    if t != some pid1 || cid != 3 || toHost || (s.active.lookup id).isSome then invalid else
    {s with active := (id,port)::s.active, connects := s.connects ++ [port]}
  | .stream id bs =>
    if t != some pid1 then invalid else match s.active.lookup id with
    | some 9000 => {s with heartbeat := s.heartbeat ++ bs}
    | some 5000 => {s with session := s.session ++ bs}
    | _ => invalid
  | .close id =>
    if t == some pid1 && (s.active.lookup id).isSome then
      {s with active := s.active.filter fun p => p.1 != id} else invalid
  | .shutdown _ | .other => invalid

private def acquire (model : Model) (h : SocketHistory) (e : Edge) : SocketHistory := Id.run do
  let mut h := h
  if let some c := e.call then
    if c.nr == 41 then
      let allowed := c.tid == pid1 && c.args.arg1 == 40 && c.args.arg2 == 0x80001 && c.args.arg3 == 0 &&
        h.live.isNone && (h.creations == 0 || (h.creations == 1 && h.heartbeatClosed))
      h := {h with valid := h.valid && allowed}
      if let some n := c.result then
        if n ≥ 0 then
          let id := (descriptorFile? e.after pid1 n.toNat).bind model.vsock.socketId
          h := {h with creations := h.creations+1, live := id, valid := h.valid && id.isSome, connected := false}
    if c.nr == 0 && c.tid == pid1 && h.creations == 1 && h.connected &&
        (e.callFile c).bind model.vsock.socketId == h.live && c.result.any (· > 0) then
      let bytes := returnedBytes e c c.args.arg2
      h := {h with echo := h.echo ++ bytes.getD .empty, valid := h.valid && h.heartbeatWritten == octets [0xb7] && bytes.isSome}
  return h

private def emit (e : Edge) (h : SocketHistory) (op : SocketOp) : SocketHistory := Id.run do
  let mut h := h
  match op with
  | .connect id cid port flag =>
    let ok := e.actor == some pid1 && h.live == some id && !h.connected && !flag && cid == 3 &&
      ((h.creations == 1 && port == 9000) || (h.creations == 2 && port == 5000))
    h := {h with valid := h.valid && ok, connected := true}
  | .stream id bytes =>
    h := {h with valid := h.valid && e.actor == some pid1 && h.connected && h.live == some id}
    if h.creations == 1 then
      h := {h with heartbeatWritten := h.heartbeatWritten ++ bytes}
      h := {h with valid := h.valid && (h.heartbeatWritten.isEmpty || h.heartbeatWritten == octets [0xb7])}
  | .close id =>
    h := {h with
      valid := h.valid && e.actor == some pid1 && h.live == some id
      heartbeatClosed := h.heartbeatClosed || (h.creations == 1 && h.echo == octets [0xb7] &&
        h.heartbeatWritten == octets [0xb7]), live := none, connected := false}
  | .shutdown _ | .other => h := {h with valid := false}
  return h

private def Agrees (h : SocketHistory) (s : Channels) : Prop :=
  h.valid = true → ∀ id port, (id, port) ∈ s.active →
    h.connected = true ∧ h.live = some id ∧
      ((port = 9000 ∧ h.creations = 1) ∨ (port = 5000 ∧ h.creations = 2))

private theorem acquired (m : Model) (h : SocketHistory) (s : Channels) (e : Edge)
    (old : Agrees h s) : Agrees (acquire m h e) s := by
  intro valid id port route
  unfold acquire at valid ⊢
  dsimp only [Id.run, pure, bind] at valid ⊢
  have before : h.valid = true := by
    repeat' split at valid
    all_goals simp_all [Bool.and_eq_true]
  obtain ⟨connected,live,role⟩ := old before id port route
  repeat' split at valid
  all_goals simp_all [Bool.and_eq_true]

  all_goals split <;> simp_all

private theorem lookup_present {i p : Nat} {xs : List (Nat × Nat)} (mem : (i,p) ∈ xs) :
    (xs.lookup i).isSome = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    by_cases eq : i = k
    · simp [List.lookup,eq]
    · have tail : (i,p) ∈ xs := (List.mem_cons.mp mem).resolve_left (fun h => eq (congrArg Prod.fst h))
      simpa [List.lookup,show (i == k) = false from beq_eq_false_iff_ne.mpr eq] using ih tail

private theorem emitted (e : Edge) (op : SocketOp) (h : SocketHistory) (s : Channels)
    (old : Agrees h s) : Agrees (emit e h op) (route s e.actor op) := by
  intro valid id port member
  cases op <;> unfold emit at valid ⊢ <;> unfold route at member
  all_goals dsimp only [Id.run, bind, pure] at valid member ⊢
  all_goals repeat' split at valid
  all_goals repeat' split at member
  all_goals try simp_all only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Bool.or_eq_true, List.mem_cons, Prod.mk.injEq, List.mem_filter, bne_iff_ne]
  all_goals grind [Agrees,lookup_present]


set_option maxHeartbeats 3000000 in
private theorem history_append (m : Model) (h : List Edge) (e : Edge) :
    socketHistory m (history (h ++ [e])) =
      (e.events.filterMap m.vsock.output).foldl (emit e) (acquire m (socketHistory m (history h)) e) := by
  unfold socketHistory
  rw [List.foldl_append]
  generalize old : List.foldl _ _ (history h).edges = past
  simp only [List.foldl_cons,List.foldl_nil]
  unfold acquire
  dsimp only [Id.run,bind,pure]
  have loop (xs : List SocketOp) (st : SocketHistory) (g : SocketOp → SocketHistory → Id (ForInStep SocketHistory))
      (step : ∀ op state, g op state = .yield (emit e state op)) :
      forIn xs st g = xs.foldl (emit e) st := by
    induction xs generalizing st with
    | nil => rfl
    | cons op xs ih => simp only [List.forIn_cons,step,List.foldl_cons]; exact ih _
  cases ec : e.call
  all_goals try (rename_i c; cases res : c.result <;> simp only [ec,res])
  all_goals repeat' first
    | (apply loop; intro op st; cases op <;> dsimp [emit] <;> first | rfl | split <;> rfl; done)
    | (split <;> rename_i condition <;> try simp (config := {maxSteps := 100000}) only [condition, ↓reduceIte])

private theorem ops_agree (e : Edge) (ops : List SocketOp) (h : SocketHistory) (s : Channels)
    (old : Agrees h s) : Agrees (ops.foldl (emit e) h) (ops.foldl (fun c op => route c e.actor op) s) := by
  induction ops generalizing h s with
  | nil => exact old
  | cons op ops ih => exact ih _ _ (emitted e op h s old)

theorem live_session_socket (m : Model) (h : List Edge) {id}
    (valid : (socketHistory m (history h)).valid = true)
    (active : (channels (vsockOut m.vsock (history h))).active.lookup id = some 5000) :
    (socketHistory m (history h)).connected = true ∧
    (socketHistory m (history h)).live = some id ∧
    (socketHistory m (history h)).creations = 2 := by
  have invariant : Agrees (socketHistory m (history h)) (channels (vsockOut m.vsock (history h))) := by
    suffices all : ∀ xs : List Edge, Agrees (socketHistory m (history xs.reverse))
        (channels (vsockOut m.vsock (history xs.reverse))) by simpa using all h.reverse
    intro xs
    induction xs with
    | nil => simp [Agrees,channels,vsockOut,history]
    | cons e xs ih =>
      rw [List.reverse_cons]
      rw [history_append]
      unfold channels vsockOut
      simp only [history,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.foldl_append,List.foldl_map]
      exact ops_agree e _ _ _ (acquired m _ _ e ih)
  have mem {xs : List (Nat × Nat)} {i p : Nat} (ok : xs.lookup i = some p) : (i,p) ∈ xs := by
    induction xs with
    | nil => contradiction
    | cons head tail ih =>
      obtain ⟨k,v⟩ := head
      by_cases eq : i = k
      · simp_all [List.lookup]
      · apply List.mem_cons_of_mem
        apply ih
        simpa [List.lookup,show (i == k) = false from beq_eq_false_iff_ne.mpr eq] using ok
  have facts := invariant valid id 5000 (mem active)
  exact ⟨facts.1,facts.2.1,facts.2.2.resolve_left (fun bad => (by decide : (5000 : Nat) ≠ 9000) bad.1) |>.2⟩

end ProvableZdr.Gate.Contracts.Wire.SocketRoute
