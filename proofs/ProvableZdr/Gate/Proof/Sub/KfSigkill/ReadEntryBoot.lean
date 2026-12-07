import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryDefs

/-! # Boot ingress helpers

`sessionConnected_of_connects`: once port 5000 is in the channel record's connect log, the
port-5000 connect is an event of the history (`Extra.SessionConnected`). The boot ledger's stage
`sessionConnected id` (`channels = {active := [(id, 5000)], connects := [9000, 5000], ..}`) gives
`BootConnected` by it. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- A property of a left fold's result comes from the start or from one element. -/
theorem fold_origin {α β : Type} (g : β → α → β) (P : β → Prop) (Q : α → Prop)
    (step : ∀ s x, P (g s x) → P s ∨ Q x) :
    ∀ (ops : List α) (s0 : β), P (ops.foldl g s0) → P s0 ∨ ∃ x ∈ ops, Q x
  | [], _, hp => .inl hp
  | x :: ops, s0, hp => by
    rcases fold_origin g P Q step ops (g s0 x) hp with h1 | ⟨y, mem, q⟩
    · rcases step s0 x h1 with h2 | q
      · exact .inl h2
      · exact .inr ⟨x, List.mem_cons_self .., q⟩
    · exact .inr ⟨y, List.mem_cons_of_mem _ mem, q⟩

/-- Port 5000 in the connect log means a port-5000 connect event in the history. -/
theorem sessionConnected_of_connects {h : List Edge}
    (mem : 5000 ∈ (channels (vsockOut installed.vsock (history h))).connects) :
    Extra.SessionConnected h := by
  unfold channels at mem
  have step : ∀ (s : Channels) (x : Option Tid × SocketOp),
      5000 ∈ (match x with
        | (t, op) =>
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
          | .shutdown _ | .other => invalid : Channels).connects →
      5000 ∈ s.connects ∨ ∃ id cid flag, x.2 = .connect id cid 5000 flag := by
    intro s x hm
    obtain ⟨t, op⟩ := x
    cases op with
    | connect id cid port toHost =>
      dsimp only at hm
      split at hm
      · exact .inl hm
      · simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact .inl hm
        · exact .inr ⟨id, cid, toHost, by rw [hm]⟩
    | stream id bs =>
      dsimp only at hm
      split at hm
      · exact .inl hm
      · split at hm <;> exact .inl hm
    | close id =>
      dsimp only at hm
      split at hm <;> exact .inl hm
    | shutdown id => exact .inl hm
    | other => exact .inl hm
  rcases fold_origin _ (fun s : Channels => 5000 ∈ s.connects)
    (fun x : Option Tid × SocketOp => ∃ id cid flag, x.2 = .connect id cid 5000 flag) step _ _ mem with
    absurd | ⟨⟨t, op⟩, xmem, id, cid, flag, eq⟩
  · simp at absurd
  · simp only [vsockOut, List.mem_flatMap, List.mem_map] at xmem
    obtain ⟨e, emem, op', opmem, pair⟩ := xmem
    simp only at eq
    subst eq
    cases pair
    exact ⟨e, emem, id, cid, flag, opmem⟩

end ProvableZdr.Gate.Proof.KfSigkill
