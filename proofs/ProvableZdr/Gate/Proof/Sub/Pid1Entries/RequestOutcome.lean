import ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntryArrival
import ProvableZdr.Gate.Proof.ReceiveReq
import ProvableZdr.Gate.Proof.ReceiveEnd

/-! # The REQ and END frames at their common entry -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser

structure Input where
  finish : Bool
  keys : Keys
  index : Nat
  body : ByteArray

def Input.kind (a : Input) : UInt8 := if a.finish then 6 else 2

def Input.accepted (a : Input) : Bool :=
  if a.finish then validEnd a.keys a.index ⟨6, a.body⟩
  else (openReq a.keys a.index ⟨2, a.body⟩).isSome

structure AtEntry (a : Input) (h : List Edge) (s : KernelState) : Prop where
  kind : s.regValue .r12 = BitVec.ofNat 64 a.kind.toNat
  size : a.body.size = if a.finish then 27 else 1048
  length : s.regValue .r14 = BitVec.ofNat 64 a.body.size
  body : bytesAt s 0x4510c0 a.body
  keys : keysAt s a.keys
  counter : bytesAt s 0x5510d0 (littleBytes 8 a.index)
  bound : a.index < 2^64
  refused : a.accepted = false →
    (monAt installed h).session.phase = .sending fail (.ready a.keys a.index)

/-- The physical tag, body, keys and counter agree with the session that dispatched this frame. -/
theorem marker {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400e89) : ∃ a, AtEntry a h s := by
  have vis := (walk_of_run walkPremises idleFrame readEdge_holds (Walk.run walkPremises) inv).live active
  have ip : s.RIP.toNat = 0x400e89 := by rw [pc]; rfl
  rw [ip] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
  obtain ⟨t, tags, kind, h0, s0, w0, body, since, valid, session, bodyAt, r14, state⟩ := vis.1
  have state0 := (since.static 0x5510e0 (.inr ⟨by decide, by decide⟩)).symm.trans state
  obtain ⟨keys, index, phase, ⟨req16, rep16, reqAt, repAt⟩, counterAt, small⟩ :=
    Sub.MTruncate.ReqEntry.record_ready since.record state0
  have key : keysAt s keys :=
    ⟨req16, rep16, since.bytes reqAt (by omega) (fun i hi => .inl ⟨by omega, by omega⟩),
      since.bytes repAt (by omega) (fun i hi => .inl ⟨by omega, by omega⟩)⟩
  have counterSize := Crypto.littleBytes_size index
  have word := since.bytes counterAt (by omega) (fun i hi => .inr ⟨by omega, by omega⟩)
  rcases tags with rfl | rfl
  · have sz : body.size = 1048 := by simpa [lengthOk] using valid
    refine ⟨⟨false, keys, index, body⟩, kind, sz, r14, bodyAt, key, word, small, ?_⟩
    intro refused
    change (openReq keys index ⟨2, body⟩).isSome = false at refused
    have res := Receive.request_wire_result (last := (Frame.mk 2 body).encode) (s := {(monAt installed h0).session with pending := .empty})
      phase (by simp only [ByteArray.empty_append]) sz
    cases opened : openReq keys index ⟨2, body⟩ with
    | none => rw [session.1, res, opened]
    | some _ => simp [opened] at refused
  · have sz : body.size = 27 := by simpa [lengthOk] using valid
    refine ⟨⟨true, keys, index, body⟩, kind, sz, r14, bodyAt, key, word, small, ?_⟩
    intro refused
    change validEnd keys index ⟨6, body⟩ = false at refused
    have res := Receive.end_wire_result (last := (Frame.mk 6 body).encode) (s := {(monAt installed h0).session with pending := .empty})
      phase (by simp only [ByteArray.empty_append]) sz
    rw [session.1, res, refused]; rfl

end ProvableZdr.Gate.Proof.Pid1Entries.Request
