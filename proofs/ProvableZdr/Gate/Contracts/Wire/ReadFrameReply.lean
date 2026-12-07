import ProvableZdr.Gate.Contracts.Wire.ReadFrameProtocol
import ProvableZdr.Gate.Contracts.Wire.Frames
import ProvableZdr.Gate.Contracts.Attempt.Monitor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser Contracts.Attempt

private theorem read_bound {m h s p base old} (cur : ReadCursor m h s p base old) {bs : ByteArray}
    (fits : old.size + bs.size ≤ p.capacity) :
    let data := (monAt m h).session.pending ++ bs
    data.size ≤ 8 + Hpke.fromBE (data.extract 4 8) := by
  cases p with
  | header =>
    have small : old.size + bs.size ≤ 8 := fits
    simp only [cur.pending,ReadPart.lead,ByteArray.empty_append,ByteArray.size_append]
    omega
  | body tag n =>
    have range := (cur.header tag n rfl).2
    have small : old.size + bs.size ≤ n := fits
    let head := (ReadPart.body tag n).lead
    have tagSize : ("ZG1".toUTF8.push tag).size = 4 := by simp [show "ZG1".utf8ByteSize = 3 by decide]
    have hs : head.size = 8 := by simp [head,ReadPart.lead,be_size,show "ZG1".utf8ByteSize = 3 by decide]
    have length : Hpke.fromBE ((head ++ (old ++ bs)).extract 4 8) = n := by
      rw [← hs,ByteArray.extract_append_size_left,hs]
      change Hpke.fromBE ((("ZG1".toUTF8.push tag) ++ Hpke.be 4 n).extract 4 8) = n
      rw [ByteArray.extract_append_eq_right tagSize.symm (by rw [tagSize,be_size])]
      exact read_header_length n range
    change ((monAt m h).session.pending ++ bs).size ≤ _
    rw [cur.pending,ByteArray.append_assoc]
    change (head ++ (old ++ bs)).size ≤ 8 + Hpke.fromBE ((head ++ (old ++ bs)).extract 4 8)
    rw [length,ByteArray.size_append,hs,ByteArray.size_append]
    omega

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

private theorem feed_read {a : Monitor} {input : Input}
    (isRead : input = .eof ∨ ∃ b, input = .wire b)
    (start : ∀ k i, (step a.session input).phase = .starting k i → a.active = none → i = a.attempts.size) :
    (Feed a input).session = step a.session input ∧ (Feed a input).valid = a.valid := by
  rcases isRead with rfl | ⟨_,rfl⟩
  all_goals
    rw [feed_def]
    cases ph : a.session.phase <;> simp only [Id.run,pure] <;>
      repeat' first | exact ⟨rfl,rfl⟩ | split
  all_goals simp_all

/-- A positive return must expose the bytes copied into the requested suffix.
Starting an attempt requires agreement with the next monitor index. -/
structure ReadReplyData (h : List Edge) (e : Edge) (c : Call) : Prop where
  copy : ∀ ret, c.result = some ret → 0 < ret → ∃ bs, returnedBytes e c c.args.arg2 = some bs ∧
    bs.size = ret.toNat ∧ bs.size ≤ c.args.arg3.toNat
  readyIndex : ∀ k i, (monAt installed h).session.phase = .ready k i →
    (monAt installed h).active = none → i = (monAt installed h).attempts.size

theorem ReadReplyData.of_nonpositive {h e} {c : Call}
    (nonpositive : ∀ n, c.result = some n → n ≤ 0)
    (index : ∀ k i, (monAt installed h).session.phase = .ready k i →
      (monAt installed h).active = none → i = (monAt installed h).attempts.size) :
    ReadReplyData h e c :=
  ⟨fun ret eq pos => (Int.not_lt.mpr (nonpositive ret eq) pos).elim,index⟩

inductive ReadTrace (e : Edge) (c : Call) (before after : Session) : Prop where
  | blocked (result : c.result = none) (same : after = before) : ReadTrace e c before after
  | retry (result : c.result = some (-4)) (same : after = before) : ReadTrace e c before after
  | eof {ret} (result : c.result = some ret) (intr : ret ≠ -4) (nonpos : ret ≤ 0)
      (phase : after.phase = .truncating) (empty : after.pending = .empty) : ReadTrace e c before after
  | data {ret bs} (result : c.result = some ret) (positive : 0 < ret)
      (copy : returnedBytes e c c.args.arg2 = some bs) (size : bs.size = ret.toNat)
      (parsed : ReadParse before bs after) : ReadTrace e c before after

theorem ReadTrace.pending_after {h e c} (reading : Receiving (monAt installed h).session.phase)
    (trace : ReadTrace e c (monAt installed h).session (monAt installed (h ++ [e])).session) :
    SendPendingCut installed (h ++ [e]) := by
  intro leaves
  cases trace with
  | blocked _ same | retry _ same => exact (leaves (same ▸ reading)).elim
  | eof _ _ _ _ empty => rw [empty]; decide
  | data _ _ _ _ parsed => exact parsed.pending_after reading leaves

theorem read_reply_trace {h s w d u es c} (inv : Invariant installed h s w) (hist : h ≠ [])
    (site : siteAt h s = .readFrame) (reading : Receiving (monAt installed h).session.phase)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (output : es.filterMap installed.vsock.output = []) (nsm : installed.nsm.observe ⟨s,d,u,es⟩ = ([],[]))
    (reply : ReadReplyData h ⟨s,d,u,es⟩ c) :
    let e := Edge.mk s d u es
    let a := monAt installed h
    let b := monAt installed (h ++ [e])
    ReadTrace e c a.session b.session ∧ b.valid = true := by
  let e := Edge.mk s d u es
  let a := monAt installed h
  obtain ⟨_,_,p,base,old,ch,_,_,cur,fd,_,_,len⟩ := (inv.endpoint.refined.wire hist).reading d u es c site call pid nr
  obtain ⟨file,lookup,_,peer⟩ := fd.2.2
  change e.callFile c = some file at lookup
  change installed.vsock.peer e.before file = some (3,5000) at peer
  have post : monAt installed (h ++ [e]) = {observe installed a e with pos := a.pos+1} := by
    simp only [a,monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  dsimp only
  change ReadTrace e c a.session _ ∧ _
  rw [post]
  have silent : e.events.filterMap installed.vsock.output = [] := output
  change e.call = some c at call
  change installed.nsm.observe e = ([],[]) at nsm
  have valid : a.valid = true := inv.endpoint.monitor
  cases result : c.result with
  | none =>
    have same : observe installed a e = a := by
      simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,Id.run,bind,pure,forIn] <;> split <;> rfl
    rw [same]
    exact ⟨.blocked result rfl,valid⟩
  | some ret =>
    by_cases intr : ret = -4
    · subst ret
      have same : observe installed a e = a := by
        simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,Id.run,bind,pure,forIn] <;> split <;> rfl
      rw [same]
      exact ⟨.retry result rfl,valid⟩
    by_cases pos : 0 < ret
    · obtain ⟨bs,copy,size,bound⟩ := reply.copy ret result pos
      change returnedBytes e c c.args.arg2 = some bs at copy
      have step : observe installed a e = Feed a (.wire bs) := by
        simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,intr,Int.not_le.mpr pos,copy,Id.run,bind,pure,forIn] <;> split <;> rfl
      have fit : old.size + bs.size ≤ p.capacity := by have := cur.remaining; omega
      have parsed := read_parse reading bs (read_bound cur fit)
      obtain ⟨sess,ok⟩ := feed_read (a := a) (.inr ⟨bs,rfl⟩)
        (fun k i started => reply.readyIndex k i (parsed.start_index reading started))
      rw [step]
      exact ⟨.data result pos copy size (sess ▸ parsed),ok.trans valid⟩
    · have le := Int.le_of_not_gt pos
      have step : observe installed a e = Feed a .eof := by
        simp [observe,call,pid,nr,lookup,peer,result,silent,nsm,intr,le,Id.run,bind,pure,forIn] <;> split <;> rfl
      have eof {s : Session} (reads : Receiving s.phase) :
          (Spec.Gate.step s .eof).phase = .truncating ∧ (Spec.Gate.step s .eof).pending = .empty := by
        obtain ⟨_,_,_,_⟩ := s
        cases reads <;> exact ⟨rfl,rfl⟩
      obtain ⟨ph,clear⟩ := eof reading
      have okStart : ∀ k i, (Spec.Gate.step a.session .eof).phase = .starting k i → a.active = none →
          i = a.attempts.size := by rw [show (Spec.Gate.step a.session .eof).phase = .truncating from ph]; simp
      obtain ⟨sess,ok⟩ := feed_read (a := a) (.inl rfl) okStart
      rw [step]
      exact ⟨.eof result intr le (sess ▸ ph) (sess ▸ clear),ok.trans valid⟩

end ProvableZdr.Gate.Contracts.Wire
