import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSpan
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadCreateRow
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.Receive.ReadFrameMonitor

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.Kept Pid1Entries Census

/-- The record point preceding the creating open already observed the session secret. -/
private theorem record_before_create {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fdc) :
    ∃ pre tail key, h = pre ++ tail ∧ (monAt installed pre).session.phase = .load key ∧
      sk (rxAt installed pre) = some key := by
  have pos : ∃ p ∈ Chunk.loadCreateRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x400fbf,0x400fe5,[]⟩,by decide,by change 0x400fbf ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400fe5; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨pre,e,_,rest,_,cut,prior,_,on,anchor,_⟩ := Row.holds_regs_src Chunk.loadCreateRow Chunk.loadCreate_closed
    (by simp [Chunk.loadCreateRow]) rfl (by simp [Chunk.loadCreateRow]) inv src _ (here_capture sel) pos
  have ip : e.before.RIP.toNat = 0x400fb8 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact Nat.le_antisymm hi lo
    · simp [Chunk.loadCreateRow] at bad
  have vis := (read_trace prior (src_prefix src cut)).2.1.visible _ (Control.activeContext on.1 on.2)
  change Vis e.before.RIP.toNat pre e.before _ at vis
  rw [ip] at vis
  change ArrivalAt 4 1 _ _ _ ∧ _ at vis
  obtain ⟨h0,s0,w0,body,since,_,_,_,_,state⟩ := vis.1
  obtain ⟨key,phase,secret,_⟩ := record_load since.record ((since.static _ (.inr ⟨by decide,by decide⟩)).symm.trans state)
  obtain ⟨readTail,split,_⟩ := since.tail
  exact ⟨h0,readTail ++ e :: rest,key,by simp [cut,split],phase,secret⟩

private theorem wrapping_size {key body kw keys} (opened : openLoad key body = some (kw,keys)) :
    kw.size = 16 := by
  simp only [openLoad,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at opened
  obtain ⟨_,_,ctx,_,pair,_,_,ok,_,_,_,_,value⟩ := opened
  cases pair with
  | mk plain next =>
    cases value
    by_cases size : plain.size = 16
    · exact size
    · simp [size,guard] at ok

/-- The open wrapper's entry cut identifies the monitor keys at the caller.
The record that supplied its secret also identifies those keys in the received frames. -/
theorem creating_keys_at_call {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fdc) (run : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    ∃ kw keys rest, (monAt installed h).session.phase = .creating kw keys ∧ kw.size = 16 ∧
      loadKeys (rxAt installed h) = some (kw,keys,rest) ∧ w.next = 0 := by
  obtain ⟨row,_,target⟩ := F400980P2.step400fdc inv sel pc run
  have on : Control.selected u := ⟨row.current.trans sel.1,row.task ▸ sel.2⟩
  obtain ⟨kw,keys,phase⟩ := after.endpoint.memory.createOpen on target.1
  have silent := Launch.pid1_run_noEmission (h := h) src.machine sel.1 run
  rw [silent.2.2.2.2] at phase
  change (monAt installed h).session.phase = .creating kw keys at phase
  obtain ⟨base,tail,key,cut,old,secret⟩ := record_before_create inv src sel pc
  obtain ⟨derive,doc⟩ := Receive.loadKey_of_record (cut ▸ inv) old secret
  rw [← cut] at derive doc
  obtain ⟨rest,keysEq⟩ := Receive.loadKeys_of_creating (m := installed) (es := h) phase derive doc
  obtain ⟨_,_,_,_,_,_,_,_,opened⟩ := Receive.creating_frames (m := installed) (es := h) phase
  refine ⟨kw,keys,rest,phase,wrapping_size opened,keysEq,?_⟩
  rcases inv.index.next 0 (by rw [phase]; rfl) with index | ⟨_,_,sending,_⟩
  · exact index
  · rw [phase] at sending
    cases sending

/-- The successful LOAD scrub has an archived creating call with exactly the
same wrapping key and session keys as its current input transcript. -/
theorem scrub_create_keys {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) :
    ∃ pre e tail v kw keys rest, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x400fdc ∧
      (monAt installed pre).session.phase = .creating kw keys ∧ kw.size = 16 ∧
      loadKeys (rxAt installed h) = some (kw,keys,rest) ∧
      (keysAt e.before keys → bytesAt e.before 0x4510a0 kw → keysAt s keys ∧ bytesAt s 0x4510a0 kw) := by
  obtain ⟨pre,e,tail,v,cut,prior,on,call,⟨i,decision⟩,fixed⟩ := create_origin_run inv src sel pc
  obtain ⟨_,after⟩ := Contracts.Reply.after_edge inv cut
  obtain ⟨b,d,t,events⟩ := e
  cases decision
  obtain ⟨kw,keys,rest,phase,size,loaded,_⟩ := creating_keys_at_call prior (src_prefix src cut) on call
    (PhaseSrc.anchor_step inv cut rfl) after
  obtain ⟨⟨more,frames⟩,draws,nsm⟩ := Contracts.Reply.received_prefix installed pre (_ :: tail)
  refine ⟨pre,_,tail,v,kw,keys,rest ++ more,cut,prior,on,call,phase,size,?_,?_⟩
  · rw [cut]
    exact Contracts.Reply.loadKeys_extends loaded frames.symm draws nsm
  · rintro ⟨reqSize,repSize,req,rep⟩ wrap
    refine ⟨⟨reqSize,repSize,?_,?_⟩,?_⟩
    · apply Receive.bytesAt_of_gateByte_eq req (by omega)
      exact fun j len => fixed _ (.inl (by omega))
    · apply Receive.bytesAt_of_gateByte_eq rep (by omega)
      exact fun j len => fixed _ (.inl (by omega))
    · apply Receive.bytesAt_of_gateByte_eq wrap (by omega)
      exact fun j len => fixed _ (.inr (.inl (by omega)))

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
