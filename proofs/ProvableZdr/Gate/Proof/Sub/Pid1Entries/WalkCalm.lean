import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkDef
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Fresh
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.ReceiveEndSilent

/-! # The read-section walk: transport across an edge

Facts of the walk that move across one edge of the history without looking at the instruction:

* `Calm h e`: the edge emits nothing, keeps the monitor's session and file bytes, the static
  bytes and the model file, and starts no child. It extends `Since` and `Trail`. An idle edge is
  calm (`Idle.calm`), and so is a selected PID-1 instruction that keeps the static bytes and the
  model file (`Calm.run`, `Calm.run_ext`).
* `Same h h' s u`: `(h', u)` has the monitor's session and PID 1's memory of `(h, s)`. Each fact
  of a clause moves along it, also to another context that agrees on the registers the fact
  reads (`HeaderPending.keep` .. `Done.keep`), and so does every clause at the same context
  (`Clause.same`, `Vis.calm`).
* `enterSite_none_of_quiet`: no PC of the read section but the record point and the two arm
  entries opens a site. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire

/-! ### Calm edges -/

/-- What an edge of the walk leaves alone. -/
structure Calm (h : List Edge) (e : Edge) : Prop where
  quiet : e.events.filterMap installed.vsock.output = []
  session : (monAt installed (h ++ [e])).session = (monAt installed h).session
  fileBytes : (monAt installed (h ++ [e])).fileBytes = (monAt installed h).fileBytes
  static : ∀ a, Static a → Control.gateByte e.after a = Control.gateByte e.before a
  files : ∀ off, Receive.ModelFileReady e.before off → Receive.ModelFileReady e.after off
  child : outstandingChild h = none → outstandingChild (h ++ [e]) = none
  fresh : FreshActive (monAt installed h) → FreshActive (monAt installed (h ++ [e]))
  reads : Contracts.Reply.readsOf installed (h ++ [e]) = Contracts.Reply.readsOf installed h

theorem Idle.calm {h : List Edge} {e : Edge} (idle : Idle h e) (noCall : e.call = none) :
    Calm h e :=
  ⟨idle.quiet, idle.session, idle.fileBytes, fun a _ => idle.bytes a, idle.files,
    fun _ => idle.child, FreshActive.snoc_quiet idle.monitor, reads_snoc_nocall noCall⟩

/-- A `.run` edge records no call. -/
theorem run_call_none (s u : KernelState) (i : StepInputs) (es : List Event) :
    (Edge.mk s (.run i) u es).call = none := by
  simp [Edge.call]

/-- A selected PID-1 instruction that keeps the static bytes and the model file is calm. -/
theorem Calm.run {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    (mi : MachineInv s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (static : ∀ a, Static a → Control.gateByte u a = Control.gateByte s a)
    (files : ∀ off, Receive.ModelFileReady s off → Receive.ModelFileReady u off) :
    Calm h ⟨s, .run i, u, es⟩ := by
  obtain ⟨nil, nsm⟩ := ReceiveEndSilent.pid1_run_silent mi active.1 step
  subst nil
  have noCall := run_call_none s u i []
  obtain ⟨session, fileBytes⟩ := Receive.monAt_snoc_silent (h := h) noCall rfl
    (Receive.nsm_silent_of_eq (e := ⟨s, .run i, u, []⟩) nsm)
  refine ⟨rfl, session, fileBytes, static, files, fun none => ?_,
    FreshActive.snoc_quiet (monAt_snoc_quiet noCall rfl
      (Receive.nsm_silent_of_eq (e := ⟨s, .run i, u, []⟩) nsm)), reads_snoc_nocall noCall⟩
  rw [outstandingChild_snoc, none]
  simp [childAfter, noCall]

/-- PID 1's memory is read from the kernel data alone. -/
theorem gateByte_of_ext {s u : KernelState} (ext : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte
  rw [ext]

/-- A selected PID-1 instruction that leaves the kernel data alone is calm. -/
theorem Calm.run_ext {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    (mi : MachineInv s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (ext : u.external = s.external) :
    Calm h ⟨s, .run i, u, es⟩ :=
  Calm.run mi active step (fun a _ => gateByte_of_ext ext a)
    (fun _ ready => Receive.ModelFileReady.of_ext ext ready)

theorem Since.calm {h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {h : List Edge} {e : Edge}
    (since : Since h0 s0 w0 h e.before) (calm : Calm h e) :
    Since h0 s0 w0 (h ++ [e]) e.after := by
  refine ⟨since.inv0, since.sel0, since.pc0, ?_, ?_, ?_, ?_, calm.fresh since.fresh⟩
  · obtain ⟨rest, split, silent⟩ := since.tail
    refine ⟨rest ++ [e], by rw [split, List.append_assoc], ?_⟩
    intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact silent x old
    · obtain rfl := List.mem_singleton.mp new
      exact calm.quiet
  · intro a st
    exact (calm.static a st).trans (since.static a st)
  · intro off ready
    exact calm.files off (since.files off ready)
  · exact calm.fileBytes.trans since.fileBytes

theorem Trail.calm {h0 : List Edge} {s0 : KernelState} {w0 : Cursor} {h : List Edge} {e : Edge}
    (trail : Trail h0 s0 w0 h e.before) (calm : Calm h e)
    (site : siteAt (h ++ [e]) e.after = .readFrame) : Trail h0 s0 w0 (h ++ [e]) e.after :=
  ⟨trail.since.calm calm, site, calm.child trail.noChild, trail.fresh⟩

/-! ### Sites -/

/-- No site opens at `n`. -/
def quietPC (n : Nat) : Bool :=
  !ReleasePC.failHeaders.contains n &&
    ![ReleasePC.readFrame, ReleasePC.attest, ReleasePC.document, ReleasePC.load, ReleasePC.weights,
      ReleasePC.ready, ReleasePC.readyAES, ReleasePC.requestOrEnd, ReleasePC.launch,
      ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock, ReleasePC.replySeal, ReleasePC.replyAES,
      ReleasePC.launchReturn, ReleasePC.cleanup, ReleasePC.overflowCleanup].contains n

theorem enterSite_none_of_quiet {u : KernelState} (quiet : quietPC u.RIP.toNat = true) :
    enterSite u = none := by
  unfold enterSite
  split
  · rfl
  · split
    · rename_i fail
      have hit := List.contains_iff_mem.mpr fail
      unfold quietPC at quiet
      rw [hit] at quiet
      exact absurd quiet (by simp)
    · split <;> first | rfl | (rename_i pc; simp [quietPC, pc] at quiet)

/-- The PCs of the read section at which PID 1 stays in the read site: all but the four arm
entries, and the read wrapper. -/
def insidePCs : List Nat :=
  (walkPCs.filter fun n => n != 0x400fb8 && n != 0x400da8 && n != 0x400e89 && n != 0x400d32) ++
    wrapperPCs

theorem inside_quiet : insidePCs.all quietPC = true := by decide

theorem enterSite_none_of_inside {u : KernelState} (pc : u.RIP.toNat ∈ insidePCs) :
    enterSite u = none :=
  enterSite_none_of_quiet (List.all_eq_true.mp inside_quiet _ pc)

/-- An unselected PID 1 opens no site. -/
theorem enterSite_none_of_unselected {u : KernelState} (off : ¬ Control.selected u) :
    enterSite u = none := by
  cases entered : enterSite u with
  | none => rfl
  | some x => exact (off (selected_of_enterSite' entered)).elim
where
  selected_of_enterSite' {u : KernelState} {x : Site} (entered : enterSite u = some x) :
      Control.selected u := by
    by_cases cur : u.external.current = some pid1
    · by_cases usr : (u.external.task? pid1).any (fun t => t.phase.isUser) = true
      · exact ⟨cur, usr⟩
      · simp [enterSite, cur, usr] at entered
    · simp [enterSite, cur] at entered

theorem siteAt_snoc_none {h : List Edge} {e : Edge} (clear : enterSite e.after = none) :
    siteAt (h ++ [e]) e.after = siteAt h e.before := by
  simp [siteAt, List.foldl_append, clear]

/-! ### The same session and memory -/

/-- `(h', u)` has the monitor's session, the bytes read from the session socket and PID 1's
memory of `(h, s)`. -/
structure Same (h h' : List Edge) (s u : KernelState) : Prop where
  session : (monAt installed h').session = (monAt installed h).session
  bytes : ∀ a, Control.gateByte u a = Control.gateByte s a
  reads : Contracts.Reply.readsOf installed h' = Contracts.Reply.readsOf installed h

theorem Idle.same {h : List Edge} {e : Edge} (idle : Idle h e) (noCall : e.call = none) :
    Same h (h ++ [e]) e.before e.after :=
  ⟨idle.session, idle.bytes, reads_snoc_nocall noCall⟩

section Same
variable {h h' : List Edge} {s u : KernelState} {h0 : List Edge}

theorem Same.fed (sm : Same h h' s u) {A : ByteArray} (fed : Fed h0 h A) : Fed h0 h' A :=
  ⟨sm.session.trans fed.1, sm.reads.trans fed.2⟩

theorem Same.buffered (sm : Same h h' s u) {A : ByteArray} (buf : Buffered h0 h A) :
    Buffered h0 h' A :=
  ⟨sm.session.trans buf.1, sm.reads.trans buf.2⟩

theorem Same.bytesAt (sm : Same h h' s u) {a : Nat} {bs : ByteArray} (pos : 0 < bs.size)
    (old : bytesAt s a bs) : bytesAt u a bs :=
  Receive.bytesAt_of_gateByte_eq old pos fun _ _ => sm.bytes _

theorem Same.gateByte (sm : Same h h' s u) {a : Nat} {v : UInt8}
    (old : Control.gateByte s a = some v) : Control.gateByte u a = some v :=
  (sm.bytes a).trans old

end Same

theorem toNat_pos_of_toInt_pos {x : BitVec 64} (pos : 0 < x.toInt) : 0 < x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond] at pos
  split at pos <;> omega

/-- A WEIGHTS or LOAD frame the monitor accepts has a body. -/
theorem lengthOk_pos {p : Phase} {t : UInt8} {n : Nat} (kind : Arr t)
    (ok : lengthOk p t n = true) : 0 < n := by
  unfold Arr at kind
  unfold lengthOk at ok
  split at ok <;> (try split at ok) <;>
    simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at ok
  all_goals first
    | omega
    | exact absurd kind (by decide)

theorem word_pos {hdr : ByteArray} (size : hdr.size = 8) : 0 < (hdr.extract 4 8).size := by
  rw [ByteArray.size_extract, size]
  decide

section Keep
variable {h h' : List Edge} {s u : KernelState} {h0 : List Edge} {ctx ctx' : Ctx}

theorem HeaderPending.keep (old : HeaderPending h0 h ctx) (sm : Same h h' s u)
    (r13 : ctx'.get .r13 = ctx.get .r13) : HeaderPending h0 h' ctx' := by
  obtain ⟨A, buf, short, count⟩ := old
  exact ⟨A, sm.buffered buf, short, by rw [r13]; exact count⟩

theorem HeaderRet.keep (old : HeaderRet h0 h s ctx) (sm : Same h h' s u)
    (rax : ctx'.get .rax = ctx.get .rax) (r13 : ctx'.get .r13 = ctx.get .r13) :
    HeaderRet h0 h' u ctx' := by
  obtain ⟨A, short, count, retry, got⟩ := old
  refine ⟨A, short, by rw [r13]; exact count, fun eintr => ⟨sm.buffered (retry (rax ▸ eintr)).1,
    fun pos => sm.bytesAt pos ((retry (rax ▸ eintr)).2 pos)⟩, fun pos => ?_⟩
  rw [rax] at pos ⊢
  obtain ⟨bs, size, fed, mem⟩ := got pos
  refine ⟨bs, size, sm.fed fed, sm.bytesAt ?_ mem⟩
  have := toNat_pos_of_toInt_pos pos
  rw [ByteArray.size_append]
  omega

theorem WPhase.keep (old : WPhase h0 s) (sm : Same h h' s u) : WPhase h0 u := by
  obtain ⟨kw, keys, j, phase, small, at_⟩ := old
  exact ⟨kw, keys, j, phase, small,
    sm.bytesAt (by rw [Receive.littleBytes4_size]; decide) at_⟩

theorem Header.keep {hdr : ByteArray} (old : Header h0 h s hdr) (sm : Same h h' s u) :
    Header h0 h' u hdr :=
  ⟨old.size, sm.fed old.fed, sm.bytesAt (by rw [old.size]; decide) old.buffer⟩

theorem GoodHeader.keep {hdr : ByteArray} (old : GoodHeader h0 h s hdr) (sm : Same h h' s u) :
    GoodHeader h0 h' u hdr := ⟨old.toHeader.keep sm, old.magic⟩

theorem Parsed.keep {hdr : ByteArray} (old : Parsed h0 h s ctx hdr) (sm : Same h h' s u)
    (r14 : ctx'.get .r14 = ctx.get .r14) (r12 : ctx'.get .r12 = ctx.get .r12) :
    Parsed h0 h' u ctx' hdr :=
  ⟨old.size, sm.fed old.fed, sm.bytesAt (word_pos old.size) old.word, by rw [r14]; exact old.r14,
    by rw [r12]; exact old.r12, old.magic⟩

theorem BodyPending.keep (old : BodyPending h0 h ctx) (sm : Same h h' s u)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14)
    (r15 : ctx'.get .r15 = ctx.get .r15) : BodyPending h0 h' ctx' := by
  obtain ⟨t, n, copied, buf, ok, small, short, k, len, count⟩ := old
  exact ⟨t, n, copied, sm.buffered buf, ok, small, short, by rw [r12]; exact k,
    by rw [r14]; exact len, by rw [r15]; exact count⟩

theorem BodyRet.keep (old : BodyRet h0 h s ctx) (sm : Same h h' s u)
    (rax : ctx'.get .rax = ctx.get .rax) (r12 : ctx'.get .r12 = ctx.get .r12)
    (r14 : ctx'.get .r14 = ctx.get .r14) (r15 : ctx'.get .r15 = ctx.get .r15) :
    BodyRet h0 h' u ctx' := by
  obtain ⟨t, n, copied, ok, small, short, k, len, count, retry, got⟩ := old
  refine ⟨t, n, copied, ok, small, short, by rw [r12]; exact k, by rw [r14]; exact len,
    by rw [r15]; exact count, fun eintr => ⟨sm.buffered (retry (rax ▸ eintr)).1,
      fun pos => sm.bytesAt pos ((retry (rax ▸ eintr)).2 pos)⟩, fun pos => ?_⟩
  rw [rax] at pos ⊢
  obtain ⟨bs, size, fed, mem⟩ := got pos
  refine ⟨bs, size, sm.fed fed, sm.bytesAt ?_ mem⟩
  have := toNat_pos_of_toInt_pos pos
  rw [ByteArray.size_append]
  omega

theorem BodyGot.keep (old : BodyGot h0 h s ctx) (sm : Same h h' s u)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14)
    (r15 : ctx'.get .r15 = ctx.get .r15) : BodyGot h0 h' u ctx' := by
  obtain ⟨t, n, data, ok, small, pos, k, len, count, fed, mem⟩ := old
  exact ⟨t, n, data, ok, small, pos, by rw [r12]; exact k, by rw [r14]; exact len,
    by rw [r15]; exact count, sm.fed fed, sm.bytesAt pos mem⟩

theorem Done.keep (old : Done h0 h s ctx) (sm : Same h h' s u)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14) :
    Done h0 h' u ctx' := by
  obtain ⟨t, k, ⟨tag, n, ok, len⟩, frame⟩ := old
  refine ⟨t, by rw [r12]; exact k, ⟨tag, n, ok, by rw [r14]; exact len⟩, fun kind => ?_⟩
  obtain ⟨body, okB, fed, mem, lenB⟩ := frame kind
  exact ⟨body, okB, sm.fed fed, sm.bytesAt (lengthOk_pos kind okB) mem, by rw [r14]; exact lenB⟩

theorem DoneRead.keep (old : DoneRead h0 h s ctx) (sm : Same h h' s u)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14) :
    DoneRead h0 h' u ctx' := by
  refine ⟨old.done.keep sm r12 r14, ?_⟩
  cases old.input with
  | header hdr sz zero fed kind len canonical ok =>
    exact .header hdr sz zero (sm.fed fed) (r12.trans kind) (r14.trans len) canonical ok
  | body t data ok fits fed kind len => exact .body t data ok fits (sm.fed fed) (r12.trans kind) (r14.trans len)

end Keep

/-! ### Clauses at the same context -/

theorem Clause.same {loc : Loc} {h0 h h' : List Edge} {s u : KernelState} {ctx : Ctx}
    (old : Clause loc h0 h s ctx) (sm : Same h h' s u) : Clause loc h0 h' u ctx := by
  cases loc <;> simp only [Clause] at old ⊢
  case setup => exact sm.buffered old
  case hdrPend => exact old.keep sm rfl
  case hdrRet => exact old.keep sm rfl rfl
  case hdrEintr => exact ⟨old.1.keep sm rfl rfl, old.2⟩
  case hdrSign => exact ⟨old.1.keep sm rfl rfl, old.2⟩
  case hdrCmp => exact ⟨old.1.keep sm rfl rfl, old.2⟩
  case hdrBound => exact ⟨old.1.keep sm rfl rfl, old.2⟩
  case hdrAdd => exact ⟨old.1.keep sm rfl rfl, old.2⟩
  case hdrNext =>
    obtain ⟨A, pos, count, fed, mem, flag⟩ := old
    exact ⟨A, pos, count, sm.fed fed, sm.bytesAt pos mem, flag⟩
  case magic stage =>
    obtain ⟨hdr, hd, check⟩ := old
    exact ⟨hdr, hd.keep sm, check⟩
  case header =>
    obtain ⟨hdr, hd⟩ := old
    exact ⟨hdr, hd.keep sm⟩
  case lenWord =>
    obtain ⟨hdr, hd, reg⟩ := old
    exact ⟨hdr, hd.keep sm, reg⟩
  case lenStored =>
    obtain ⟨hdr, hd, word, reg⟩ := old
    exact ⟨hdr, hd.keep sm, sm.bytesAt (word_pos hd.size) word, reg⟩
  case lenSwap =>
    obtain ⟨hdr, hd, word, reg⟩ := old
    exact ⟨hdr, hd.keep sm, sm.bytesAt (word_pos hd.size) word, reg⟩
  case lenDone =>
    obtain ⟨hdr, hd, word, reg⟩ := old
    exact ⟨hdr, hd.keep sm, sm.bytesAt (word_pos hd.size) word, reg⟩
  case parsed =>
    obtain ⟨hdr, pr⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl⟩
  case opIndex =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case tagIndex =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case other =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case wA =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case wRegs =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case wPick =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case lenJe =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case lenJne =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case checked =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case zeroJe =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case kind t =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case wState =>
    obtain ⟨hdr, pr, kind, other, weights⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, kind, other, fun nt => (weights nt).keep sm⟩
  case wCount =>
    obtain ⟨hdr, pr, kind, weights⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, kind, weights.keep sm⟩
  case wCmp =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case wOther =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case wOtherJe =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case lenJb =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case bodySetup =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case bodyBase =>
    obtain ⟨hdr, pr, rest⟩ := old
    exact ⟨hdr, pr.keep sm rfl rfl, rest⟩
  case bodyTop =>
    rcases old with ⟨A, fed, rest⟩ | pend
    · exact .inl ⟨A, sm.fed fed, rest⟩
    · exact .inr (pend.keep sm rfl rfl rfl)
  case bodyPend => exact old.keep sm rfl rfl rfl
  case bodyRet => exact old.keep sm rfl rfl rfl rfl
  case bodyEintr => exact ⟨old.1.keep sm rfl rfl rfl rfl, old.2⟩
  case bodySign => exact ⟨old.1.keep sm rfl rfl rfl rfl, old.2⟩
  case bodyCmp => exact ⟨old.1.keep sm rfl rfl rfl rfl, old.2⟩
  case bodyBound => exact ⟨old.1.keep sm rfl rfl rfl rfl, old.2⟩
  case bodyAdd => exact ⟨old.1.keep sm rfl rfl rfl rfl, old.2⟩
  case bodyNext => exact ⟨old.1.keep sm rfl rfl rfl, old.2⟩
  case done => exact old.keep sm rfl rfl
  case state =>
    obtain ⟨dn, b, byte, reg⟩ := old
    exact ⟨dn.keep sm rfl rfl, b, sm.gateByte byte, reg⟩
  case stateJa =>
    obtain ⟨done, b, byte, reg, test⟩ := old
    exact ⟨done.keep sm rfl rfl, b, sm.gateByte byte, reg, test⟩
  case loadArm => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2⟩
  case loadJne => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2.1, old.2.2⟩
  case weightsArm => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2⟩
  case weightsJne => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2.1, old.2.2⟩
  case reqArm => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2⟩
  case reqMov => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2.1, old.2.2⟩
  case reqOr => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2.1, old.2.2⟩
  case reqJne => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2.1, old.2.2⟩
  case attestArm => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2⟩
  case attestJne => exact ⟨old.1.keep sm rfl rfl, sm.gateByte old.2.1, old.2.2⟩

theorem ArrivalAt.calm {tag state : UInt8} {h : List Edge} {e : Edge} {ctx : Ctx}
    (old : ArrivalAt tag state h e.before ctx) (kind : Arr tag) (calm : Calm h e)
    (sm : Same h (h ++ [e]) e.before e.after) : ArrivalAt tag state (h ++ [e]) e.after ctx := by
  obtain ⟨h0, s0, w0, body, since, ok, fed, mem, len, byte⟩ := old
  exact ⟨h0, s0, w0, body, since.calm calm, ok, sm.fed fed, sm.bytesAt (lengthOk_pos kind ok) mem,
    len, sm.gateByte byte⟩

theorem lookup_load : locTable.lookup 0x400fb8 = some .load := by decide

theorem lookup_weights : locTable.lookup 0x400da8 = some .weights := by decide

theorem lookup_request : locTable.lookup 0x400e89 = some .request := by decide

theorem lookup_attest : locTable.lookup 0x400d32 = some .attest := by decide

/-- The fact at a visible context moves across a calm edge that keeps PID 1's memory; away from
the four arm entries the target must open no site. -/
theorem Vis.calm {pc : Nat} {h : List Edge} {e : Edge} {ctx : Ctx} (old : Vis pc h e.before ctx)
    (calm : Calm h e) (sm : Same h (h ++ [e]) e.before e.after)
    (clear : pc ≠ 0x400fb8 → pc ≠ 0x400da8 → pc ≠ 0x400e89 → pc ≠ 0x400d32 →
      enterSite e.after = none) :
    Vis pc (h ++ [e]) e.after ctx := by
  unfold Vis at old ⊢
  cases look : locTable.lookup pc with
  | none => trivial
  | some loc =>
    rw [look] at old
    by_cases l : loc = .load
    · subst l
      exact ⟨old.1.calm (.inr (.inr (.inl rfl))) calm sm, calm.child old.2⟩
    by_cases wt : loc = .weights
    · subst wt
      exact ⟨old.1.calm (.inr (.inl rfl)) calm sm, calm.child old.2⟩
    by_cases rq : loc = .request
    · subst rq
      obtain ⟨⟨t, req, r12, arr⟩, nc⟩ := old
      exact ⟨⟨t, req, r12, arr.calm (Arr.of_req req) calm sm⟩, calm.child nc⟩
    by_cases at_ : loc = .attest
    · subst at_
      exact ⟨old.1.calm Arr.attest calm sm, calm.child old.2⟩
    have notLoad : pc ≠ 0x400fb8 := by
      rintro rfl
      rw [lookup_load] at look
      exact l (Option.some.inj look).symm
    have notWeights : pc ≠ 0x400da8 := by
      rintro rfl
      rw [lookup_weights] at look
      exact wt (Option.some.inj look).symm
    have notReq : pc ≠ 0x400e89 := by
      rintro rfl
      rw [lookup_request] at look
      exact rq (Option.some.inj look).symm
    have notAtt : pc ≠ 0x400d32 := by
      rintro rfl
      rw [lookup_attest] at look
      exact at_ (Option.some.inj look).symm
    have site := clear notLoad notWeights notReq notAtt
    cases loc <;> first
      | exact (l rfl).elim
      | exact (wt rfl).elim
      | exact (rq rfl).elim
      | exact (at_ rfl).elim
      | (obtain ⟨h0, s0, w0, trail, clause⟩ := old
         exact ⟨h0, s0, w0, trail.calm calm ((siteAt_snoc_none site).trans trail.site),
           clause.same sm⟩)

end ProvableZdr.Gate.Proof.Pid1Entries
