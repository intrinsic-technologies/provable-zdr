import ProvableZdr.Gate.Proof.Crypto.Setup
import ProvableZdr.Gate.Proof.Crypto.Messages
import ProvableZdr.Gate.Proof.Crypto.AtCall
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Cut.Start
import ProvableZdr.Gate.Contracts.CallSetup.SetupLabeledExtract
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadExtractWords
import ProvableZdr.Gate.Proof.Sub.CryptoLate.ExpandR15
import ProvableZdr.Gate.Contracts.CallSetup.SetupLabeledExpand
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Contracts.CallSetup.Sec1Tag
import ProvableZdr.Gate.Contracts.CallSetup.LoadDispatchCensus
import ProvableZdr.Gate.Contracts.CallSetup.OpenFrames
import ProvableZdr.Gate.Contracts.CallSetup.ReadySessionMachine
import ProvableZdr.Gate.Contracts.CallSetup.SetupGcmSeal
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSaved
import ProvableZdr.Gate.Proof.Sub.CryptoLate.LateSetupOn
import ProvableZdr.Gate.Census.Prov.RootStack
import ProvableZdr.Gate.Census.Prov.RootCheck
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry

/-! # Wrapper setups at the source of one step

`Crypto.LateCalls` (`LateCallProofs`) proves `AtCall op` for the seven late wrappers after the
history induction: it instantiates the setup chains with `reached_machineInv` and
`Coverage.gateTransferCoverage_local`, which are projections of that induction
(`Invariant.sourceFacts`). A step lemma inside the induction, such as
`Machine.Quiet.Uncovered.FreshCall`, cannot import it (`tools/gate/closure.py`).

This module states what such a step needs and stays outside `HistoryInduction`:
* `LateCalls.XAt (inv) (src) : SetupAt Xop h`, one per late wrapper: the caller obligations at
  the history `h`, from the source's `Invariant` and its carried `SourceFacts` (the induction
  hypothesis), not from `reached_machineInv`;
* `SetupFrom op h s`: `SetupAt op h` at the CALL edges that leave `s` (`SetupAt.toFrom`), and
  `LateCalls.setupFrom` for every wrapper;
* `invocationFrom`: `AtCall.invocation` from `SetupFrom` and the wrapper's `Contract`.

`secretKey` comes from the closure-clean `Crypto.secretKeyFromBytesAtCall`, `labeledExtractAt`
from `callSetup_labeledExtract_at_of_callers` and `ParentWire.Create.extract_source`.
`labeledExpandAt`, `gcmOpenAt`, `gcmSealAt` and `sec1DecodeAt` are closed
through the history-local `_on`/`_when` forms of their chains, which take `PriorTransfers h`
(`SourceFacts.extra.transfers`), the machine invariants of the earlier states and
`Census.FramesAt h` (both from `SourceFacts.past`), bundled as `HistFacts` /
`CallSetup.PastMachine`. The REP seal walk starts at an earlier state, whose source facts
`prefix_source` takes from `SourceFacts.past`. `publicKeyAt` and `ecdhAt` run the
agreement and public chains on the prefixes of the history (`PrefixOf`), with the site facts at
earlier states from `prefix_source`, and the LOAD entry key at those states
(`LoadEntryKeySrc`) from `Pid1Entries.loadEntryKey_of_src`. -/

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude

local instance : Machine.Bindings := Platform.Profile.bindings 0

/-- `SetupAt op h` at the CALL edges that leave `s`. -/
def SetupFrom {α} (op : Operation α) (h : List Edge) (s : KernelState) : Prop :=
  ∀ {e : Edge} {ret w}, e.before = s → Reached installed h e.before →
    Invariant installed h e.before w → e.before.RIP.toNat ∈ op.sites → CryptoCall op.image e ret →
    e.after.RIP.toNat = op.entry →
    op.callerLayout e ∧ (∃ args, op.observed e.after args) ∧
      ∀ args, op.observed e.after args → ∃ (r : Machine.RamState) (v : EntryView e.after r),
        MachineReady r ∧ op.valid r args ∧ Footprint v op.image

theorem SetupAt.toFrom {α} {op : Operation α} {h : List Edge} (setup : SetupAt op h)
    (s : KernelState) : SetupFrom op h s :=
  fun _ reached inv source site pc => setup reached inv source site pc

/-- `AtCall.invocation` from the setup at the source and the wrapper's contract. -/
theorem invocationFrom (wrapper : CryptoBridge.Wrapper) {h : List Edge} {e : Edge} {ret w}
    (setup : SetupFrom (operation wrapper).2 h e.before) (contract : Contract (operation wrapper).2)
    (reached : Reached installed h e.before) (inv : Invariant installed h e.before w)
    (source : e.before.RIP.toNat ∈ (operation wrapper).2.sites)
    (site : CryptoCall (operation wrapper).2.image e ret)
    (pc : e.after.RIP.toNat = (operation wrapper).2.entry)
    (image : ImageCertificate (operation wrapper).2.image) :
    Nonempty (CertifiedInvocation (operation wrapper).2.image e ret) := by
  have caller := setup rfl reached inv source site pc
  obtain ⟨args, seen⟩ := caller.2.1
  obtain ⟨r, v, ready, valid, footprint⟩ := caller.2.2 args seen
  obtain ⟨fuel, f, run⟩ := contract.1 r args ready valid
  obtain ⟨c, _⟩ := image.onRam wrapper args r v rfl reached inv.endpoint site pc caller.1 seen ready
    valid footprint run
  exact ⟨c⟩

/-- The wrapper contracts (no history facts). -/
theorem contractOf : ∀ wrapper : CryptoBridge.Wrapper, Contract (operation wrapper).2
  | .secretKey => secretKeyFromBytesAtCall.2
  | .publicKey => publicKey
  | .sec1 => sec1Decode
  | .ecdh => ecdh
  | .extract => labeledExtract
  | .expand => labeledExpand
  | .openGcm => gcmOpen
  | .sealGcm => gcmSeal

namespace LateCalls
open CallSetup

private theorem last_state {h s} (r : Reached installed h s) (nonempty : h ≠ []) :
    h.getLast?.map Edge.after = some s := by
  cases r with
  | boot => exact (nonempty rfl).elim
  | snoc => simp

/-- A state `h` reaches at a wrapper call site has the source facts of `h`'s endpoint: a nonempty
history has one endpoint, and the boot state is at the ELF entry `0x400000`. -/
theorem site_source {h s w t v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : Invariant installed h t v) {sites : List Nat} (site : t.RIP.toNat ∈ sites)
    (outside : 0x400000 ∉ sites) : SourceFacts h t := by
  by_cases empty : h = []
  · subst h
    obtain ⟨_, _, loaded⟩ := Cut.reached_nil other.reached
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    rw [entry] at site
    exact (outside site).elim
  have eq := Option.some.inj
    ((last_state inv.reached empty).symm.trans (last_state other.reached empty))
  exact eq ▸ src

/-- `site_source` at any prefix of the history: an endpoint of a prefix away from the ELF entry has
the source facts the archive holds for the next edge's source (or `src` itself at the end). -/
theorem prefix_source {H s w} (inv : Invariant installed H s w) (src : SourceFacts H s)
    {h rest : List Edge} {t v} (split : H = h ++ rest) (other : Invariant installed h t v)
    (away : t.RIP.toNat ≠ 0x400000) : SourceFacts h t := by
  have nonempty : h ≠ [] := by
    rintro rfl
    obtain ⟨_, _, loaded⟩ := Cut.reached_nil other.reached
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    revert away
    rw [entry]
    decide
  cases rest with
  | nil =>
    rw [List.append_nil] at split
    subst split
    exact site_source inv src other (sites := [t.RIP.toNat]) (List.mem_singleton_self _)
      (fun m => away (List.mem_singleton.mp m).symm)
  | cons x tail =>
    obtain ⟨⟨mi, extra⟩, _⟩ := src.past split
    obtain ⟨c, before⟩ := inv.prefix h.length x (by simp [split])
    have prior : Invariant installed h x.before c := by rw [split] at before; simpa using before
    have same := Option.some.inj ((last_state prior.reached nonempty).symm.trans
      (last_state other.reached nonempty))
    subst same
    refine ⟨mi, extra, ?_⟩
    intro pre y tl cut
    exact src.past (pre := pre) (x := y) (tail := tl ++ x :: tail) (by rw [split, cut]; simp)

private theorem past_prefix {h g rest : List Edge} (pm : PastMachine h) (eq : h = g ++ rest) :
    PastMachine g := by
  subst eq
  exact PastMachine.trunc pm

/-- The four labeled-extract setup sites (`extract_setup_at_source`). -/
theorem labeledExtractAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt extractOp h := by
  apply callSetup_labeledExtract_at_of_callers
  intro t v other sel site
  have at_t := site_source inv src other site (by decide)
  obtain ⟨k, pc⟩ : ∃ k : ExtractSite, t.RIP.toNat = k.pc := by
    simp only [extractOp, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with p | p | p | p
    · exact ⟨.eae, p⟩
    · exact ⟨.pskId, p⟩
    · exact ⟨.infoHash, p⟩
    · exact ⟨.secret, p⟩
  exact ⟨k, pc, QuietRest.ParentWire.Create.extract_source k other at_t sel pc⟩

/-- What the late setup chains read at the earlier states of a history: its classified edges,
the machine invariant at each earlier source, and the frames at its earlier gate RETs. -/
def HistFacts (h : List Edge) : Prop :=
  PriorTransfers h ∧ (∀ x ∈ h, MachineInv x.before) ∧ Census.FramesAt h

theorem HistFacts.trunc {a b : List Edge} (q : HistFacts (a ++ b)) : HistFacts a :=
  ⟨PriorTransfers.prefix q.1, fun x mem => q.2.1 x (List.mem_append_left b mem),
    CallSetup.FramesAt.prefix q.2.2⟩

theorem HistFacts.machine {h : List Edge} {e : Edge} (q : HistFacts (h ++ [e])) : MachineInv e.before :=
  q.2.1 e (List.mem_append_right h (List.mem_singleton_self e))

theorem HistFacts.switchBound {h s w} (q : HistFacts h) (inv : Invariant installed h s w)
    (active : Control.selected s) (j : GateJumpTable) (pc : s.RIP = j.pc) :
    (j.index s).toNat < j.count :=
  Census.switch_bound_of_prior_local Receive.pid1VisibleKept_closed q.2.1 q.1 inv active j pc

theorem pid1Handlers : Census.Pid1HandlerPremises :=
  ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept, Pid1Phase.start_kept,
    Pid1Phase.resume_kept⟩

/-- The source's carried facts give `HistFacts` of its history: the classified edges are
carried, and the archive holds `MachineInv`, the live frames and the stack alignment at each
earlier source. -/
theorem histFacts {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : HistFacts h := by
  refine ⟨src.extra.transfers, ?_, ?_⟩
  · intro x mem
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    exact (src.past split).1.1
  · rintro pre e tail split active ⟨lo, hi, opcode⟩
    obtain ⟨v, before⟩ := inv.prefix pre.length e (by simp [split])
    have prior : Invariant installed pre e.before v := by rw [split] at before; simpa using before
    obtain ⟨⟨_, extra⟩, _⟩ := src.past split
    obtain ⟨f, older, stack, top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
      ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS prior active lo hi opcode
    exact ⟨f, older, stack, top, extra.liveFrames f (stack ▸ List.mem_cons_self)⟩

/-- The six labeled-expand setup sites: the prefix and descriptors on this history's classified
edges, the seven saved pointers from their register regions (`expand_saved_pointers_on`) at
the earlier states, and DF from the machine invariant at the call. -/
theorem labeledExpandAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt expandOp h := by
  have q := histFacts inv src
  apply callSetup_labeledExpand_at_of_callers
  apply expand_callers_of_saved_pointers_on q.1
  · intro pre x post c split prior sel
    have qp : HistFacts pre := by
      rw [split] at q
      exact HistFacts.trunc q
    exact Sub.CryptoLate.expand_saved_pointers_on HistFacts (fun q => HistFacts.trunc q)
      (fun q _ => HistFacts.machine q) (fun q inv => HistFacts.switchBound q inv) pid1Handlers
      (fun q _ => q.2.2) qp prior sel
  · intro k t v other sel pc
    have at_t := site_source inv src other (sites := [k.callPC.toNat])
      (List.mem_singleton.mpr (congrArg BitVec.toNat pc)) (by cases k <;> decide)
    exact at_t.machine.pid1Ctx.df sel

/-- The GCM-open setup sites (REQ/END record, WEIGHTS, LOAD), at the source: `openSetup_on` with
this history's transfers, earlier machine invariants and return frames (`histFacts`), and the
direction flag at the call site from that site's machine invariant. -/
theorem gcmOpenAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt openOp h := by
  have q := histFacts inv src
  have pm : PastMachine h := ⟨q.1, q.2.1⟩
  exact @openSetup_on pid1Handlers h pm q.2.2
    (fun other sel site => (site_source inv src other site (by decide)).machine.pid1Ctx.df sel)

/-- The GCM-seal setup sites, at the source. READY: `ready_seal_pointers_when` and
`ready_call_constants_on` on `PastMachine h`. REP: the reply walk from 0x403aaa with `Q g := g` is a
prefix of `h`; its two source registers come from the source facts at that earlier state
(`prefix_source`: the `Pid1Table` clause of `pid1Frames` and `KfSigkill.SealRestore.header`). -/
theorem gcmSealAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt sealOp h := by
  have q := histFacts inv src
  have pm : PastMachine h := ⟨q.1, q.2.1⟩
  have df {t v} (other : Invariant installed h t v) (sel : Control.selected t) {pc : BitVec 64}
      (atPC : t.RIP = pc) (outside : pc.toNat ≠ 0x400000) : t.RFLAGS.DF = 0 :=
    (site_source inv src other (sites := [pc.toNat]) (List.mem_singleton.mpr (congrArg BitVec.toNat atPC))
      (fun m => outside (List.mem_singleton.mp m).symm)).machine.pid1Ctx.df sel
  apply callSetup_gcmSeal_at
  · intro t v other sel pc
    obtain ⟨key, out⟩ := ready_seal_pointers_when PastMachine (fun q => PastMachine.trunc q) (fun q _ => q.1)
      (fun q prior active at0 => readySession_on q prior active at0) pm other sel pc
    obtain ⟨nonce, aad, n, _⟩ := ready_call_constants_on pm.1 other sel pc
    exact ⟨key, nonce, aad, n, out, df other sel pc (by decide)⟩
  · intro t v other sel pc
    obtain ⟨key, aad, len, out⟩ := Sub.SealSite.replySealRegisters_when (fun g => ∃ rest, h = g ++ rest)
      (fun {g e} ⟨rest, eq⟩ => ⟨e :: rest, eq.trans (by simp)⟩)
      (fun {g _ _} ⟨rest, eq⟩ iv => by
        have pg := past_prefix pm eq
        exact Sub.SealSite.sealPath_incoming_on pg.1 pg.2 iv)
      (fun {g _ _} ⟨rest, eq⟩ prior on at0 => by
        have src' := prefix_source inv src eq prior (by rw [at0]; decide)
        exact Sub.SealSite.sealSource_of_holds on at0 src'.extra.pid1Frames.2.2.2.2.1
          (KfSigkill.SealRestore.header prior src' on at0))
      ⟨[], by simp⟩ other sel pc
    exact ⟨key, aad, len, out, df other sel pc (by decide)⟩

/-- The SEC1 decoder setup (`GateContract.callSetup_sec1Decode_of`): the LOAD session and
the transfers come from this history's carried facts, the direction flag from the caller's
own machine invariant. -/
theorem sec1DecodeAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt sec1Op h := by
  apply callSetup_sec1Decode_at_of_callers
  apply sec1_callers_at_on src.extra.transfers
    (Receive.loadSessionIn_of_machine src.extra.transfers src.prefixMachine)
  intro t v other sel pc
  have at_t := site_source inv src other (sites := [0x401efb]) (by rw [pc]; decide) (by decide)
  exact at_t.machine.pid1Ctx.df sel

/-- The LOAD entry key at a source (the last conjunct of `Receive.LoadEntry`), from its carried
facts. -/
def LoadEntryKeySrc : Prop := ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
  Control.selected s → s.RIP = 0x400fb8 →
    ∃ key, key.size = 32 ∧ bytesAt s 0x451040 key ∧ sk (rxAt installed h) = some key

/-- RSP at LOAD's caller CALL 0x400fce is the main frame's, from the source facts: gate_main's
only live frame is the boot CALL (`gateMainRoot_of_rows`) and the visible context is aligned
against it (`StackAndSwitch.visible`). -/
theorem load_call_rsp_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fce) : s.regValue .rsp = 0x44bfa0 := by
  obtain ⟨f, root, slot⟩ := Census.Prov.gateMainRoot_of_rows Census.Prov.checkedRootRows
    Census.Prov.checkedRootContinuations inv src.extra.transfers
    (fun pre e post split => by
      obtain ⟨⟨mi, extra⟩, _⟩ := src.past split
      exact ⟨mi, extra.liveFrames, extra.stack.toSS⟩) sel (by rw [pc]; decide) (by rw [pc]; decide)
  have aligned := src.extra.stack.toSS.visible _ (Control.activeContext sel.1 sel.2)
  have frame : Census.FrameTable.frameOf (0x400fce : BitVec 64).toNat = .rel 0xffffffffffffffa8 .main := by
    decide +kernel
  change Census.AlignedAtSpec (Census.FrameTable.frameOf s.RIP.toNat) _ _ at aligned
  rw [pc, frame] at aligned
  obtain ⟨g, tail, shape, sp, _⟩ := aligned
  rw [root] at shape
  obtain ⟨rfl, _⟩ := List.cons.inj shape
  change s.regValue .rsp = _ at sp
  rw [sp, slot]; rfl

/-- R13 = 0x447bb8 at the draw return 0x401458, from the carried PID-1 table. -/
theorem drawReturnR13_src {h s} (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = 0x401458) : s.regValue .r13 = 0x447bb8 :=
  Pid1Prov.drawReturnR13_of_table
    (src.extra.pid1Frames.2.2.2.2.1 sel (Sub.Pid1Stack.row_of_reached (by
      change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide +kernel))) pc

/-- The prefixes of a history. -/
abbrev PrefixOf (H g : List Edge) : Prop := ∃ rest, H = g ++ rest

theorem PrefixOf.self (H : List Edge) : PrefixOf H H := ⟨[], (List.append_nil H).symm⟩

/-- The prefixes of a source's history carry its past (`histFacts`). -/
theorem prefixLate {H s w} (inv : Invariant installed H s w) (src : SourceFacts H s) :
    LateFacts (PrefixOf H) := by
  have q := histFacts inv src
  refine ⟨fun {a b} ⟨rest, eq⟩ => ⟨b ++ rest, by rw [eq]; simp⟩, fun {g} ⟨rest, eq⟩ => ?_⟩
  exact past_prefix (⟨q.1, q.2.1⟩ : PastMachine H) eq

theorem prefixFrames {H s w} (inv : Invariant installed H s w) (src : SourceFacts H s) {g}
    (pg : PrefixOf H g) : Census.FramesAt g := by
  obtain ⟨rest, eq⟩ := pg
  have frames : Census.FramesAt H := (histFacts inv src).2.2
  intro pre e tail split
  exact frames (tail := tail ++ rest) (by rw [eq, split]; simp)

/-- LOAD's session register at the prefixes of a source's history. -/
theorem prefixSession {H s w} (inv : Invariant installed H s w) (src : SourceFacts H s) :
    SessionWhen (PrefixOf H) := by
  intro g t v pg prior sel pc
  obtain ⟨rest, eq⟩ := pg
  have pm := past_prefix (⟨(histFacts inv src).1, (histFacts inv src).2.1⟩ : PastMachine H) eq
  exact Receive.load_session_on pm.1 pm.2 prior sel pc

/-- The ECDH scalar at the agreement CALL of any prefix of a source's history. -/
theorem prefixScalar (key : LoadEntryKeySrc) {H s w} (inv : Invariant installed H s w)
    (src : SourceFacts H s) {g t v} (pg : PrefixOf H g) (prior : Invariant installed g t v)
    (sel : Control.selected t) (pc : t.RIP = 0x402288) :
    ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt t 0x451040 sk :=
  Sub.CryptoLate.agreement_scalar_when (prefixLate inv src) Receive.pid1VisibleKept_closed pid1Handlers
    (prefixFrames inv src)
    (fun {_ _ _} ⟨_, eq⟩ prior sel pc => load_call_rsp_src prior (prefix_source inv src eq prior (by rw [pc]; decide)) sel pc)
    (fun {_ _ _} ⟨_, eq⟩ prior sel pc => key prior (prefix_source inv src eq prior (by rw [pc]; decide)) sel pc)
    pg prior sel pc

/-- The direction flag at a wrapper call site of the source's history. -/
private theorem site_df {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) {t v}
    (other : Invariant installed h t v) (sel : Control.selected t) {pc : BitVec 64}
    (atPC : t.RIP = pc) (outside : pc.toNat ≠ 0x400000) : t.RFLAGS.DF = 0 :=
  (site_source inv src other (sites := [pc.toNat]) (List.mem_singleton.mpr (congrArg BitVec.toNat atPC))
    (fun m => outside (List.mem_singleton.mp m).symm)).machine.pid1Ctx.df sel

/-- Both public-key setup sites (`Sub.CryptoLate.public_callers_at_on`), from the source facts
and the LOAD entry key at the earlier sources. -/
theorem publicKeyAt_of_key (key : LoadEntryKeySrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : SetupAt publicOp h := by
  have L := prefixLate inv src
  have transfers : PriorTransfers h := (histFacts inv src).1
  have draw : ∀ {g t v}, PrefixOf h g → Invariant installed g t v → Control.selected t →
      t.RIP = 0x401458 → t.regValue .r13 = 0x447bb8 := by
    intro g t v pg prior sel pc
    obtain ⟨_, eq⟩ := pg
    exact drawReturnR13_src (prefix_source inv src eq prior (by rw [pc]; decide)) sel pc
  apply callSetup_publicKey_at_of_callers
  refine Sub.CryptoLate.public_callers_at_on transfers ?_ secretKeyFromBytesAtCall p256Certificate ?_ ?_
  · intro pre rest t v split prior sel pc
    exact publicSession_at_when L (prefixSession inv src) pid1Handlers ⟨rest, split⟩
      (prefixFrames inv src ⟨rest, split⟩) prior sel pc
  · intro t v other sel pc
    exact ⟨site_df inv src other sel pc (by decide), first_public_pointer_on transfers other sel pc,
      Sub.CryptoLate.firstPublicScalar_when L pid1Handlers draw (prefixFrames inv src)
        (PrefixOf.self h) other sel pc⟩
  · intro t v other sel pc
    exact ⟨site_df inv src other sel pc (by decide),
      Sub.CryptoLate.secondPublicScalar_when L pid1Handlers (prefixFrames inv src)
        (fun pg prior sel pc => prefixScalar key inv src pg prior sel pc) (PrefixOf.self h) other sel pc⟩

/-- The ECDH setup (`Sub.CryptoLate.ecdh_callers_at_on`), from the source facts, the SEC1
decoder setup at the prefixes and the LOAD entry key at the earlier sources. -/
theorem ecdhAt_of_key (key : LoadEntryKeySrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : SetupAt ecdhOp h := by
  have L := prefixLate inv src
  have q := histFacts inv src
  have decoder : AtCallOn h sec1Op := by
    show (∀ {pre rest}, h = pre ++ rest → SetupAt sec1Op pre) ∧ Contract sec1Op
    refine ⟨fun {pre rest} split => ?_, sec1Decode⟩
    have pm := past_prefix (⟨q.1, q.2.1⟩ : PastMachine h) split
    apply callSetup_sec1Decode_at_of_callers
    apply sec1_callers_at_on pm.1 (Receive.loadSessionIn_of_machine pm.1 pm.2)
    intro t v other sel pc
    exact (prefix_source inv src split other (by rw [pc]; decide)).machine.pid1Ctx.df sel
  apply callSetup_ecdh_at_of_callers
  refine Sub.CryptoLate.ecdh_callers_at_on q.1 ?_ decoder p256Certificate ?_
  · intro pre rest t v split prior sel pc
    exact agreementSession_at_when L (prefixSession inv src) pid1Handlers ⟨rest, split⟩
      (prefixFrames inv src ⟨rest, split⟩) prior sel pc
  · intro t v other sel pc
    exact ⟨site_df inv src other sel pc (by decide), prefixScalar key inv src (PrefixOf.self h) other sel pc,
      agreementPeer_at_when L pid1Handlers (PrefixOf.self h) (prefixFrames inv src (PrefixOf.self h)) other sel pc⟩

/-- The LOAD entry key from the source facts (`Pid1Entries.loadEntryKey_of_src`). -/
theorem loadEntryKeyAt : LoadEntryKeySrc := by
  intro h s w inv src sel pc
  obtain ⟨key, _, size, _, bytes, _, _, _, _, _, _, found⟩ := Pid1Entries.loadEntryKey_of_src inv src sel pc
  exact ⟨key, size, bytes, found⟩

theorem publicKeyAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt publicOp h :=
  publicKeyAt_of_key loadEntryKeyAt inv src

theorem ecdhAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SetupAt ecdhOp h :=
  ecdhAt_of_key loadEntryKeyAt inv src

/-- Every wrapper's setup at the CALL edges that leave the step source, from its carried facts. -/
theorem setupFrom {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ wrapper : CryptoBridge.Wrapper, SetupFrom (operation wrapper).2 h s
  | .secretKey => SetupAt.toFrom secretKeyFromBytesAtCall.1 s
  | .publicKey => SetupAt.toFrom (publicKeyAt inv src) s
  | .sec1 => SetupAt.toFrom (sec1DecodeAt inv src) s
  | .ecdh => SetupAt.toFrom (ecdhAt inv src) s
  | .extract => SetupAt.toFrom (labeledExtractAt inv src) s
  | .expand => SetupAt.toFrom (labeledExpandAt inv src) s
  | .openGcm => SetupAt.toFrom (gcmOpenAt inv src) s
  | .sealGcm => SetupAt.toFrom (gcmSealAt inv src) s

end LateCalls
end ProvableZdr.Gate.Proof.Crypto
