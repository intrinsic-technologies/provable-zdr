import ProvableZdr.Gate.Contracts.Receive.LoadControl
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

/-! # The LOAD site emission and `LoadCrypto`, from the forward walk

The parts of the LOAD receive site that read `HistoryInduction`: `load_emission`
(`MachineInv.step`), `siteLoadEmission` (`effect_edge_facts` at the creating open's completion)
and `loadCrypto_of` / `loadFailReady_of` (`Invariant.extra`'s PID-1 frames along the walk).
The forward invariant `SoloLoadInv` and its single step stay in `LoadControl`, outside
`HistoryInduction`; this module supplies those facts to them. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge
open ProvableZdr.Gate.Contracts.Wire

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option quotPrecheck false

local notation "child_stays_in" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.child_stays_in
local notation "LoadEdgeOk" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.LoadEdgeOk
local notation "LoadPathOk" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.LoadPathOk
local notation "load_prologue_run_step'" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.load_prologue_run_step'
local notation "pathOk_quiet" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.pathOk_quiet
local notation "pending_reply_call_facts" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.pending_reply_call_facts
local notation "quiet_all" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.quiet_all
local notation "SoloLoadInv" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.SoloLoadInv
local notation "soloLoadPrologue" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.SoloLoadInv.prologue
local notation "soloLoadInv_at_fdc" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_at_fdc
local notation "soloLoadInv_edgeOk" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_edgeOk
local notation "soloLoadInv_path_ok" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_path_ok
local notation "soloLoadInv_path" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_path
local notation "soloLoadInv_rejected" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_rejected
local notation "soloLoadInv_step" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_step
local notation "create_reply_post_from_issue" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.create_reply_post_from_issue

local macro "load_prologue" : tactic =>
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Receive.LoadControl
    `ProvableZdr.Gate.Proof.Receive.LoadPrologueState)
  `(tactic| unfold $id:ident)

/-! ### Assembled `SiteEmission MachineInv .load` -/

private theorem siteLoad_of_end
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    {base h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (atSite : gateSite h s d = .load) (step : Engine.step P s d = .next u es)
    (hCall : (Edge.mk s d u es).call = some c) (scrubNone : Control.scrubContext s = none)
    (atEnd : SoloLoadInv base h s) :
    GatePost .load h s w d := by
  have absurdSolo : ∀ solo : Solo pid1 s, False := fun solo => by
    have sel := selected_of_solo solo
    have someCtx := Control.activeContext sel.1 sel.2
    rw [scrubNone] at someCtx; cases someCtx
  cases atEnd with
  | prologue _ solo => exact (absurdSolo solo).elim
  | dispatch _ solo => exact (absurdSolo solo).elim
  | happyBlock _ _ _ _ _ solo => exact (absurdSolo solo).elim
  | happyAfter _ _ _ solo => exact (absurdSolo solo).elim
  | happyMemcpy _ _ _ _ _ _ _ _ solo => exact (absurdSolo solo).elim
  | happyCrypto _ _ _ solo => exact (absurdSolo solo).elim
  | sec1Fail solo => exact (absurdSolo solo).elim
  | openFail solo => exact (absurdSolo solo).elim
  | failBlock _ _ solo => exact (absurdSolo solo).elim
  | failJump _ solo => exact (absurdSolo solo).elim
  | epilogue _ solo => exact (absurdSolo solo).elim
  | recordDone _ solo => exact (absurdSolo solo).elim
  | wipe _ solo => exact (absurdSolo solo).elim
  | mainAfter _ solo => exact (absurdSolo solo).elim
  | openCall solo => exact (absurdSolo solo).elim
  | openPost solo => exact (absurdSolo solo).elim
  | postStore _ solo => exact (absurdSolo solo).elim
  | postJump solo => exact (absurdSolo solo).elim
  | recordScrub solo => exact (absurdSolo solo).elim
  | openPending _ _ _ _ task entry curS found phaseS setupS procReady domNone
      fromIssue _ nr2 arg1 arg2 arg3 mon =>
    cases d with
    | run _ | schedule _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => simp [Edge.call] at hCall
    | resume tid ans =>
      exfalso
      rw [VM.engine_resume_notBlocked tid ans (fun v hv _ _ => by
        obtain rfl := domNone.onlyTask tid v hv
        obtain rfl := Option.some.inj (hv.symm.trans found)
        rw [phaseS]; intro h; cases h)] at step
      cases step
    | reply answers =>
      obtain ⟨c', hCall', cPid', cNr', cArgs'⟩ := pending_reply_call_facts curS found phaseS
      obtain rfl := Option.some.inj (hCall.symm.trans hCall')
      obtain ⟨kw, keys, hphase⟩ := mon
      exact create_reply_post_from_issue machineStep effect_edge_facts inv mi atSite step hCall cPid'
        (by rw [cNr', nr2]; decide) (cArgs'.symm ▸ arg1) (cArgs'.symm ▸ arg2) (cArgs'.symm ▸ arg3)
        curS found phaseS setupS procReady fromIssue hphase

private theorem siteLoad_start (loadEntry : LoadEntry) (loadMainStack : LoadMainStack)
    {pre : List Edge} {s0 : KernelState} {prior : Cursor}
    (invPre : Invariant installed pre s0 prior)
    (gu : gateUser s0) (pc0 : s0.RIP = 0x400fb8)
    (hChild : outstandingChild pre = none) :
    SoloLoadInv (callStack pre) pre s0 := by
  obtain ⟨key, body, keySz, bodySz, keyAt, bodyAt, mon, _, _, _, _⟩ := loadEntry invPre gu pc0
  have rspLo : s0.regValue .rsp = 0x44bfa0 := loadMainStack invPre gu pc0
  exact soloLoadPrologue ⟨key, body, keySz, bodySz⟩ (solo_of_selected invPre gu hChild) hChild
    keyAt bodyAt mon (pc0 ▸ List.mem_cons_self) (by load_prologue; rw [pc0]; exact ⟨rfl, rspLo⟩)

/-- The full `SiteEmission MachineInv .load` obligation, retiring `GateContract.receiveLoad`
and `GateContract.createModelFile` from `ZdrInstance.zdr`. -/
theorem siteLoadEmission
    (notExec : Pid1NotExec)
    (machineStep : ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    (loadEntry : LoadEntry) (loadMainStack : LoadMainStack)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp) :
    SiteEmission MachineInv .load := by
  intro h s w d u es inv mi network turn atSite step emitting
  cases hCall : (Edge.mk s d u es).call with
  | none =>
    rcases site_census_of_not_exec (by decide) notExec inv mi network turn atSite step hCall with silent | edge
    · exact (not_emitting_of_census (by decide) atSite step hCall silent emitting).elim
    · exact notifyPost_machineInv inv mi atSite (by decide) edge step
  | some c =>
    have pid : c.tid = pid1 := by
      have acting : actor s d = some c.tid := Files.actor_of_call hCall
      unfold gateSite at atSite; rw [acting] at atSite
      exact Classical.byContradiction fun other => by
        have ne : (c.tid != pid1) = true := by simpa using other
        simp only [ne, ↓reduceIte] at atSite; cases atSite
    have scrubNone : Control.scrubContext s = none := scrub_none_of_call hCall pid
    have actPid : actor s d = some pid1 := (Files.actor_of_call hCall).trans (congrArg some pid)
    have siteEq : siteAt h s = .load := by simpa [gateSite, actPid] using atSite
    rcases load_site_origin inv siteEq with mark | ⟨pre, first, tail, prior, hEq, invPre, mark, endClear, tailClear⟩
    · obtain ⟨gu, _⟩ := load_marker_pc mark
      have someCtx := Control.activeContext gu.1 gu.2
      rw [scrubNone] at someCtx; cases someCtx
    · subst hEq
      obtain ⟨gu, pc0⟩ := load_marker_pc mark
      obtain ⟨stepFirst, pathTail⟩ := last_segment (e := first) inv.reached
      cases hChild : outstandingChild pre with
      | some tid =>
        exact (no_child_at_load_origin visibleKept machine inv hChild (fun s0 p => by
          have eqS0 : s0 = first.before := by cases p; rfl
          rw [eqS0]
          exact ⟨_, Control.activeContext gu.1 gu.2,
            show first.before.RIP ∈ loadProloguePCs by rw [pc0]; exact List.mem_cons_self⟩)
          scrubNone).elim
      | none =>
        have startInv := siteLoad_start loadEntry loadMainStack invPre gu pc0 hChild
        obtain ⟨_, invFirstU⟩ := archive_step inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
        have firstAfterClear : enterSite first.after = none := by
          cases pathTail with
          | nil => exact endClear
          | cons => exact tailClear _ List.mem_cons_self
        have afterFirst := soloLoadInv_step (fun inv => inv.extra.pid1Frames) liveFrames retAligned machine
          p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
          invPre invFirstU stepFirst firstAfterClear startInv
        have atEnd0 := soloLoadInv_path (fun inv => inv.extra.pid1Frames) liveFrames retAligned machine
          p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
          (by simpa [List.append_assoc] using inv) tailClear endClear first.after pathTail afterFirst
        have atEnd : SoloLoadInv (callStack pre) (pre ++ first :: tail) s := by
          simpa [List.append_assoc] using atEnd0
        exact siteLoad_of_end machineStep inv mi atSite step hCall scrubNone atEnd

/-! ### `LoadCrypto` from the forward walk -/


/-- Follow the LOAD marker to a selected source outside the child prologue. -/
private theorem loadCutWalk
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    (loadEntry : LoadEntry) (loadMainStack : LoadMainStack)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (site : siteAt h s = .load) (notProl : s.RIP ∉ loadProloguePCs) :
    ∃ (pre : List Edge) (first : Edge) (tail : List Edge) (prior : Cursor), h = pre ++ first :: tail ∧
      Invariant installed pre first.before prior ∧ Control.selected first.before ∧ first.before.RIP = 0x400fb8 ∧
      SoloLoadInv (callStack pre) h s ∧ LoadPathOk pre (first :: tail) := by
  rcases load_site_origin inv site with
    mark | ⟨pre, first, tail, prior, hEq, invPre, mark, endClear, tailClear⟩
  · obtain ⟨_, pcM⟩ := load_marker_pc mark
    exact (notProl (pcM ▸ List.mem_cons_self)).elim
  · subst hEq
    obtain ⟨gu, pc0⟩ := load_marker_pc mark
    obtain ⟨stepFirst, pathTail⟩ := last_segment (e := first) inv.reached
    cases hChild : outstandingChild pre with
    | some tid =>
      exfalso
      obtain ⟨ctx, scrubS, pcS⟩ := child_stays_in visibleKept machine
        (outside := 0x4011a0) (by decide +kernel) (fun m sel pc run => load_prologue_run_step' m sel pc run) inv hChild (fun s0 p => by
          have eqS0 : s0 = first.before := by cases p; rfl
          rw [eqS0]
          exact ⟨_, Control.activeContext gu.1 gu.2,
            show first.before.RIP ∈ loadProloguePCs by rw [pc0]; exact List.mem_cons_self⟩)
      have ctxEq : ctx = Machine.ThreadContext.capture s :=
        Option.some.inj (scrubS.symm.trans (Control.activeContext sel.1 sel.2))
      have ripEq : s.RIP = ctx.RIP := by rw [ctxEq]; rfl
      exact notProl (ripEq ▸ pcS)
    | none =>
      have startInv := siteLoad_start loadEntry loadMainStack invPre gu pc0 hChild
      obtain ⟨_, invFirstU⟩ :=
        archive_step inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
      have firstAfterClear : enterSite first.after = none := by
        cases pathTail with
        | nil => exact endClear
        | cons => exact tailClear _ List.mem_cons_self
      have afterFirst := soloLoadInv_step (fun inv => inv.extra.pid1Frames) liveFrames retAligned machine
        p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
        invPre invFirstU stepFirst firstAfterClear startInv
      have okFirst : LoadEdgeOk pre first :=
        soloLoadInv_edgeOk machine invPre invFirstU stepFirst startInv
      obtain ⟨atEnd0, okTail⟩ := soloLoadInv_path_ok (fun inv => inv.extra.pid1Frames) liveFrames retAligned machine
        p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen
        (by simpa [List.append_assoc] using inv) tailClear endClear first.after pathTail afterFirst
      have atEnd : SoloLoadInv (callStack pre) (pre ++ first :: tail) s := by
        simpa [List.append_assoc] using atEnd0
      exact ⟨pre, first, tail, prior, rfl, invPre, gu, pc0, atEnd, okFirst, by simpa using okTail⟩

/-- `LoadCrypto` from `SoloLoadInv`: the walk from the LOAD marker to `0x400fdc` keeps the
monitor's session, the received inputs and the cursor, and stores `openLoad`'s results. -/
theorem loadCrypto_of (site : LoadCallSite)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    (loadEntry : LoadEntry) (loadMainStack : LoadMainStack)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp) :
    LoadCrypto := by
  intro h s w inv sel rip
  have notProl : s.RIP ∉ loadProloguePCs := by rw [rip]; decide
  obtain ⟨pre, first, tail, prior, rfl, invPre, gu, pc0, atEnd, okAll⟩ :=
    loadCutWalk liveFrames retAligned visibleKept machine loadEntry loadMainStack
      p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen inv sel (site inv sel rip) notProl
  obtain ⟨kw, keys, phaseEnd, kwSz, keysS, kwS⟩ := soloLoadInv_at_fdc atEnd sel rip rfl
  have allQ := pathOk_quiet okAll phaseEnd
  obtain ⟨sessEq, rxEq, framesEq, rawEq⟩ := quiet_all (g := pre) allQ
  have wEq : w = prior := Cut.cursor_of_suffix invPre inv framesEq rawEq
  obtain ⟨key, body, keySz, bodySz, keyAt, bodyAt, mon, _⟩ := loadEntry invPre gu pc0
  refine ⟨pre, first, tail, key, body, prior, rfl, invPre, gu, pc0, keySz, bodySz, keyAt, bodyAt,
    fun j => (quiet_all (g := pre) (fun e he => allQ e (List.mem_of_mem_take he))).1, rxEq,
    fun c => wEq ▸ c, ?_⟩
  have phPre : (monAt installed pre).session.phase = .creating kw keys := by
    rw [← sessEq]; exact phaseEnd
  rw [mon] at phPre
  revert phPre
  cases hOpen : openLoad key body with
  | none => intro phPre; simp at phPre
  | some r =>
    obtain ⟨kw', keys'⟩ := r
    intro phPre
    simp at phPre
    obtain ⟨rfl, rfl⟩ := phPre
    exact ⟨_, _, rfl, kwSz, keysS, kwS⟩

/-- Both LOAD failure branches retain the monitor's refusal at the selected source. -/
theorem loadFailReady_of (site : ∀ {h s w}, Invariant installed h s w → Control.selected s →
      (s.RIP = 0x400fd6 ∨ s.RIP = 0x400fed) → siteAt h s = .load)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    (loadEntry : LoadEntry) (loadMainStack : LoadMainStack)
    (p256Cert : ImageCertificate .p256) (hkdfCert : ImageCertificate .hkdf)
    (aesCert : ImageCertificate .aesGcm)
    (authSec1 : Crypto.AtCall Crypto.sec1Op) (authEcdh : Crypto.AtCall Crypto.ecdhOp)
    (authPub : Crypto.AtCall Crypto.publicOp) (authExt : Crypto.AtCall Crypto.extractOp)
    (authExp : Crypto.AtCall Crypto.expandOp) (authOpen : Crypto.AtCall Crypto.openOp) :
    LoadFailReady := by
  intro h s w inv sel branch
  have rip := branch.imp And.left And.left
  have notProl : s.RIP ∉ loadProloguePCs := by rcases rip with r | r <;> rw [r] <;> decide
  obtain ⟨_, _, _, _, _, _, _, _, atEnd, _⟩ :=
    loadCutWalk liveFrames retAligned visibleKept machine loadEntry loadMainStack
      p256Cert hkdfCert aesCert authSec1 authEcdh authPub authExt authExp authOpen inv sel (site inv sel rip) notProl
  exact soloLoadInv_rejected atEnd sel branch

end ProvableZdr.Gate.Proof.Receive
