import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSetupsSrc
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadStoredKeys

/-! # `CryptoReturnStores` from the wrapper setups at each source

`first_scrub_rest` takes `Create.CryptoReturnStores`: at `gate_phase`'s RET (`0x4057f5`) under the
LOAD arm's CALLs (`0x400020` from `0x400fce`), in the creating phase, the session keys and the
key-wrapping key are stored. This module proves it from `LoadSetupsSrc`, outside
`HistoryInduction`:

* `return_site`: the gate site at that RET is `.load`. `Chunk.loadCreateRow` already covers all of
  `gate_phase` under those CALLs, so its anchor is the last LOAD marker (`create_site` at a
  different live position);
* the forward walk `SoloLoadInv` (`Receive.LoadControl`) from that marker to the RET, with the six
  wrapper contracts `loadCalls_of_src`, as in `keyStores_at_call`;
* `soloLoadInv_at_ret`: at `0x4057f5` the walk is in the epilogue, and the creating phase picks
  its success branch, whose `LoadStored` gives the keys.

The archived marker in `CryptoReturnStores`'s statement is not used: the row finds the last one. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept

private theorem fold_load' (l : List Edge) (only : ∀ e ∈ l, ∀ site, enterSite e.before = some site → site = .load) :
    l.foldl (fun acc e => (enterSite e.before).getD acc) .load = .load := by
  induction l with
  | nil => rfl
  | cons e tail ih =>
    have seen : (enterSite e.before).getD .load = .load := by
      cases mark : enterSite e.before with
      | none => rfl
      | some site => exact only e List.mem_cons_self site mark
    change tail.foldl _ ((enterSite e.before).getD .load) = _
    rw [seen]
    exact ih fun x mem => only x (List.mem_cons_of_mem _ mem)

/-- The site at `gate_phase`'s RET under the LOAD arm's CALLs is LOAD, using only the carried
facts in its own history: `create_site` at the RET's live position of the same row. -/
theorem return_site {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4057f5) (chain : [0x400020,0x400fce] <+: callSites h) :
    siteAt h s = .load := by
  obtain ⟨pre,e,_,tail,_,cut,prior,_,on,anchor,_,_,stay,_⟩ := Row.holds_regs_src loadCreateRow loadCreate_closed
    (by simp [loadCreateRow]) rfl (by simp [loadCreateRow]) inv src _ (here_capture sel)
    ⟨⟨0x405734,0x405d3c,[0x400020,0x400fce]⟩,by decide,by change 0x405734 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x405d3c; rw [pc]; decide,chain⟩
  have ip : e.before.RIP.toNat = 0x400fb8 := by
    rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem; exact Nat.le_antisymm hi lo
    · simp [loadCreateRow] at bad
  have mark : enterSite e.before = some .load := by simp [enterSite,on.1,on.2,ip,ReleasePC.failHeaders]
  have clear : enterSite s = none := by simp [enterSite,sel.1,sel.2,pc,ReleasePC.failHeaders]
  unfold siteAt
  rw [clear,Option.getD_none,cut,List.foldl_append,List.foldl_cons,mark,Option.getD_some]
  apply fold_load'
  intro x mem site seen
  obtain ⟨visited,after,split⟩ := List.append_of_mem mem
  have full : h = (pre ++ e :: visited) ++ x :: after := by simp [cut,split]
  obtain ⟨_,old⟩ := Sub.Pid1FdSources.inv_at inv full
  obtain ⟨active,hit⟩ := QuietPid1.enterSite_some (s := x.before) (by simp [seen])
  obtain ⟨p,inRow,live⟩ := stay visited x after split _ (here_capture active) (List.all_eq_true.mp QuietPid1.sitePCs_reached _ hit)
  exact marker_on_create old (src_prefix src full) seen inRow live

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.Kept CallSetup Receive

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

set_option quotPrecheck false

local notation "Walking" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.SoloLoadInv
local notation "happyBlk" => privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.happyBlk
local notation "happyBlk_check" =>
  privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.happyBlk_check
local notation "failCheck" =>
  privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.LoadFailId.check
local notation "atMem" =>
  privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.SymBlock.At.mem

local macro "load_prologue" : tactic =>
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Receive.LoadControl
    `ProvableZdr.Gate.Proof.Receive.LoadPrologueState)
  `(tactic| unfold $id:ident)

/-- The forward walk's first state, at the LOAD marker (`start_walk` of `ParentLoadCryptoWalk`). -/
private theorem start_walk' {h s w kw keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fb8) (suffix : List Edge)
    (creating : (monAt installed (h ++ suffix)).session.phase = .creating kw keys) :
    Walking (callStack h) h s := by
  obtain ⟨key,body,sp,none,ksz,size,keyAt,bodyAt,opened,mon⟩ := marker_inputs inv src sel pc suffix creating
  apply (privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.SoloLoadInv.prologue)
    ⟨key,body,ksz,size⟩ (solo_of_selected inv sel none) none keyAt bodyAt
  · change (monAt installed h).session.phase = _
    simpa only [LoadMonPhase,opened] using mon
  · rw [pc]; exact List.mem_cons_self
  · load_prologue
    rw [pc]
    exact ⟨rfl,sp⟩

/-- One step of the walk, with its carried facts from the source (`step_walk`). -/
private theorem step_walk' {base h s w d u es v} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (invU : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (miU : MachineInv u)
    (calls : LoadCallsOn h) (step : Engine.step P s d = .next u es) (outside : enterSite u = none)
    (walk : Walking base h s) : Walking base (h ++ [⟨s,d,u,es⟩]) u :=
  (privconst% ProvableZdr.Gate.Contracts.Receive.LoadControl ProvableZdr.Gate.Proof.Receive.soloLoadInv_step_at)
    src.extra.pid1Frames src.extra.liveFrames (Sub.Pid1Stack.retAligned src.extra.stack.toSS inv)
    src.machine miU Crypto.p256Certificate Crypto.hkdfCertificate Crypto.aesGcmCertificate
    calls.sec1 calls.ecdh calls.publicKey calls.extract calls.expand calls.openGcm inv invU step outside walk

private theorem at_prefix' {α} {op : Crypto.Operation α} {a b : List Edge} (calls : Crypto.AtCallOn (a ++ b) op) :
    Crypto.AtCallOn a op :=
  ⟨fun {pre rest} cut => calls.1 (rest := rest ++ b) (by simp [cut]),calls.2⟩

private theorem loadCalls_prefix' {a b} (calls : LoadCallsOn (a ++ b)) : LoadCallsOn a :=
  ⟨at_prefix' calls.sec1,at_prefix' calls.ecdh,at_prefix' calls.publicKey,at_prefix' calls.extract,
    at_prefix' calls.expand,at_prefix' calls.openGcm⟩

/-- The walk along the archived edges after the marker (`walk_suffix`). -/
private theorem walk_suffix' {base front edges t v a}
    (inv : Invariant installed (front ++ edges) t v) (src : SourceFacts (front ++ edges) t)
    (calls : LoadCallsOn (front ++ edges)) (path : DispatcherPath a edges t)
    (clear : ∀ e ∈ edges, enterSite e.after = none) (start : Walking base front a) :
    Walking base (front ++ edges) t := by
  induction path generalizing front with
  | nil => simpa using start
  | @cons a d u es tail b step _ path ih =>
    let e : Edge := ⟨a,d,u,es⟩
    obtain ⟨_,prior⟩ := inv_step_source inv (show front ++ e :: tail = front ++ e :: tail from rfl)
    have sf := src_prefix src (show front ++ e :: tail = front ++ e :: tail from rfl)
    obtain ⟨_,after,nextSource⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src (show front ++ e :: tail = front ++ e :: tail from rfl)
    have next := step_walk' prior sf after nextSource.machine (loadCalls_prefix' calls) step (clear e List.mem_cons_self) start
    simpa [e,List.append_assoc] using ih (front := front ++ [e]) (by simpa [e,List.append_assoc] using inv)
      (by simpa [e,List.append_assoc] using src) (by simpa [e,List.append_assoc] using calls)
      (fun x hx => clear x (List.mem_cons_of_mem _ hx)) next

private theorem loadTable_off_ret :
    loadTable.all (fun r => BitVec.ofNat 64 r.1 != (0x4057f5 : BitVec 64)) = true := by decide +kernel

private theorem happyEnd_off_ret : ∀ k : Fin 37, BitVec.ofNat 64 (happyBlk k).endPC ≠ (0x4057f5 : BitVec 64) := by
  decide +kernel

private theorem memcpyPC_off_ret : ∀ op : ProvableZdr.Gate.Contracts.Wire.Memcpy.Instruction, op.pc ≠ (0x4057f5 : BitVec 64) := by
  intro op
  rcases op with p | p | _
  · cases p <;> decide
  · cases p <;> decide
  · decide

private theorem cryptoSite_off_ret (im : CryptoImage) {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) (at_ : pc = 0x4057f5) : False := by
  have ranges : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
    cases im <;> decide +kernel
  obtain ⟨off, bound, addr, _, _⟩ := site
  omega

/-- At `gate_phase`'s RET (`0x4057f5`) the walk is in the epilogue. In the creating phase it took
the success branch, so the session keys and the key-wrapping key are stored. -/
theorem soloLoadInv_at_ret {base h s kw keys} (cur : Walking base h s)
    (sel : Control.selected s) (rip : s.RIP = 0x4057f5)
    (creating : (monAt installed h).session.phase = .creating kw keys) :
    keysAt s keys ∧ bytesAt s 0x4510a0 kw := by
  have offTable {blk : SymBlock} {env idx} (hchk : blk.check = true) (hat : blk.At env s idx) : False := by
    obtain ⟨p, op, mem, at_⟩ := atMem hchk hat
    have off : (BitVec.ofNat 64 p != (0x4057f5 : BitVec 64)) = true :=
      List.all_eq_true.mp loadTable_off_ret _ mem
    rw [← at_, rip] at off
    exact absurd off (by decide)
  have notIn {l : List (BitVec 64)} (outside : (0x4057f5 : BitVec 64) ∉ l) (inL : s.RIP ∈ l) : False :=
    outside (rip ▸ inL)
  have off {x : BitVec 64} (at_ : s.RIP = x) (ne : x ≠ 0x4057f5) : False := ne (at_.symm.trans rip)
  cases cur with
  | prologue ld solo noChild keyAt bodyAt mon pc st => exact (notIn (by decide) pc).elim
  | dispatch ld solo noChild f_phase f_rec stk phCont recCont rbx rsp keyAt bodyAt mon atPC =>
    rcases atPC with r | ⟨r, _⟩ <;> exact (off r (by decide)).elim
  | happyBlock ld env k idx s0 solo noChild f_phase f_rec stk phCont recCont mon hok hprev hout hat =>
    exact (offTable (happyBlk_check k) hat).elim
  | happyAfter ld env k solo noChild f_phase f_rec stk phCont recCont mon hok hmem hregs hzf atPC =>
    exact (off atPC (happyEnd_off_ret k)).elim
  | happyMemcpy ld env mc rem r0 r sCall s0 solo noChild f_mc f_phase f_rec stk phCont recCont mon hok
      r0Eq hprev hprevRegs hcallRsp slot0 hrsp hcal mat hbnd horig =>
    exact (memcpyPC_off_ret r.op (mat.1 ▸ rip)).elim
  | happyCrypto ld env cid solo noChild f_crypto f_phase f_rec stk phCont recCont mon hok preHist postHist
      callE histEq callInfo callPC callAfterRIP callAfterSel callRspBefore callRspAfter callOutEq callOutReg
      callObs callCallee prevMem prevRegs keepOut inside cCert rC nC pathC liveC =>
    obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered liveC sel.1)
    have ip : rC.RIP = s.RIP := (cCert.active liveC sel.1).1.rip
    exact (cryptoSite_off_ret _ site (by rw [ip, rip] <;> decide)).elim
  | sec1Fail solo noChild f_phase f_rec stk phCont recCont _ rbx rsp pc st => exact (notIn (by decide) pc).elim
  | openFail solo noChild f_phase f_rec stk phCont recCont _ rbx rsp atPC =>
    rcases atPC with ⟨r, _⟩ | ⟨r, _⟩ <;> exact (off r (by decide)).elim
  | failBlock fid idx solo noChild f_phase f_rec stk phCont recCont _ hat =>
    exact (offTable (failCheck fid) hat).elim
  | failJump fid solo noChild f_phase f_rec stk phCont recCont _ rbx rsp hzf atPC =>
    exact (off atPC (by cases fid <;> decide)).elim
  | epilogue isOk solo noChild f_phase f_rec stk phCont recCont mon stored pc hval hfail =>
    cases isOk with
    | false =>
      change (monAt installed h).session.phase = _ at mon
      rw [creating] at mon
      cases mon
    | true =>
      obtain ⟨kw', keys', phase, _, ks, wrap⟩ := stored rfl
      obtain ⟨rfl, rfl⟩ := Phase.creating.inj (phase.symm.trans creating)
      exact ⟨ks, wrap⟩
  | recordDone isOk solo noChild f_rec stk recCont mon stored pc hval => exact (notIn (by decide) pc).elim
  | wipe isOk solo noChild f_wipe f_rec stk wipeCont recCont mon stored pc hr11 =>
    exact (notIn (by decide) pc).elim
  | mainAfter isOk solo noChild stk mon stored atPC =>
    rcases atPC with ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩ <;> exact (off r (by decide)).elim
  | openCall solo noChild f_open stk openCont mon pc st => exact (notIn (by decide) pc).elim
  | openPending noChild f_open stk openCont task entry curS found phaseS setupS procReady domNone
      fromIssue retPC nr2 arg1 arg2 arg3 mon =>
    have user := sel.2
    rw [found] at user
    simp [phaseS, Task.Phase.isUser] at user
  | openPost _ _ pc st reject => exact (notIn (by decide) pc).elim
  | postStore idx solo noChild stk hat => exact (offTable auxBlocks_ok.2.1 hat).elim
  | postJump solo noChild stk atPC => exact (off atPC (by decide)).elim
  | recordScrub solo noChild stk pc => exact (notIn (by decide) pc).elim

/-- At `gate_phase`'s RET under the LOAD arm's CALLs, in the creating phase, the walk from the
last LOAD marker stores the keys, given the six wrapper contracts on the history. -/
theorem keys_at_return {h s w kw keys} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (calls : LoadCallsOn h) (sel : Control.selected s) (pc : s.RIP = 0x4057f5)
    (chain : [0x400020,0x400fce] <+: callSites h)
    (creating : (monAt installed h).session.phase = .creating kw keys) :
    keysAt s keys ∧ bytesAt s 0x4510a0 kw := by
  have noMark : enterSite s = none := by simp [enterSite,sel.1,sel.2,pc,ReleasePC.failHeaders]
  rcases load_site_origin inv (Chunk.return_site inv src sel pc chain) with impossible |
    ⟨pre,first,tail,prior,cut,iv,marker,last,clear⟩
  · rw [noMark] at impossible; cases impossible
  have before := src_prefix src cut
  obtain ⟨on,atLoad⟩ := load_marker_pc marker
  have start := start_walk' iv before on atLoad (first :: tail) (cut ▸ creating)
  obtain ⟨initialStep,rest⟩ := last_segment (cut ▸ inv.reached)
  have path : DispatcherPath first.before (first :: tail) s := by
    cases first with
    | mk a d b es => exact .cons initialStep (fun _ => trivial) rest
  have clearAfter : ∀ e ∈ first :: tail, enterSite e.after = none := by
    intro e member
    obtain ⟨a,b,split⟩ := List.append_of_mem member
    have whole : h = (pre ++ a) ++ e :: b := by simp [cut,split]
    obtain ⟨_,edgeEnd | ⟨next,back,eq,atEnd⟩⟩ := Sub.Pid1FdSources.anchor_edge (e0 := e) (whole ▸ inv.reached)
    · exact edgeEnd.2 ▸ last
    · have member' : next ∈ tail := by
        have eq' : first :: tail = (a ++ [e]) ++ next :: back := by simp [split,eq]
        cases a with
        | nil => simpa using (List.cons.inj eq').2 ▸ (List.mem_cons_self : next ∈ next :: back)
        | cons x xs => rw [(List.cons.inj eq').2]; simp
      exact atEnd ▸ clear next member'
  have endWalk := walk_suffix' (cut ▸ inv) (cut ▸ src) (cut ▸ calls) path clearAfter start
  exact soloLoadInv_at_ret endWalk sel pc (cut ▸ creating)

/-- `first_scrub_rest`'s LOAD input, from the wrapper setups at each source. -/
theorem cryptoReturnStores_of_src (setups : LoadSetupsSrc) : CryptoReturnStores := by
  intro h s w kw keys inv src sel pc chain creating _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact keys_at_return inv src (loadCalls_of_src setups inv src) sel pc chain creating

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
