import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Premises
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Challenge
import ProvableZdr.Gate.Proof.AttestBufferCuts
import ProvableZdr.Gate.Proof.MeasuredWrapperEntry
import ProvableZdr.Gate.Contracts.Wire.AttestRawSetup
import ProvableZdr.Gate.Contracts.Receive.AttestEncoderFramePath
import ProvableZdr.Gate.Contracts.Receive.AttestRawHeaderHistory
import ProvableZdr.Gate.Contracts.Receive.AttestDrawOrder
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Contracts.Wire.AttestTranscript
import ProvableZdr.Gate.Contracts.Wire.AttestSubmissionHistory
import ProvableZdr.Gate.Proof.Sub.Port.AttestLoadCursor

/-! # `attestIoctlNsm` from the encoder's sources

`attestIoctlNsm_of_parts` proves `AttestIoctlNsmOk MachineInv` from:
* `NonceAtStart`, `KeyAtStart` (`Premises.lean`);
* `AttestWalk.SessionAtEncoder` (`rbx_session`);
* `RetryHistory`: the statement of `ZdrInstance.attestRetryHistory`;
* `DrawingOrigin`: verbatim the statement of `AttestDrawingOrigin`
  (`attestNoDrawBeforeDrawing`); only its first conjunct is used.

The request at the pending ioctl:
* The `encoder_start` walks back from the length load `0x402eb8` to the encoder start
  `0x402d7e`, and AT4's `execEncoderPayload` writes the 143 bytes from the sources there;
* `setup_row`/`attest_encoder_frame_path`: the load, the LEA and the four header stores
  (`0x402eb8`..`0x402ee0`) write only `[0x447a50, 0x447a70)`;
* `ioctl_wrapper_frame`: the wrapper writes below `0x4479d0`;
* `attest_ioctl_unwritten_to_reply`: the issued ioctl writes nothing before its reply.
The driver then copies `attestation nonce pk` (`attest_submission_of_bytes`). The drawn seed is
the transcript's `sk` by the retry interval (`sk_of_drawn`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire X86 X86Proofs X86.UserProcess X86Proofs.Lift
open CallSetup CryptoBridge Receive Standards.SECG.ECC LinuxUser.Syscalls

/-! ## The setup rows from the length load to the wrapper call -/

/-- Copy of the private `Contracts.Wire.row402eb8` (`mov rax,[rsp+0x90]`). -/
private noncomputable def row402eb8 : GateEffectSite :=
  phase_effect 0x402eb8, [0x48,0x8b,0x84,0x24,0x90,0x00,0x00,0x00], 8, 90, 1075, Img.Fn.f_4011a0.b90, 1,
    (fun t p => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x402eb8 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x402eb8 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x90)) (by decide) (by decide) (by decide)) t p)

/-- Copy of the private `Contracts.Wire.row402ec0` (`lea rcx,[rsp+0x1e0]`). -/
private noncomputable def row402ec0 : GateEffectSite :=
  phase_effect 0x402ec0, [0x48,0x8d,0x8c,0x24,0xe0,0x01,0x00,0x00], 8, 90, 1076, Img.Fn.f_4011a0.b90, 3,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step 0x402ec0 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact 0x402ec0 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) t p)

private noncomputable def setupRow (k : Fin 6) : GateEffectSite :=
  match k with
  | 0 => row402eb8
  | 1 => row402ec0
  | 2 => storeEffects09[19]'(by decide +kernel)
  | 3 => storeEffects09[20]'(by decide +kernel)
  | 4 => storeEffects09[21]'(by decide +kernel)
  | 5 => storeEffects09[22]'(by decide +kernel)

private def setupPC : Nat → BitVec 64
  | 0 => 0x402eb8 | 1 => 0x402ec0 | 2 => 0x402ec8 | 3 => 0x402ed0 | 4 => 0x402ed8 | 5 => 0x402ee0
  | _ => 0x402eec

private def setupStores (k : Fin 6) (sp a b c : BitVec 64) : List (Nat × UInt8) :=
  match k with
  | 0 => []
  | 1 => []
  | 2 => writeBytes ⟨(Operand.mem (sp+0x80) : Operand 64),a⟩
  | 3 => writeBytes ⟨(Operand.mem (sp+0x88) : Operand 64),b⟩
  | 4 => writeBytes ⟨(Operand.mem (sp+0x90) : Operand 64),c⟩
  | 5 => writeBytes ⟨(Operand.mem (sp+0x98) : Operand 64),0x3000⟩

private theorem setup_facts : ∀ k : Fin 6, (setupRow k).pc = setupPC k.val ∧
    ∀ s, ((setupRow k).effect s).rip = setupPC (k.val+1) ∧
      ((setupRow k).effect s).writes.flatMap writeBytes =
        setupStores k (s.regValue .rsp) (s.regValue .rcx) (s.regValue .rax) (s.regValue .rbx) := by
  repeat' (refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩; · exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩)
  exact fun j => Fin.elim0 j

private theorem word_apart {address v : BitVec 64} {base count : Nat}
    (room : address.toNat + 8 ≤ 2^64) (apart : address.toNat + 8 ≤ base ∨ base + count ≤ address.toNat)
    (x : Nat × UInt8) (member : x ∈ writeBytes ⟨(Operand.mem address : Operand 64),v⟩) :
    x.1 < base ∨ base + count ≤ x.1 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
  have bound : j < 8 := List.mem_range.mp hj
  change (address + BitVec.ofNat 64 j).toNat < _ ∨ _ ≤ (address + BitVec.ofNat 64 j).toNat
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem setup_apart {base count} (above : 0x447bb0 ≤ base) (k : Fin 6) (a b c : BitVec 64) (x : Nat × UInt8)
    (member : x ∈ setupStores k 0x4479d0 a b c) : x.1 < base ∨ base + count ≤ x.1 := by
  match k with
  | 0 => exact absurd member List.not_mem_nil
  | 1 => exact absurd member List.not_mem_nil
  | 2 => exact word_apart (by decide) (.inl (Nat.le_trans (by decide) above)) x member
  | 3 => exact word_apart (by decide) (.inl (Nat.le_trans (by decide) above)) x member
  | 4 => exact word_apart (by decide) (.inl (Nat.le_trans (by decide) above)) x member
  | 5 => exact word_apart (by decide) (.inl (Nat.le_trans (by decide) above)) x member

private def SetupAt (s : KernelState) : Prop := ∃ k : Fin 7, s.RIP = setupPC k.val

private theorem setup_row {h a b i es base count} (above : 0x447bb0 ≤ base) (m : Control.MachineControl h a) (on : Control.selected a)
    (st : SetupAt a) (ne : a.RIP ≠ 0x402eec) (step : Engine.step P a (.run i) = .next b es) :
    KernelTables a b ∧ SetupAt b ∧ AttestUnwritten base count h a (h ++ [⟨a,.run i,b,es⟩]) b := by
  obtain ⟨k,pc⟩ := st
  have lt : k.val < 6 := by
    rcases Nat.lt_or_ge k.val 6 with lt | big
    · exact lt
    · have six : k.val = 6 := by have := k.isLt; omega
      exact absurd (by rw [pc,six]; rfl) ne
  let r : Fin 6 := ⟨k.val,lt⟩
  obtain ⟨loc,effect⟩ := setup_facts r
  obtain ⟨next,bytes⟩ := effect (attemptState a i.bits)
  have pos : a.RIP = (setupRow r).pc := pc.trans loc.symm
  obtain ⟨holds,ext⟩ := (setupRow r).step m on pos step
  have sp : a.regValue .rsp = 0x4479d0 := by
    apply BitVec.toNat_inj.mp
    apply m.dispatcher.stack _ (Control.activeContext on.1 on.2)
    left
    change 0x4011b1 ≤ a.RIP.toNat ∧ a.RIP.toNat ≤ 0x4057e4
    rw [pc]
    exact (by decide +kernel : ∀ j : Fin 7, 0x4011b1 ≤ (setupPC j.val).toNat ∧ (setupPC j.val).toNat ≤ 0x4057e4) k
  have writes : pid1Stores a i = setupStores r 0x4479d0 (a.regValue .rcx) (a.regValue .rax) (a.regValue .rbx) := by
    unfold pid1Stores
    rw [pos,(setupRow r).placed]
    simp only [(setupRow r).emits,bytes]
    change setupStores r (a.regValue .rsp) (a.regValue .rcx) (a.regValue .rax) (a.regValue .rbx) = _
    rw [sp]
  refine ⟨by unfold KernelTables; rw [ext],⟨⟨k.val+1,by omega⟩,holds.rip.trans next⟩,
    .stores (i := i) rfl rfl m on ext ?_⟩
  intro x member
  rw [writes] at member
  exact setup_apart above r _ _ _ x member

private theorem span_input {pc exits h s last t} (span : AttestGateSpan pc exits h s last t) :
    ∃ w, Invariant installed h s w ∧ Control.selected s ∧ s.RIP = pc ∧ ∃ tail, last = h ++ tail ∧
      ∀ e ∈ tail, ∀ i, e.decision = .run i → e.before.RIP ∉ exits := by
  cases span with
  | @reached tail first _ w inv active site off =>
    obtain ⟨v,start⟩ := inv.prefix h.length first (by simp)
    exact ⟨v,by simpa using start,active,site,first :: tail,rfl,off⟩

/-- Setup and entry to the ioctl preserve every range at or above the request buffer. -/
theorem attest_ioctl_frame_cut {h issue delay r w base count} (above : 0x447bb0 ≤ base)
    (inv : Invariant installed (h ++ issue :: delay) r w)
    (record : parentInstruction issue = some ioctlPrelude.issue)
    (coverage : GateTransferCoverage) (push : WrapperEntryPush ioctlPrelude.entry)
    (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      AttestUnwritten base count pre load.before (h ++ issue :: delay) r ∧
      (memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
        AttestIoctlHistory (h ++ issue :: delay) r) := by
  obtain ⟨w',snap⟩ := inv.prefix h.length issue (by simp)
  have src : Invariant installed h issue.before w' := by simpa using snap
  obtain ⟨raw,words,start,setup,_,_,_,_,_,stores,setupAt,args,_,_,_⟩ :=
    attest_ioctl_preparation src record coverage push
  obtain ⟨v,atRaw,on,storePC,rest,firstSplit,restRuns⟩ := span_input stores
  obtain ⟨v₂,atSetup,_,_,after,nextSplit,_⟩ := span_input args
  obtain ⟨pre,load,mid,lea,tail,i,j,rawSplit,loadAt,live,ip,run,gap,live',ip',run',gap'⟩ :=
    ioctl_header_source atRaw on storePC coverage
  have loadSplit : h = pre ++ load :: (mid ++ lea :: (tail ++ rest ++ after)) := by
    simp [nextSplit,firstSplit,rawSplit,List.append_assoc]
  refine ⟨pre,load,_,loadSplit,loadAt,?_,?_⟩
  · obtain ⟨k,choice,selected,issuePC⟩ := parentInstruction_source record
    have startEq : start = pre ++ load :: (mid ++ lea :: (tail ++ rest)) := by
      simp [firstSplit,rawSplit,List.append_assoc]
    have setupInv : Invariant installed (pre ++ load :: (mid ++ lea :: (tail ++ rest))) setup v₂ :=
      startEq ▸ atSetup
    obtain ⟨v₃,loadInv⟩ := setupInv.prefix pre.length load (by simp)
    have atLoad : Invariant installed pre load.before v₃ := by simpa using loadInv
    obtain ⟨step,path⟩ := last_segment setupInv.reached
    have solo := dispatcher_solo atLoad.endpoint live (by rw [ip]; decide)
    have first : ∀ e ∈ load :: (mid ++ lea :: (tail ++ rest)), ∀ i, e.decision = .run i →
        e.before.RIP ≠ 0x402eec := by
      intro e mem i' dec
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [ip]; decide
      rcases List.mem_append.mp mem with mem | mem
      · exact absurd dec (gap e mem i')
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [ip']; decide
      rcases List.mem_append.mp mem with mem | mem
      · exact absurd dec (gap' e mem i')
      · exact fun eq => restRuns e mem i' dec (List.mem_singleton.mpr eq)
    obtain ⟨_,_,toSetup⟩ := attest_encoder_frame_path (base := base) (count := count) (stop := 0x402eec)
      SetupAt (fun view ⟨k,pc⟩ => ⟨k,((congrArg (·.RIP) view.cpu).trans rfl).trans pc⟩)
      (fun m on st ne step => setup_row above m on st ne step)
      (.cons step (fun _ => trivial) path) setupInv solo ⟨0,ip⟩ first
    rw [← startEq] at toSetup
    have wrapper := (ioctl_wrapper_frame (base := base) (count := count) args issuePC (by omega)).2
    cases issue with
    | mk t d u es =>
      change d = .run k at choice
      subst d
      exact (toSetup.append wrapper).append
        (attest_ioctl_unwritten_to_reply inv selected issuePC wait base count)
  · intro length session
    obtain ⟨caller,cs,ci,cu,body,_,_,callerSplit,active,callerPC,call,first,_,_,_,_,_⟩ :=
      attest_ioctl_issue_prefix src record coverage push
    obtain ⟨k,choice,selected,issuePC⟩ := parentInstruction_source record
    have kept := (ioctl_wrapper_frame (base := 0x447a50) (count := 32) args issuePC (by decide)).2
    cases issue with
    | mk t d u es =>
      change d = .run k at choice
      subst d
      have through := attest_ioctl_unwritten_to_reply inv selected issuePC wait 0x447a50 32
      rw [rawSplit] at atRaw stores
      rw [callerSplit] at kept args through inv ⊢
      exact .reached atRaw live ip run length session gap live' ip' run' gap' stores setupAt
        (kept.append through) args inv active callerPC call first issuePC wait

/-- `attest_ioctl_length_cut` with the request frame: the 143 bytes at `0x447bb0` are
unwritten from the length load of this invocation to the pending state. -/
theorem attest_ioctl_request_cut {h issue delay r w}
    (inv : Invariant installed (h ++ issue :: delay) r w)
    (record : parentInstruction issue = some ioctlPrelude.issue)
    (coverage : GateTransferCoverage) (push : WrapperEntryPush ioctlPrelude.entry)
    (wait : ∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      AttestUnwritten 0x447bb0 143 pre load.before (h ++ issue :: delay) r ∧
      (memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
        AttestIoctlHistory (h ++ issue :: delay) r) :=
  attest_ioctl_frame_cut (by decide) inv record coverage push wait

/-- At a pending NSM ioctl: the length load of this invocation, the request bytes at
the pending state are those at the load, and the load's operands give the ioctl history. -/
theorem attest_pending_request_frame (coverage : GateTransferCoverage) (machine : ReachedMachineInv)
    (issued : SavedEntryIssue) {h s w} (inv : Invariant installed h s w)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (number : Engine.syscallNumber p.entry.context = 16) :
    ∃ pre load tail, h = pre ++ load :: tail ∧ parentInstruction load = some 0x402eb8 ∧
      AttestUnwritten 0x447bb0 143 pre load.before h s ∧
      (memLoad load.before.external 0x447a60 64 = 143 → load.before.regValue .rbx = 0x44e040 →
        AttestIoctlHistory h s) := by
  obtain ⟨before,issue,delay,rfl,mark,wait,_⟩ :=
    attest_ioctl_saved_operands coverage machine issued inv p pending number
  obtain ⟨pre,load,body,split,atLoad,kept,header⟩ := attest_ioctl_request_cut inv mark coverage
    (measured_wrapper_entry_push coverage machine (by decide)) wait
  exact ⟨pre,load,body ++ issue :: delay,by simp [split,List.append_assoc],atLoad,kept,header⟩

/-! ## First submission -/

/-- The statement of the existing leaf `ZdrInstance.attestRetryHistory`. -/
def RetryHistory : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
    ∃ (pre later : List Edge) (nonce : ByteArray) (bad : List ByteArray), h = pre ++ later ∧
      (monAt installed pre).session.phase = .drawing nonce 0 ∧
      (∀ e ∈ later, Receive.AttestDrawEdge e) ∧ bad.length < 8 ∧
      (∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) ∧
      ((rxAt installed later).draws = bad ∨
        ∃ key scalar, (rxAt installed later).draws = bad ++ [key] ∧ key.size = 32 ∧
          Keys.decodeSecret Hpke.domain key = some scalar)

/-- Verbatim the statement of `Pid1Crypto.AttestDrawingOrigin` (`attestNoDrawBeforeDrawing`). -/
def DrawingOrigin : Prop :=
  ∀ {pre : List Edge} {s : KernelState} {w : Cursor} {nonce : ByteArray},
    Invariant installed pre s w → (monAt installed pre).session.phase = .drawing nonce 0 →
    (rxAt installed pre).draws = [] ∧ challenge (rxAt installed pre) = some nonce

private theorem invariant_at_prefix {pre later : List Edge} {s w}
    (inv : Invariant installed (pre ++ later) s w) : ∃ t v, Invariant installed pre t v := by
  cases later with
  | nil => exact ⟨s,w,by simpa using inv⟩
  | cons e rest =>
    obtain ⟨v,snap⟩ := inv.prefix pre.length e (by simp)
    exact ⟨e.before,v,by simpa using snap⟩

/-- No NSM request precedes an ATTEST completion. -/
theorem first_submission (retry : RetryHistory) (origin : DrawingOrigin) {h s w d u es c}
    (edge : AttestReturnEdge MachineInv h s w d u es c) : nsmRequests installed (history h) = [] := by
  obtain ⟨pre,later,_,_,split,started,edges,_⟩ := retry edge
  have inv : Invariant installed (pre ++ later) s w := split ▸ edge.inv
  obtain ⟨t,v,atPre⟩ := invariant_at_prefix inv
  have empty := (origin atPre started).1
  have noKey := (attest_before_draw atPre (by simp [empty])).1
  rw [split]
  exact first_submission_of_quiet_suffix atPre noKey (fun e mem => (edges e mem).2.1)

/-- Copy of `sk_of_retry` (`Sub/Pid1Crypto/AttestMonitorLeaves.lean`):
after rejected draws, the first valid draw is the transcript's secret key. -/
private theorem sk_of_retry' {rx : Received} {bad : List ByteArray} {key scalar} (draws : rx.draws = bad ++ [key])
    (bound : bad.length < 8) (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none)
    (size : key.size = 32) (decoded : Keys.decodeSecret Hpke.domain key = some scalar) : sk rx = some key := by
  unfold sk
  rw [draws, List.take_of_length_le (by simp; omega),
    List.takeWhile_append_of_pos (fun b mem => beq_iff_eq.mpr (invalid b mem).1)]
  simp only [List.takeWhile_cons, size, beq_self_eq_true, ite_true, List.takeWhile_nil, List.findSome?_append]
  have reject : bad.findSome? (fun b => do
      let _ ← Keys.decodeSecret Hpke.domain b
      return b) = none := List.findSome?_eq_none_iff.mpr (fun b mem => by simp [(invalid b mem).2])
  rw [reject]
  simp [decoded]

/-- A valid public key has a valid scalar. -/
private theorem scalar_of_public {seed pk : ByteArray} (pub : Hpke.publicKey seed = some pk) :
    ∃ scalar, Keys.decodeSecret Hpke.domain seed = some scalar := by
  cases got : Keys.decodeSecret Hpke.domain seed with
  | none => simp [Hpke.publicKey,Keys.publicKey,got] at pub
  | some d => exact ⟨d,rfl⟩

/-- A drawn seed with a public key is the transcript's secret key at an ATTEST completion: the
draws since the drawing start are rejected ones and at most one accepted one. -/
theorem sk_of_drawn (retry : RetryHistory) (origin : DrawingOrigin) {h s w d u es c}
    (edge : AttestReturnEdge MachineInv h s w d u es c) {seed pk : ByteArray}
    (drawn : seed ∈ (rxAt installed h).draws) (size : seed.size = 32) (pub : Hpke.publicKey seed = some pk) :
    sk (rxAt installed h) = some seed := by
  obtain ⟨pre,later,_,bad,split,started,_,bound,invalid,order⟩ := retry edge
  have inv : Invariant installed (pre ++ later) s w := split ▸ edge.inv
  obtain ⟨t,v,atPre⟩ := invariant_at_prefix inv
  have empty := (origin atPre started).1
  have lists : (rxAt installed (pre ++ later)).draws =
      (rxAt installed pre).draws ++ (rxAt installed later).draws := by
    simp [rxAt,received,List.filterMap_append]
  have draws : (rxAt installed h).draws = (rxAt installed later).draws := by
    rw [split, lists, empty, List.nil_append]
  obtain ⟨scalar,decoded⟩ := scalar_of_public pub
  rw [draws] at drawn
  rcases order with onlyBad | ⟨key,_,eq,_,_⟩
  · rw [onlyBad] at drawn
    have := (invalid seed drawn).2
    rw [decoded] at this
    cases this
  · rw [eq] at drawn
    rcases List.mem_append.mp drawn with inBad | isKey
    · have := (invalid seed inBad).2
      rw [decoded] at this
      cases this
    · rw [List.mem_singleton] at isKey
      subst isKey
      exact sk_of_retry' (draws.trans eq) bound invalid size decoded

/-! ## The driver reads the request from the four byte regions -/

/-- `attest_submission_with_driver` with the request given by its bytes at the pending state. -/
theorem attest_submission_of_bytes {h s w u events answers nonce key pk}
    (inv : Invariant installed h s w) (ioctl : AttestIoctlHistory h s)
    (step : Engine.step P s (.reply answers) = .next u events)
    (driver : AttestSubmittedDriver s answers) (fds : AttestNsmDescriptorAt s)
    (challengeAt : challenge (rxAt installed (h ++ [⟨s,.reply answers,u,events⟩])) = some nonce)
    (secretAt : sk (rxAt installed (h ++ [⟨s,.reply answers,u,events⟩])) = some key)
    (publicAt : Hpke.publicKey key = some pk)
    (header : ∀ j : Fin attestPrefix.length, Control.gateByte s (0x447bb0+j.val) = some attestPrefix[j.val])
    (nonceBytes : ∀ j : Fin nonce.size, Control.gateByte s (0x447bd1+j.val) = some nonce[j.val])
    (keyHeader : ∀ j : Fin attestKeyHeader.length, Control.gateByte s (0x447bf1+j.val) = some attestKeyHeader[j.val])
    (keyBytes : ∀ j : Fin pk.size, Control.gateByte s (0x447bfe+j.val) = some pk[j.val])
    (first : nsmRequests installed (history h) = []) :
    NSMRequestsOk installed (history (h ++ [⟨s,.reply answers,u,events⟩]))
      (rxAt installed (h ++ [⟨s,.reply answers,u,events⟩])) := by
  obtain ⟨c,pending,nr,cmd,addr,raw⟩ := ioctl.pending
  obtain ⟨table,lookup,fd,descriptor,device,opened⟩ := fds c pending nr cmd
  have nsize := attestation_challenge_size challengeAt
  have ksize := attestation_public_key_size publicAt
  have read (rest : List Answer) : (readUserBytes 0x447bb0 143).run
      ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some (attestation nonce pk).data.toList,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩) := by
    obtain ⟨req,copy,front,middle,keyHead,keyTail⟩ := attestation_request_from_memory inv c.selected nonce pk
      nsize ksize header nonceBytes keyHeader keyBytes rest (some []) (Engine.cpuInfo P)
    have encoded := attestation_copied_payload front middle keyHead keyTail
    have eq : req = (attestation nonce pk).data.toList := by
      simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) encoded
    rw [eq] at copy
    exact copy
  obtain ⟨value,backing,ran⟩ := driver _ raw read
  have logged : (installed.nsm.observe ⟨s,.reply answers,u,events⟩).1 = [attestation nonce pk] := by
    simpa [octets] using (attest_device_submission inv pending nr cmd addr fd lookup descriptor device opened ran step).2
  refine .inr ⟨nonce,key,pk,challengeAt,secretAt,publicAt,?_⟩
  change h.flatMap _ = [] at first
  simp [nsmRequests,first,logged]

/-! ## Assembly -/

private theorem shift {L s : KernelState} (kept : ∀ j : Fin 143,
    Control.gateByte s (0x447bb0+j.val) = Control.gateByte L (0x447bb0+j.val))
    (off n : Nat) (fits : off + n ≤ 143) (j : Nat) (lt : j < n) :
    Control.gateByte s (0x447bb0+off+j) = Control.gateByte L (0x447bb0+off+j) := by
  have := kept ⟨off+j,by omega⟩
  simpa only [Nat.add_assoc] using this

/-- `AttestIoctlNsmOk` from the sources at the encoder start and the retry interval. -/
theorem attestIoctlNsm_of_parts (coverage : GateTransferCoverage) (machine : ReachedMachineInv)
    (issued : SavedEntryIssue) (session : AttestWalk.SessionAtEncoder)
    (nonce : NonceAtStart) (key : KeyAtStart) (retry : RetryHistory) (origin : DrawingOrigin) :
    AttestIoctlNsmOk MachineInv := by
  intro h s w d u es c edge nr
  have first := first_submission retry origin edge
  obtain ⟨⟨answers,rfl⟩,_⟩ := attest_ioctl_completion issued machine edge nr
  obtain ⟨p,pending,num,_,_⟩ := Contracts.Attempt.call_reply rfl edge.call
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  revert p pending num
  rw [pid]
  intro p pending num _
  obtain ⟨pre,load,tail,split,mark,frame,recover⟩ := attest_pending_request_frame coverage machine issued
    edge.inv p pending (BitVec.toNat_inj.mp (num.symm.trans nr))
  obtain ⟨v,snap⟩ := edge.inv.prefix pre.length load (by simp [split])
  have atLoad : Invariant installed pre load.before v := by simpa [split] using snap
  obtain ⟨_,_,active,pc⟩ := parentInstruction_source mark
  obtain ⟨front,a,steps,_,_,_,hfront,invA,selA,path,_,_,_,soloA,pcA,rspA,rbxA,_,_,firstRun⟩ :=
    AttestWalk.encoder_start session atLoad active pc
  obtain ⟨n,challengeA,nonceSrc⟩ := nonce invA selA pcA
  obtain ⟨seed,pk,ssize,drawn,publicAt,keySrc⟩ := key invA selA pcA
  have nsize := attestation_challenge_size (rx := rxAt installed front) challengeA
  have ksize := attestation_public_key_size publicAt
  have invL : Invariant installed (front ++ steps) load.before v := hfront ▸ atLoad
  obtain ⟨_,_,rbx,len,front',nonceCopy,keyHead,keyCopy⟩ :=
    AttestWalk.execEncoderPayload nsize ksize path invL soloA pcA rspA rbxA nonceSrc keySrc firstRun pc
  have ioctl := recover len rbx
  obtain ⟨answers',decision,driver⟩ := attest_history_submitted_driver edge nr ioctl
  cases decision
  have kept : ∀ j : Fin 143, Control.gateByte s (0x447bb0+j.val) = Control.gateByte load.before (0x447bb0+j.val) :=
    frame.byte
  have toH : h = front ++ (steps ++ load :: tail) := by rw [split, hfront]; simp
  have drawnH : seed ∈ (rxAt installed h).draws := by
    rw [toH]
    exact (Contracts.Reply.received_prefix installed front _).2.1.subset drawn
  have secretH := sk_of_drawn retry origin edge drawnH ssize publicAt
  have hist : h ++ [⟨s,.reply answers,u,es⟩] = front ++ (steps ++ load :: tail ++ [⟨s,.reply answers,u,es⟩]) := by
    rw [toH]; simp
  have grows := Contracts.Reply.received_prefix installed front (steps ++ load :: tail ++ [⟨s,.reply answers,u,es⟩])
  rw [← hist] at grows
  have growsH := Contracts.Reply.received_prefix installed h [⟨s,.reply answers,u,es⟩]
  refine attest_submission_of_bytes edge.inv ioctl edge.step driver
    (attest_nsm_descriptor_of_slots (attest_nsm_descriptor_projection edge.machine.fds))
    (challenge_extends grows.1 challengeA) (Contracts.Reply.sk_extends growsH.2.1 secretH) publicAt
    ?_ ?_ ?_ ?_ first
  · intro j
    have lt : j.val < 33 := j.isLt
    exact (kept ⟨j.val,by omega⟩).trans (front' j)
  · intro j
    have lt : j.val < 32 := nsize ▸ j.isLt
    have moved := shift kept 33 32 (by decide) j.val lt
    rw [show (0x447bb0+33 : Nat) = 0x447bd1 from rfl] at moved
    rw [moved]
    exact nonceCopy j
  · intro j
    have lt : j.val < 13 := j.isLt
    have moved := shift kept 65 13 (by decide) j.val lt
    rw [show (0x447bb0+65 : Nat) = 0x447bf1 from rfl] at moved
    rw [moved]
    exact keyHead j
  · intro j
    have lt : j.val < 65 := ksize ▸ j.isLt
    have moved := shift kept 78 65 (by decide) j.val lt
    rw [show (0x447bb0+78 : Nat) = 0x447bfe from rfl] at moved
    rw [moved]
    exact keyCopy j

end ProvableZdr.Gate.Proof.Sub.AttestIoctl
