import ProvableZdr.Gate.Contracts.CallSetup.AgreementPeer
import ProvableZdr.Gate.Contracts.CallSetup.LoadDispatchCensus
import ProvableZdr.Gate.Contracts.CallSetup.PublicSessionMachine
import ProvableZdr.Gate.Contracts.CallSetup.OpenFrames
import ProvableZdr.Gate.Contracts.CallSetup.RecordStartMachine
import ProvableZdr.Gate.Contracts.CallSetup.ReadySessionMachine
import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyRegister
import ProvableZdr.Gate.Contracts.CallSetup.ScalarClear
import ProvableZdr.Gate.Contracts.CallSetup.SwitchBoundsMachine
import ProvableZdr.Gate.Contracts.Receive.LoadCryptoStep
import ProvableZdr.Gate.Contracts.Reply.WrapperIssue
import ProvableZdr.Gate.CryptoBridge.AesGcm.CallerMemory
import ProvableZdr.Gate.Proof.Crypto.Setup
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P04
import ProvableZdr.Gate.Proof.Sub.CryptoLate.ExpandR15
import ProvableZdr.Gate.Proof.Sub.CryptoLate.AgreementScalar
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SealSaved
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers

/-! Crypto call contracts at reached states, after the machine and transfer inductions.
The remaining premises name the observations needed at the individual caller sites. -/

namespace ProvableZdr.Gate.Proof.Crypto.LateCalls
open Spec Spec.Gate LinuxUser CallSetup


/-- The four pointer and length registers at the REP wrapper's AES call. The nonce and frame
bytes of `Contracts.Reply.SealBuffers` are supplied by the faithful consumer itself. -/
theorem replySealBuffers {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40659f) :
    reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧ reg s .r8 = 0x5510f1 :=
  Sub.SealSite.replySealRegisters_of_source Coverage.gateTransferCoverage_local reached_machineInv
    (Sub.SealSite.sealSource_of_table (fun i => i.extra.pid1Frames.2.2.2.2.1)
      (fun i => KfSigkill.SealRestore.header i i.sourceFacts)) inv sel pc

private theorem transfers : GateTransferCoverage :=
  Coverage.gateTransferCoverage_local

private theorem handlers : Census.Pid1HandlerPremises :=
  ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept,
   Pid1Phase.start_kept, Pid1Phase.resume_kept⟩

private theorem switchBounds : Census.SwitchBounds :=
  switchBounds_of_machine_frames reached_machineInv transfers handlers

/-- R13 = 0x447bb8 at the draw return 0x401458: the `gateTable` row there, read from the carried
PID-1 table (`Pid1Frames`, clause 1 at the live registers). -/
theorem drawReturnR13 {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401458) : s.regValue .r13 = 0x447bb8 :=
  Pid1Prov.drawReturnR13_of_table
    (inv.extra.pid1Frames.2.2.2.2.1 sel (Sub.Pid1Stack.row_of_reached (by
      change ReleasePC.reached s.RIP.toNat = true; rw [pc]; decide +kernel))) pc

private theorem ownFrames {h s w} (inv : Invariant installed h s w) : FramesAt h :=
  FramesAt.of_own ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn inv

/-- The seven saved expand pointers: register regions from their LEAs across
the crypto and memcpy CALLs (`Sub.CryptoLate.expand_saved_pointers`). -/
theorem expandSavedPointers : ExpandSavedPointers :=
  Sub.CryptoLate.expand_saved_pointers reached_machineInv switchBounds handlers ownFrames

/-- The last `Receive.LoadEntry` conjunct (`Pid1Entries.LoadEntryKey`): at LOAD's entry the
32-byte key at 0x451040 is `sk` of the received draws (`Pid1Entries.loadEntry_holds`). -/
theorem loadEntryKey {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fb8) :
    ∃ key, key.size = 32 ∧ bytesAt s 0x451040 key ∧ sk (rxAt installed h) = some key := by
  obtain ⟨key, _, size, _, bytes, _, _, _, _, _, _, found⟩ :=
    Pid1Entries.loadEntry_holds inv sel pc
  exact ⟨key, size, bytes, found⟩

/-- The ECDH scalar is LOAD's entry key, a valid P-256 secret, carried along
LOAD's caller and arm (`Sub.CryptoLate.agreement_scalar`). The peer copy is
`agreementPeer_at`. -/
theorem agreementCopies {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402288) :
    (∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) ∧ CopiedPeer h s :=
  ⟨Sub.CryptoLate.agreement_scalar transfers switchBounds handlers ownFrames loadEntryKey inv sel pc,
   agreementPeer_at reached_machineInv transfers switchBounds handlers (ownFrames inv) inv sel pc⟩

private theorem firstScalarAtSetup {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4017f0) : CopiedScalar h s 0x447a50 := by
  apply scalarAtPublicSetupOfClear reached_machineInv transfers switchBounds _ inv sel pc
  intro hist t c prior active ip
  exact scalarClearEntry reached_machineInv transfers switchBounds handlers
    (scalarCopyR13_of_drawReturn reached_machineInv transfers switchBounds handlers drawReturnR13 ownFrames)
    (ownFrames prior) prior active ip

private noncomputable def firstSetup := callBlocks[4]'(by decide +kernel)

open CryptoBridge Receive in
set_option maxRecDepth 8192 in
private theorem setupKeepsScalar (j : Fin firstSetup.steps) {h s i u es}
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = firstSetup.pc j.val)
    (run : Engine.step P s (.run i) = .next u es) : KernelTables s u ∧
    ∀ n < 32, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n) := by
  let stores := localStores01.filter fun row => decide (row.offset + row.width ≤ 0x80 ∨ 0xa0 ≤ row.offset)
  have rows : ∀ k : Fin firstSetup.steps, (firstSetup.pc k.val).toNat ∈ stores.map DispatcherStore.pc ∨
      (firstSetup.pc k.val).toNat ∈ abiRegisterMoves.map RegisterMove.pc ∨ firstSetup.pc k.val = 0x401858 := by
    decide +kernel
  rcases rows j with store | move | lea
  · obtain ⟨row,mem,eq⟩ := List.mem_map.mp store
    obtain ⟨listed,apart⟩ := List.mem_filter.mp mem
    apply Receive.store_keeps_window (lo := 0x80) (len := 32) m sel row
      ((congrArg BitVec.toNat ip).trans eq.symm) _ (of_decide_eq_true apart) run
    exact List.mem_map_of_mem (by simp [dispatcherLocalStores,listed])
  · obtain ⟨row,mem,eq⟩ := List.mem_map.mp move
    have ext := (Receive.move_keeps m sel row mem ((congrArg BitVec.toNat ip).trans eq.symm) run).2.1
    exact ⟨by unfold KernelTables; rw [ext],fun _ _ => by simp only [Control.gateByte,ext]⟩
  · obtain ⟨_,_,_,_,ext⟩ := LoadOp.step m sel 0x401858 (.leaR64 0x48 0 (.sib 4 none 0 (.d32 0x80)))
      (by decide +kernel) (ip.trans lea) trivial run
    change u.external = s.external at ext
    exact ⟨by unfold KernelTables; rw [ext],fun _ _ => by simp only [Control.gateByte,ext]⟩

theorem firstPublicScalar {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40191a) : CopiedScalar h s 0x447a50 := by
  refine (historyField_of_path_steps_when (b := firstSetup.path) (fun _ => True) (fun _ => trivial)
    (fun _ => crypto_caller_of_transfers (b := firstSetup) (List.getElem_mem ..) transfers)
    0 (fun _ hist t => CopiedScalar hist t 0x447a50) (by decide +kernel)
    (fun e view ok => ValidatorSite.Copied.quiet (k := .scalar) ok [e] view) ?_
    trivial inv (k := firstSetup.steps) (by decide +kernel) (Nat.le_refl _)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es v _ prior active ip prev run after _
  obtain ⟨tables,keep⟩ := setupKeepsScalar j prior.endpoint.refined.machine active ip run
  have source : CopiedScalar hist t 0x447a50 := by
    by_cases start : j.val = 0
    · rw [start] at ip
      exact firstScalarAtSetup prior active ip
    · exact prev (by omega)
  have activeU : Control.selected u := by unfold Control.selected; rw [tables]; exact active
  refine ⟨tables,ValidatorSite.Copied.append (k := .scalar) source [_] ?_⟩
  intro b size bytes
  apply Receive.bytesAt_of_gateBytes after.endpoint.refined.machine activeU
  intro n
  change b.size = 32 at size
  rw [keep n.val (size ▸ n.isLt)]
  exact Receive.gateByte_of_bytesAt bytes n.val n.isLt

section SecondPublic
open CryptoBridge Census LinuxUserProofs LinuxUserProofs.Bridge X86

private abbrev resultBand (pc : BitVec 64) := 0x40228d ≤ pc.toNat ∧ pc.toNat ≤ 0x402647

private theorem lastState {s u edges} (path : DispatcherPath s edges u) :
    s = u ∨ ∃ e ∈ edges, e.after = u := by
  induction path with
  | nil => exact Or.inl rfl
  | cons _ _ _ ih =>
    rcases ih with eq | ⟨e,mem,eq⟩
    · exact .inr ⟨_,List.mem_cons_self,eq⟩
    · exact .inr ⟨e,List.mem_cons_of_mem _ mem,eq⟩

/-- The ECDH call preserves the scalar of `agreementCopies`.
Its output, stack and arena are all disjoint from the 32-byte session slot. -/
private theorem scalarAcrossEcdh {h s i u es w} (live : Control.LiveCrypto h s)
    (act : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (band : resultBand u.RIP) :
    ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt u 0x451040 sk := by
  letI : Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨pre,call,tail,im,ret,split,issued,c,trace,inside,r,n,path,atR⟩ := live
  have form := c.cert.covered atR act.1
  have done : Done pid1 c.boundary c.watch c.final u := by
    cases path with
    | last last =>
      obtain ⟨_,own,done⟩ := c.cert.finish atR act.1 form last i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans own.step)
      exact done
    | next first rest =>
      obtain ⟨_,own,next⟩ := c.cert.advance atR act.1 form first i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans own.step)
      have cur := ((c.ownFrame atR own).tables.project KernelData.current (fun _ _ => rfl)).trans act.1
      obtain ⟨_,⟨off,bound,whereAt,_,_⟩,_⟩ := c.formBytes (c.cert.covered next cur)
      rw [(c.active next cur).1.rip] at whereAt
      have away : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
        cases im <;> decide +kernel
      change u.RIP.toNat = im.text.base + off at whereAt
      obtain ⟨lo,hi⟩ := band
      omega
  have returned := (congrArg BitVec.toNat done.pc).trans c.returnPC
  have targets : ∀ row ∈ ReleasePC.cryptoCalls, 0x40228d ≤ row.2.2 ∧ row.2.2 ≤ 0x402647 →
      row.1 = 0x402288 ∧ row.2.1 = 0x1067c0 := by decide +kernel
  obtain ⟨pc,entry⟩ := targets _ issued.call (returned ▸ band)
  have image : im = .p256 := by
    obtain ⟨wrapper,text,loc⟩ := issued.image
    change call.after.RIP.toNat = 0x1067c0 at entry
    rw [entry,text] at loc
    cases im with
    | p256 => rfl
    | aesGcm => change 0x1067c0 = 0x30000000 + wrapper.offset at loc; omega
    | hkdf => change 0x1067c0 = 0x20000000 + wrapper.offset at loc; omega
  subst im
  obtain ⟨v,arch⟩ := after.prefix pre.length call (by simp [split])
  have prior : Invariant installed pre call.before v := by simpa [split] using arch
  have active := CallSetup.active issued
  have regs := (point_prefix_at_call .agreement transfers prior active pc).registers prior issued
  have out : CryptoImage.p256.output call.after = (0x447bb0,73) :=
    Prod.ext regs.output regs.capacity
  have sp : reg call.before .rsp = 0x4479d0 := by
    rw [(call_stack prior.endpoint.refined.machine issued).1]
    simp [show call.before.RIP = 0x402288 from BitVec.toNat_inj.mp pc]
  have stack := issued.stack
  change reg call.after .rsp + 8 = reg call.before .rsp at stack
  have apart : ∀ j < 32, ¬ c.wrapper.writeFootprint (CryptoImage.p256.output call.after)
      (reg call.after .rsp) (reg call.before .rsp) (0x451040+j) := by
    intro j bound
    rw [out,sp,show reg call.after .rsp = 0x4479c8 by omega]
    apply Receive.crypto_outside_footprint (outHi := 0x447bf9) <;> omega
  let last : Edge := ⟨s,.run i,u,es⟩
  have frame := c.caller_memory_until_return (Refined.soloAtCryptoCall prior issued)
    (acceptedEdges_snoc trace step) 0x451040 32 (by decide) apart
  have memoryEq : memory u pid1 0x451040 32 = memory call.after pid1 0x451040 32 := by
    rcases frame with ⟨keep,_⟩ | ⟨front,rest,z,hist,part,back,keep⟩
    · exact keep.2
    · have selZ := back.user.choose.selected
      rcases lastState part with eq | ⟨e,mem,eq⟩
      · subst z
        exact (c.inside c.entry selZ ⟨back.pc,back.sp⟩).elim
      · have member : e ∈ tail ++ [last] := hist ▸ List.mem_append_left _ mem
        rcases List.mem_append.mp member with earlier | final
        · exact (inside e earlier (eq ▸ selZ) (eq ▸ ⟨back.pc,back.sp⟩)).elim
        · obtain rfl := List.mem_singleton.mp final
          change u = z at eq
          rw [eq]
          exact keep.2
  obtain ⟨b,valid,size,bytes⟩ := (agreementCopies prior active (BitVec.toNat_inj.mp pc)).1
  refine ⟨b,valid,size,?_⟩
  have pushed := call_preserves_buffer prior.endpoint.refined.machine issued (by omega)
    (by omega) bytes
  simpa only [bytesAt,size,memoryEq] using pushed

open WriteCensus

private def belowScalar : WriteKind → Bool
  | .none => true
  | .const addr width => decide (addr.toNat + width ≤ 0x451040)
  | _ => false

private def resultRows := W4011a0P04.entries.filter (fun row => belowScalar row.2)

set_option maxRecDepth 32768 in
private theorem resultPredecessors : ProvableZdr.Gate.Proof.Census.All.allEntries.all (fun row =>
    !(rowTargets row.1 row.2).any (fun p => decide (resultBand p)) ||
      (decide (resultBand row.1) && (resultRows.map Prod.fst).contains row.1)) = true := by
  decide +kernel

private theorem resultSource {row target} (mem : row ∈ ProvableZdr.Gate.Proof.Census.All.allEntries)
    (hit : target ∈ rowTargets row.1 row.2) (band : resultBand target) :
    resultBand row.1 ∧ row.1 ∈ resultRows.map Prod.fst := by
  have yes : (rowTargets row.1 row.2).any (fun p => decide (resultBand p)) = true :=
    List.any_eq_true.mpr ⟨_,hit,decide_eq_true band⟩
  simpa only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
    using List.all_eq_true.mp resultPredecessors row mem

private theorem resultStep {h s w i u es} (prior : Invariant installed h s w) (act : Control.selected s)
    (site : s.RIP ∈ resultRows.map Prod.fst) (step : Engine.step P s (.run i) = .next u es) :
    ∀ j < 32, Control.gateByte u (0x451040+j) = Control.gateByte s (0x451040+j) := by
  obtain ⟨⟨pc,wk⟩,listed,ip⟩ := List.mem_map.mp site
  obtain ⟨mem,away⟩ := List.mem_filter.mp listed
  intro j hj
  apply (W4011a0P04.write_region _ mem prior act ip.symm step).1
  change belowScalar wk = true at away
  cases wk <;> simp only [belowScalar,decide_eq_true_eq,Bool.false_eq_true] at away <;> try contradiction
  case none => exact id
  case const addr width =>
    rintro ⟨n,hn,eq⟩
    have small : n < 2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (show addr.toNat + n < 2^64 by omega)] at eq
    omega

private theorem resultContinuation {h f} (mem : f ∈ callStack h) (band : resultBand f.continuation) :
    f.continuation = 0x40228d := by
  obtain ⟨_,_,_,_,_,len⟩ := callStack_origin mem
  obtain ⟨row,listed,ip,size⟩ := gateCallSite_of_length len
  let next (r : GateCallSite) := r.pc.add (BitVec.ofNat 64 r.form.length)
  have checked : gateCallSites.all (fun r => !decide (resultBand (next r)) || next r == 0x40228d) = true := by
    decide +kernel
  have pc : f.continuation = next row := by simp only [CallFrame.continuation,ip,←size,next]
  have fact := List.all_eq_true.mp checked row listed
  rw [pc] at band ⊢
  simpa [decide_eq_true band] using fact

/-- Reconstruct the ECDH return and carry its archived scalar through both result
branches, the stack clears, and the second public-key argument setup. -/
private theorem resultScalar {h s w} (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → resultBand ctx.RIP →
      Solo pid1 s ∧ Sub.CryptoLate.ScalarValid s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    intro ctx seen band
    have ip := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry (boot_pid1_process loaded).2 ctx seen
    exact ((by decide : ¬ resultBand 0x400000) (ip ▸ band)).elim
  | @snoc hist src d u es _ step ih =>
    intro ctx seen band
    let e : Edge := ⟨src,d,u,es⟩
    obtain ⟨v,arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
    by_cases own : ∃ i, d = .run i ∧ Control.selected src
    · obtain ⟨i,rfl,act⟩ := own
      rcases pid1_run_row_or_syscall prior act step with row | ⟨task,entry,found,phase,_⟩
      case inr => simp [Control.scrubContext,found,phase,bind,Option.bind] at seen
      have activeU : Control.selected u := ⟨row.current.trans act.1,by rw [row.task]; exact act.2⟩
      obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext activeU.1 activeU.2))
      change resultBand u.RIP at band
      refine ⟨dispatcher_solo inv.endpoint activeU ?_,?_⟩
      · obtain ⟨lo,hi⟩ := band
        unfold ChildWindow ReleasePC.parentStart ReleasePC.overflowCleanup ReleasePC.noChild
        omega
      rcases prior.endpoint.refined.machine.control act with gate | live
      · have arrived := parentAt_selected activeU
        rcases gateSourceProperty_or_return switchBounds (fun p => resultBand p ∧ p ∈ resultRows.map Prod.fst)
            prior gate act step arrived (fun _ mem hit => resultSource mem hit band) with ⟨within,site⟩ | ⟨ret,word⟩
        · have old := (ih prior _ (Control.activeContext act.1 act.2) within).2
          exact old.of_gateBytes inv.endpoint.refined.machine activeU (resultStep prior act site step)
        · obtain ⟨f,older,head,top,saved⟩ := ownFrames inv (pre := hist) (tail := []) rfl act ret
          have land := (saved.stackTop_eq act top).symm.trans word
          have pc := land.symm.trans (resultContinuation (head ▸ List.mem_cons_self) (land ▸ band))
          rw [pc] at arrived
          exact (gateRet_not_cryptoContinuation (pc := 0x402288) (dst := 0x1067c0) prior act ret step
            arrived head top saved (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide)).elim
      · exact scalarAcrossEcdh live act step inv band
    · have kept := (nonPid1Frame_step handlers prior (reached_machineInv prior) step
          (fun i eq act => own ⟨i,eq,act⟩)).1
      rcases kept.visible ctx seen with same | ⟨task,entry,val,found,held,rfl⟩
      · obtain ⟨solo,old⟩ := ih prior ctx same band
        obtain view | bad := solo.interleaving (fun _ _ => False)
          (fun i eq _ => own ⟨i,eq,Receive.selected_of_solo solo⟩) step
        · exact ⟨view.solo solo,old.of_sameView view⟩
        · exact bad.elim
      · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries
          ((reached_machineInv prior).pid1Ctx.2 task found) held
        change resultBand entry.returnPoint.rip at band
        rw [ret] at band
        have checked : syscallPCs.all (fun p => !decide (resultBand (p.add 2))) = true := by decide +kernel
        have no := List.all_eq_true.mp checked site regs.site
        rw [decide_eq_true band] at no
        contradiction

theorem secondPublicScalar {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402647) : ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk :=
  (resultScalar inv _ (Control.activeContext sel.1 sel.2) (by change resultBand s.RIP; rw [pc]; decide)).2

end SecondPublic

theorem weightsSource : WeightsBlockSource := by
  intro h s w inv sel pc
  have frames : FramesAt h := ownFrames inv
  exact weightsSource_at FramesAt (fun f => f.prefix) reached_machineInv switchBounds
    (weightsSession_at reached_machineInv transfers switchBounds handlers) frames inv sel pc

theorem loadDispatchBounded : Receive.LoadArrivalBounded :=
  Receive.loadArrivalBounded_of_switch reached_machineInv switchBounds

theorem publicSession : PublicSessionScalar := by
  intro h s w inv sel pc
  have frames : FramesAt h := ownFrames inv
  exact publicSession_at reached_machineInv transfers
    (Receive.loadSession_of_machine reached_machineInv transfers loadDispatchBounded) switchBounds
    handlers frames inv sel pc

theorem recordStart : RecordStart :=
  recordStart_of_machine reached_machineInv transfers switchBounds

theorem readySession : ReadySession :=
  readySession_of_machine reached_machineInv transfers switchBounds

theorem publicKey : AtCall publicOp :=
  ⟨Sub.CryptoLate.callSetup_publicKey_of_valid reached_machineInv transfers Crypto.secretKeyFromBytesAtCall
    p256Certificate publicSession firstPublicScalar secondPublicScalar, Crypto.publicKey⟩

/-- Both public-key callers use the validated scalar at their own call site.
The second descriptor's session pointer is reconstructed from this history. -/
theorem publicKeyOn {h : List Edge} (frames : FramesAt h) : AtCallOn h publicOp := by
  refine ⟨?_,Crypto.publicKey⟩
  rintro pre rest rfl
  have beforeCall : FramesAt pre := @FramesAt.prefix pre rest frames
  apply callSetup_publicKey_at_of_callers
  refine Sub.CryptoLate.public_callers_at_of_valid transfers ?_ Crypto.secretKeyFromBytesAtCall p256Certificate ?_ ?_
  · rintro path tail s w rfl inv sel pc
    exact publicSession_at reached_machineInv transfers
      (Receive.loadSession_of_machine reached_machineInv transfers loadDispatchBounded) switchBounds
      handlers (@FramesAt.prefix path tail beforeCall) inv sel pc
  · intro s w inv sel pc
    exact ⟨(reached_machineInv inv).pid1Ctx.df sel,first_public_pointer transfers inv sel pc,firstPublicScalar inv sel pc⟩
  · intro s w inv sel pc
    exact ⟨(reached_machineInv inv).pid1Ctx.df sel,secondPublicScalar inv sel pc⟩

theorem publicKey_of_frames (live : Coverage.Pid1LiveFramesOwn) (ret : Receive.Pid1RetAlignedOwn) :
    AtCall publicOp := by
  refine ⟨?_,Crypto.publicKey⟩
  intro h e r w reach inv
  exact (publicKeyOn (FramesAt.of_own live ret inv)).1 (pre := h) (rest := [])
    (List.append_nil h).symm reach inv

theorem sec1Decode : AtCall sec1Op :=
  ⟨GateContract.callSetup_sec1Decode_of reached_machineInv transfers
    (Receive.loadSession_of_machine reached_machineInv transfers loadDispatchBounded), Crypto.sec1Decode⟩

theorem agreementSession_of_frames (live : Coverage.Pid1LiveFramesOwn)
    (ret : Receive.Pid1RetAlignedOwn) : AgreementSession := by
  intro h s w inv sel pc
  exact agreementSession_at reached_machineInv transfers
    (Receive.loadSession_of_machine reached_machineInv transfers loadDispatchBounded) switchBounds
    handlers (FramesAt.of_own live ret inv) inv sel pc

theorem agreementSession : AgreementSession :=
  agreementSession_of_frames ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn

theorem ecdh : AtCall ecdhOp :=
  ⟨Sub.CryptoLate.callSetup_ecdh_of_valid reached_machineInv transfers p256Certificate agreementSession
    sec1Decode agreementCopies, Crypto.ecdh⟩

theorem ecdhOn_of_scalar {h : List Edge} (frames : FramesAt h)
    (scalar : ∀ {pre rest s w}, h = pre ++ rest → Invariant installed pre s w → Control.selected s →
      s.RIP = 0x402288 → ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) :
    AtCallOn h ecdhOp := by
  refine ⟨?_,Crypto.ecdh⟩
  rintro pre rest rfl
  have beforeCall : FramesAt pre := @FramesAt.prefix pre rest frames
  apply callSetup_ecdh_at_of_callers
  refine Sub.CryptoLate.ecdh_callers_at_of_valid transfers ?_ sec1Decode p256Certificate ?_
  · rintro path tail s w rfl inv sel pc
    exact agreementSession_at reached_machineInv transfers
      (Receive.loadSession_of_machine reached_machineInv transfers loadDispatchBounded) switchBounds
      handlers (@FramesAt.prefix path tail beforeCall) inv sel pc
  · intro s w inv sel pc
    exact ⟨(reached_machineInv inv).pid1Ctx.df sel,scalar rfl inv sel pc,
      agreementPeer_at reached_machineInv transfers switchBounds handlers beforeCall inv sel pc⟩

theorem ecdhOn {h : List Edge} (frames : FramesAt h) : AtCallOn h ecdhOp :=
  ecdhOn_of_scalar frames (fun _ inv sel pc => (agreementCopies inv sel pc).1)

theorem ecdh_of_frames (live : Coverage.Pid1LiveFramesOwn) (ret : Receive.Pid1RetAlignedOwn) :
    AtCall ecdhOp := by
  refine ⟨?_,Crypto.ecdh⟩
  intro h e r w reach inv
  exact (ecdhOn (FramesAt.of_own live ret inv)).1 (pre := h) (rest := []) (List.append_nil h).symm reach inv

theorem labeledExtract : AtCall extractOp :=
  ⟨GateContract.callSetup_labeledExtract_of reached_machineInv transfers, Crypto.labeledExtract⟩

theorem labeledExpand : AtCall expandOp :=
  ⟨GateContract.callSetup_labeledExpand_of reached_machineInv transfers expandSavedPointers, Crypto.labeledExpand⟩

theorem gcmOpen : AtCall openOp :=
  ⟨GateContract.callSetup_gcmOpen_of reached_machineInv transfers weightsSource recordStart, Crypto.gcmOpen⟩

theorem gcmOpen_of_frames (live : Coverage.Pid1LiveFramesOwn) (ret : Receive.Pid1RetAlignedOwn) :
    AtCall openOp := by
  refine ⟨?_,Crypto.gcmOpen⟩
  intro h e r w reach inv
  exact openSetup_at_frames reached_machineInv transfers switchBounds handlers recordStart
    (FramesAt.of_own live ret inv) reach inv

theorem gcmSeal : AtCall sealOp :=
  ⟨GateContract.callSetup_gcmSeal_of reached_machineInv transfers readySession replySealBuffers, Crypto.gcmSeal⟩

end ProvableZdr.Gate.Proof.Crypto.LateCalls
