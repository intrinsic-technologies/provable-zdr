import ProvableZdr.Gate.Proof.Sub.CryptoLate.LoadCallerTrace
import ProvableZdr.Gate.Contracts.CallSetup.PublicPointer
import ProvableZdr.Gate.Contracts.CallSetup.PointWordCallers
import ProvableZdr.Gate.Contracts.CallSetup.PeerSource
import ProvableZdr.Gate.Contracts.CallSetup.AgreementPeer
import ProvableZdr.Gate.Contracts.CallSetup.AgreementSessionMachine
import ProvableZdr.Gate.Contracts.CallSetup.PublicSessionMachine
import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyRegister
import ProvableZdr.Gate.Contracts.CallSetup.ScalarClear
import ProvableZdr.Gate.Contracts.Receive.LoadPublic
import ProvableZdr.Gate.Contracts.Receive.LoadAgreement
import ProvableZdr.Gate.Contracts.Receive.LoadCryptoStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.CallerMemory
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P04

/-! # The public-key and ECDH caller obligations on one history

The late chains of `Crypto.LateCallProofs` (`agreementCopies`, `firstPublicScalar`,
`secondPublicScalar`, `publicKeyOn`, `ecdhOn`) are instantiated there with the history
induction's global premises. Here they take a prefix-closed history predicate `Q` with
`LateFacts Q` and their site premises as functions of `Q` at the earlier states, so that a step
of the history induction can instantiate them from its carried source facts
(`Crypto.LateCalls.publicKeyAt` / `ecdhAt`). The callers read the classified edges of the history
(`_on`) and the SEC1 decoder setup at its prefixes (`AtCallOn`). -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser CallSetup ProvableZdr.Gate.Proof.Crypto

/-- `sk` returns a 32-byte input that decodes as a P-256 secret. -/
theorem sk_valid {rx : Received} {key : ByteArray} (found : sk rx = some key) :
    (Hpke.publicKey key).isSome ∧ key.size = 32 := by
  unfold sk at found
  obtain ⟨b,mem,eq⟩ := List.exists_of_findSome?_eq_some found
  cases dec : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b with
  | none => simp [dec] at eq
  | some d =>
    have same : b = key := by simpa [dec] using eq
    subst same
    have size : (b.size == 32) = true := List.all_eq_true.mp List.all_takeWhile b mem
    refine ⟨?_,by simpa using size⟩
    simp [Hpke.publicKey, Standards.SECG.ECC.Keys.publicKey, dec]


/-! ### The ECDH scalar -/

/-- The ECDH scalar is LOAD's entry key, a valid P-256 secret, carried along LOAD's caller and
arm, on a prefix-closed history predicate. -/
theorem agreement_scalar_when {Q : List Edge → Prop} (L : LateFacts Q) (kept : Receive.Pid1VisibleKept)
    (handlers : Census.Pid1HandlerPremises) (frames : ∀ {h}, Q h → Census.FramesAt h)
    (mainRsp : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      s.RIP = 0x400fce → s.regValue .rsp = 0x44bfa0)
    (keyAt : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 →
      ∃ key, key.size = 32 ∧ bytesAt s 0x451040 key ∧ sk (rxAt installed h) = some key)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x402288) :
    ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk := by
  have copy {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s)
      (pc : s.RIP = 0x400fb8) : ScalarValid s := by
    obtain ⟨key,size,bytes,found⟩ := keyAt q inv sel pc
    exact ⟨key,(sk_valid found).1,size,bytes⟩
  have entry {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s)
      (pc : s.RIP = 0x401dcc) : ScalarValid s :=
    load_arm_scalar_when L kept mainRsp copy q inv sel pc
  exact (band_scalar_when L handlers frames entry h.length (Nat.le_refl _) q inv _
    (Control.activeContext sel.1 sel.2) (by change loadBand s.RIP; rw [pc]; decide)).2

/-! ### Caller obligations on one history -/

theorem ecdh_callers_at_on {h} (transfers : PriorTransfers h) (session : AgreementSessionOn h)
    (decoder : AtCallOn h sec1Op) (image : ImageCertificate .p256)
    (copies : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402288 →
      s.RFLAGS.DF = 0 ∧ (∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) ∧
        CopiedPeer h s) : EcdhCallersAt h := by
  intro s w inv sel pc
  have agreement : s.RIP.toNat = PointSite.agreement.pc := congrArg BitVec.toNat pc
  obtain ⟨df,⟨sk,valid,len,bytes⟩,pk⟩ := copies inv sel pc
  have hist := point_prefix_at_call_on .agreement transfers inv sel agreement
  have heap := PointWord.at_call_on (.heap .agreement) transfers inv sel agreement
  obtain ⟨pk,n,read,accepted⟩ := pk.accepted_on decoder image inv
  exact ⟨hist,⟨df,heap,agreement_descriptor_words_on session inv sel
    (Receive.agreement_descriptors_on transfers inv sel pc)⟩,sk,pk,len,n,bytes,read,valid,accepted⟩

theorem public_callers_at_on {h} (transfers : PriorTransfers h) (session : PublicSessionScalarOn h)
    (scalar : AtCall secretOp) (image : ImageCertificate .p256)
    (first : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40191a →
      s.RFLAGS.DF = 0 ∧ Control.frameWord s 0x447aa0 0x447a50 ∧ CopiedScalar h s 0x447a50)
    (second : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402647 →
      s.RFLAGS.DF = 0 ∧ ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) :
    PublicKeyCallersAt h := by
  intro s w inv sel sites
  have pcs : s.RIP.toNat = 0x40191a ∨ s.RIP.toNat = 0x402647 := by simpa [publicOp] using sites
  rcases pcs with firstPC | secondPC
  · have pc : s.RIP = 0x40191a := BitVec.toNat_inj.mp firstPC
    obtain ⟨df,ptr,copy⟩ := first inv sel pc
    refine ⟨.firstPublic,.inl rfl,firstPC,point_prefix_at_call_on .firstPublic transfers inv sel firstPC,
      ⟨df,PointWord.at_call_on (.heap .firstPublic) transfers inv sel firstPC,?_⟩,copy.accepted scalar image inv⟩
    intro i
    obtain rfl : i = ⟨0,by decide⟩ := Fin.ext (by have lim : i.val < 1 := i.isLt; change i.val = 0; omega)
    exact ⟨ptr,PointWord.at_call_on .publicLength transfers inv sel firstPC⟩
  · have pc : s.RIP = 0x402647 := BitVec.toNat_inj.mp secondPC
    obtain ⟨df,valid⟩ := second inv sel pc
    exact ⟨.secondPublic,.inr rfl,secondPC,point_prefix_at_call_on .secondPublic transfers inv sel secondPC,
      ⟨df,PointWord.at_call_on (.heap .secondPublic) transfers inv sel secondPC,
        public_descriptor_words_on session inv sel (Receive.public_descriptors_on transfers inv sel pc)⟩,
      valid⟩

/-! ### The first public-key scalar -/

/-- The scalar copy at the first public-key setup, from the clear entry and the draw return. -/
theorem firstScalarAtSetup_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Census.Pid1HandlerPremises)
    (draw : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401458 →
      s.regValue .r13 = 0x447bb8)
    (own : ∀ {h}, Q h → FramesAt h)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4017f0) : CopiedScalar h s 0x447a50 :=
  scalarAtPublicSetupOfClear_when L
    (fun q prior active ip => scalarClearEntry_when L handlers
      (fun q _ inv sel pc => scalarCopyR13_of_drawReturn_when L handlers draw own q inv sel pc)
      q (own q) prior active ip) q inv sel pc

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

/-- The validated scalar at the first public-key CALL, on a prefix-closed history predicate. -/
theorem firstPublicScalar_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Census.Pid1HandlerPremises)
    (draw : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401458 →
      s.regValue .r13 = 0x447bb8)
    (own : ∀ {h}, Q h → FramesAt h)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x40191a) : CopiedScalar h s 0x447a50 := by
  refine (historyField_of_path_steps_when (b := firstSetup.path) Q (fun q => L.trunc q)
    (fun q prior => (L.past q).caller prior (b := firstSetup) (List.getElem_mem ..))
    0 (fun _ hist t => CopiedScalar hist t 0x447a50) (by decide +kernel)
    (fun e view ok => ValidatorSite.Copied.quiet (k := .scalar) ok [e] view) ?_
    q inv (k := firstSetup.steps) (by decide +kernel) (Nat.le_refl _)
    ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  intro j _ hist t c i u es v qh prior active ip prev run after _
  obtain ⟨tables,keep⟩ := setupKeepsScalar j prior.endpoint.refined.machine active ip run
  have source : CopiedScalar hist t 0x447a50 := by
    by_cases start : j.val = 0
    · rw [start] at ip
      exact firstScalarAtSetup_when L handlers draw own qh prior active ip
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

/-- The ECDH call preserves the scalar it had at its CALL (`origin`).
Its output, stack and arena are all disjoint from the 32-byte session slot. -/
private theorem scalarAcrossEcdh_on {h s i u es w} (transfers : PriorTransfers h) (live : Control.LiveCrypto h s)
    (act : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u w) (band : resultBand u.RIP)
    (origin : ∀ {pre call tail v}, h = pre ++ call :: tail → Invariant installed pre call.before v →
      Control.selected call.before → call.before.RIP = 0x402288 →
      ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt call.before 0x451040 sk) :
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
  have callTransfers : PriorTransfers pre := by rw [split] at transfers; exact PriorTransfers.prefix transfers
  have regs := (point_prefix_at_call_on .agreement callTransfers prior active pc).registers prior issued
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
  obtain ⟨b,valid,size,bytes⟩ := origin split prior active (BitVec.toNat_inj.mp pc)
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
private theorem resultScalar_when {Q : List Edge → Prop} (L : LateFacts Q)
    (handlers : Census.Pid1HandlerPremises) (frames : ∀ {h}, Q h → CallSetup.FramesAt h)
    (scalarAt : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x402288 →
      ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk)
    {h s w} (q : Q h) (inv : Invariant installed h s w) :
    ∀ ctx, Control.scrubContext s = some ctx → resultBand ctx.RIP →
      Solo pid1 s ∧ ScalarValid s := by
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
    have qs : Q hist := L.trunc q
    have mi : MachineInv src := (L.past q).last (e := e)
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
        rcases gateSourceProperty_or_return_at (fun p => resultBand p ∧ p ∈ resultRows.map Prod.fst)
            (L.bound qs prior act) prior gate act step arrived (fun _ mem hit => resultSource mem hit band) with ⟨within,site⟩ | ⟨ret,word⟩
        · have old := (ih qs prior _ (Control.activeContext act.1 act.2) within).2
          exact old.of_gateBytes inv.endpoint.refined.machine activeU (resultStep prior act site step)
        · obtain ⟨f,older,head,top,saved⟩ := frames q (pre := hist) (tail := []) rfl act ret
          have land := (saved.stackTop_eq act top).symm.trans word
          have pc := land.symm.trans (resultContinuation (head ▸ List.mem_cons_self) (land ▸ band))
          rw [pc] at arrived
          exact (gateRet_not_cryptoContinuation (pc := 0x402288) (dst := 0x1067c0) prior act ret step
            arrived head top saved (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide)).elim
      · exact scalarAcrossEcdh_on (L.past qs).1 live act step inv band
          (fun split old sel ip => scalarAt (L.cut qs split) old sel ip)
    · have kept := (nonPid1Frame_step handlers prior mi step
          (fun i eq act => own ⟨i,eq,act⟩)).1
      rcases kept.visible ctx seen with same | ⟨task,entry,val,found,held,rfl⟩
      · obtain ⟨solo,old⟩ := ih qs prior ctx same band
        obtain view | bad := solo.interleaving (fun _ _ => False)
          (fun i eq _ => own ⟨i,eq,Receive.selected_of_solo solo⟩) step
        · exact ⟨view.solo solo,old.of_sameView view⟩
        · exact bad.elim
      · obtain ⟨site,ret,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries
          (mi.pid1Ctx.2 task found) held
        change resultBand entry.returnPoint.rip at band
        rw [ret] at band
        have checked : syscallPCs.all (fun p => !decide (resultBand (p.add 2))) = true := by decide +kernel
        have no := List.all_eq_true.mp checked site regs.site
        rw [decide_eq_true band] at no
        contradiction

/-- The validated scalar at the second public-key CALL, on a prefix-closed history predicate. -/
theorem secondPublicScalar_when {Q : List Edge → Prop} (L : LateFacts Q)
    (handlers : Census.Pid1HandlerPremises) (frames : ∀ {h}, Q h → CallSetup.FramesAt h)
    (scalarAt : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x402288 →
      ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk)
    {h s w} (q : Q h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x402647) : ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk :=
  (resultScalar_when L handlers frames scalarAt q inv _ (Control.activeContext sel.1 sel.2)
    (by change resultBand s.RIP; rw [pc]; decide)).2

end SecondPublic

end ProvableZdr.Gate.Proof.Sub.CryptoLate
