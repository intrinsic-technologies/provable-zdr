import ProvableZdr.Gate.Census.CryptoStrictP256A
import ProvableZdr.Gate.Census.CryptoStrictP256B
import ProvableZdr.Gate.Census.CryptoStrictHkdfA
import ProvableZdr.Gate.Census.CryptoStrictHkdfB
import ProvableZdr.Gate.Census.CryptoStrictAes
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Certificates
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.Machine.Pid1PhaseDefs
import ProvableZdr.Gate.Proof.Machine.ProcessArch

/-! # DF, CoreView, and stack preservation across `Control.LiveCrypto` steps

Uses `KeepsCoreStep` to prove that every accepted PID-1 instruction step inside
a live crypto invocation (`Control.LiveCrypto h s`) preserves `coreView` (hence
`RFLAGS.DF`), `task? pid1`, `current`, and satisfies the exact stack-change
classification (either stays in crypto with `stackChange = .keep` or returns to
the matching crypto-call continuation `ret ≥ 0x4011a0` with `stackChange = .pop`
and caller RSP restored). -/

namespace ProvableZdr.Gate.Proof.Census.LiveCryptoDF

open Spec Spec.Gate X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge
open ProvableZdr.Gate.Proof.Census.KeepsCore
open ProvableZdr.Gate.Proof.Census.KeepsCore.Step
open ProvableZdr.Gate.CryptoBridge

expose_eqn ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.returnsToCaller as returnsToCaller_eq

/-! ### Combine the 5 verified slices -/

theorem p256_strictEligible {pc : Nat} {bytes : List UInt8} (site : Text.Site p256Text pc bytes) :
    strictEligible bytes = true ∧ bytes.length ≠ 0 ∧ bytes.length ≤ 15 := by
  apply strictEligible_of_check site
  intro i hi
  have hsz : p256Text.lengths.size ≤ (58 + 58) * 1024 := by decide +kernel
  by_cases hlt : i < 58 * 1024
  · exact p256_sliceA.atOffset i (Nat.zero_le _) hlt
  · exact p256_sliceB.atOffset i (Nat.le_of_not_gt hlt) (Nat.lt_of_lt_of_le hi hsz)

theorem hkdf_strictEligible {pc : Nat} {bytes : List UInt8} (site : Text.Site hkdfText pc bytes) :
    strictEligible bytes = true ∧ bytes.length ≠ 0 ∧ bytes.length ≤ 15 := by
  apply strictEligible_of_check site
  intro i hi
  have hsz : hkdfText.lengths.size ≤ (57 + 56) * 1024 := by decide +kernel
  by_cases hlt : i < 57 * 1024
  · exact hkdf_sliceA.atOffset i (Nat.zero_le _) hlt
  · exact hkdf_sliceB.atOffset i (Nat.le_of_not_gt hlt) (Nat.lt_of_lt_of_le hi hsz)

theorem aes_strictEligible {pc : Nat} {bytes : List UInt8} (site : Text.Site aesText pc bytes) :
    strictEligible bytes = true ∧ bytes.length ≠ 0 ∧ bytes.length ≤ 15 := by
  apply strictEligible_of_check site
  intro i hi
  have hsz : aesText.lengths.size ≤ 43 * 1024 := by decide +kernel
  exact aes_slice.atOffset i (Nat.zero_le _) (Nat.lt_of_lt_of_le hi hsz)

theorem crypto_strictEligible (im : CryptoImage) {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) :
    strictEligible bytes = true ∧ bytes.length ≠ 0 ∧ bytes.length ≤ 15 := by
  cases im with
  | p256 => exact p256_strictEligible site
  | hkdf => exact hkdf_strictEligible site
  | aesGcm => exact aes_strictEligible site

theorem reached_bounds {pc : Nat} (h : ReleasePC.reached pc = true) :
    0x400000 ≤ pc ∧ pc < 0x407000 := by
  unfold ReleasePC.reached ReleasePC.entry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, Classical.byContradiction fun hge => ?_⟩
  have hsz : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤ 448 := by
    decide +kernel
  have hout : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤
      (pc - 0x400000) / 64 := by omega
  have hnone : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[(pc - 0x400000) / 64]? = none :=
    Array.getElem?_eq_none hout
  have hbit := h.2
  rw [hnone] at hbit
  simp at hbit

theorem crypto_site_outside_gate (im : CryptoImage) {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) : pc < 0x400000 ∨ 0x407000 ≤ pc := by
  obtain ⟨i, bound, eqn, _, _⟩ := site
  cases im with
  | p256 =>
    change pc = 0x100000 + i at eqn
    have : p256Text.lengths.size < 0x300000 := by decide +kernel
    change i < p256Text.lengths.size at bound
    exact .inl (by omega)
  | hkdf => change pc = 0x20000000 + i at eqn; exact .inr (by omega)
  | aesGcm => change pc = 0x30000000 + i at eqn; exact .inr (by omega)

theorem crypto_site_not_reached (im : CryptoImage) {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) : ReleasePC.reached pc = false := by
  cases hr : ReleasePC.reached pc with
  | false => rfl
  | true =>
    exfalso
    have ⟨lo, hi⟩ := reached_bounds hr
    have hout := crypto_site_outside_gate im site
    omega

/-! ### Entry state right after a crypto `CALL` edge -/

private theorem cryptoCalls_checked :
    ReleasePC.cryptoCalls.all (fun row =>
      decide (0x400000 ≤ row.1 ∧ row.1 < 0x407000 ∧ row.1 ≠ 0x400083 ∧
        row.1 + 5 = row.2.2 ∧
        CallSetup.gateCallLength row.1 = some 5 ∧
        ReleasePC.reached row.2.2 = true ∧
        0x4011a0 ≤ row.2.2 ∧ row.2.2 < 0x407000)) = true := by decide +kernel

private theorem strictEligible_encodeCallRel32 (d : BitVec 32) :
    strictEligible (encodeCallRel32 d) = true := by
  simp [encodeCallRel32, immBytes, strictEligible, isScanPrefixB, plainNonFF]

private theorem user_phase_eq {p : Task.Phase} (h : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | contradiction

private theorem cryptoCall_after_state {pre : List Edge} {im : CryptoImage} {e : Edge} {ret : Nat}
    {prior : Cursor} (invPre : Invariant installed pre e.before prior)
    (call : CryptoCall im e ret) :
    Solo pid1 e.after ∧
    LinuxUserProofs.Platform.Translation.UserModeReady e.after ∧
    e.after.Current_Event = .No_Event := by
  obtain ⟨inputs, _, ord⟩ := call.run
  have hstepOrd : Engine.step P e.before (.run inputs) = .next e.after [] := ord.step
  obtain ⟨ref, refLookup, hrun⟩ := ord
  have hcur : e.before.external.current = some pid1 := ref.selected
  have htask : e.before.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := user_phase_eq ref.user
  have active : Control.selected e.before := ⟨hcur, by rw [htask]; exact ref.user⟩
  have hdom : ProcessDomain e.before.external none :=
    invPre.endpoint.refined.lifetime.atCall active.1 active.2 call.call
  have hsoloBefore : Solo pid1 e.before :=
    ⟨hcur, ⟨ref.task, htask, huser⟩, hdom.onlyTask, hdom.noExternalZombie invPre.endpoint.pid1Process⟩
  have hchk := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_checked _ call.call)
  obtain ⟨lo, hi, _, _, len5, _, _, _⟩ := hchk
  obtain ⟨row, _, ip, rlen⟩ := CallSetup.gateCallSite_of_length len5
  obtain ⟨_, _, _, tables, _⟩ := row.enter invPre.endpoint.refined.machine active ip hstepOrd
  have hsoloAfter : Solo pid1 e.after := hsoloBefore.of_tables tables
  obtain ⟨_, exactMem⟩ := row.effect invPre.endpoint.refined.machine active ip hstepOrd
  have hnp : e.after.external.backing.nextPage = e.before.external.backing.nextPage := by
    rw [exactMem]; exact applyWrites_nextPage e.before _
  have hmstep := run_first_step_of_nextPage hrun hnp
  have gate := invPre.endpoint.refined.machine.gateAt active lo hi
  have readyBefore := gate.ready (ip ▸ row.control.2.2) inputs
  have fetch := invPre.endpoint.refined.machine.fetch active row.encoded
  cases hform : row.form with
  | throughRip _ | throughR12 => simp [hform, CallSetup.CallForm.length] at rlen
  | relative d =>
    have fetch' : CodeIn (codeRange e.before.RIP (encodeCallRel32 d)) e.before := by
      rw [ip]; simpa [hform, CallSetup.CallForm.encoding] using fetch
    obtain ⟨codeAt, low⟩ := codeAt_of_codeIn fetch' (by simp [encodeCallRel32, immBytes])
      (by simp [encodeCallRel32, immBytes])
    have hreadyBefore : LinuxUserProofs.Platform.Translation.UserModeReady e.before := by
      letI : X86.Machine.Bindings := Platform.Profile.bindings inputs.tsc
      letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
      letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
      letI := memoryModel inputs.tsc inputs.pageFaultPresent
      exact ReadyToStep.model (s := e.before) readyBefore
    have heventBefore : e.before.Current_Event = .No_Event := by
      letI : X86.Machine.Bindings := Platform.Profile.bindings inputs.tsc
      letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
        ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := inputs.pageFaultPresent)⟩
      letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
      letI := memoryModel inputs.tsc inputs.pageFaultPresent
      exact readyBefore.ready.event
    have hreadyAtt : LinuxUserProofs.Platform.Translation.UserModeReady (attemptState e.before inputs.bits) :=
      userModeReady_of_coreView (s := e.before) rfl hreadyBefore
    have hcv := step_keepsCore_of_strictEligible inputs.tsc inputs.pageFaultPresent
      (attemptState e.before inputs.bits) e.after
      hreadyAtt heventBefore
      (encodeCallRel32 d) (strictEligible_encodeCallRel32 d) codeAt low hmstep
    have hcv' : coreView e.after = coreView e.before := hcv
    refine ⟨hsoloAfter, userModeReady_of_coreView hcv' hreadyBefore, ?_⟩
    exact (congrArg CoreView.currentEvent hcv').trans heventBefore

/-! ### Inductive walk along the `LiveCrypto` suffix -/

private theorem stackChange_keep_of_not_reached {k u : KernelState} {i : StepInputs} {es : List Event}
    (hk : ReleasePC.reached k.RIP.toNat = false) (hu : ReleasePC.reached u.RIP.toNat = false) :
    CallSetup.stackChange ⟨k, .run i, u, es⟩ = .keep := by
  have hne83 : k.RIP.toNat ≠ 0x400083 := by
    intro eq; rw [eq] at hk
    have : ReleasePC.reached 0x400083 = true := by decide +kernel
    rw [this] at hk; cases hk
  have hnotCall : CallSetup.gateCallLength k.RIP.toNat = none := by
    simp [CallSetup.gateCallLength, hk, guard, failure, Alternative.failure]
  unfold CallSetup.stackChange
  dsimp only
  split
  · simp [hne83, hnotCall, returnsToCaller_eq, hk, hu]
  · rfl

private theorem stackChange_keep_of_other {k u : KernelState} {d : Decision} {es : List Event}
    (other : Other pid1 k d) : CallSetup.stackChange ⟨k, d, u, es⟩ = .keep := by
  cases hd : d with
  | run i =>
    unfold CallSetup.stackChange
    dsimp only
    rw [ite_eq_right]
    intro ⟨sel, _⟩
    exact other i hd sel.1
  | _ => rfl

private theorem callStack_append_keep (pre : List Edge) (suffix : List Edge)
    (hkeep : ∀ x ∈ suffix, CallSetup.stackChange x = .keep) :
    CallSetup.callStack (pre ++ suffix) = CallSetup.callStack pre := by
  induction suffix generalizing pre with
  | nil => simp
  | cons x rest ih =>
    have h1 : pre ++ x :: rest = (pre ++ [x]) ++ rest := by simp
    rw [h1, ih (pre ++ [x]) (fun y hy => hkeep y (List.mem_cons_of_mem _ hy)),
      CallSetup.callStack_snoc, hkeep x (List.mem_cons_self ..)]
    rfl

private theorem liveCrypto_suffix_state [X86.Machine.Bindings] {im : CryptoImage} {e : Edge} {ret : Nat}
    (c : CertifiedInvocation im e ret)
    {k v : KernelState} {suffix : List Edge} {r : RamState} {m : Nat}
    (ram : LinuxUserProofs.Bridge.Path c.boundary m r c.final)
    (hlive : c.live r k)
    (hsolo : Solo pid1 k)
    (hready : LinuxUserProofs.Platform.Translation.UserModeReady k)
    (hevent : k.Current_Event = .No_Event)
    (edges : Edges pid1 (fun _ _ _ => True) k suffix v)
    (notRet : ∀ edge ∈ suffix, edge.after.external.current = some pid1 →
      ¬ (edge.after.RIP = c.boundary.rip ∧ edge.after.regValue .rsp = c.boundary.rsp)) :
    Solo pid1 v ∧
    LinuxUserProofs.Platform.Translation.UserModeReady v ∧
    v.Current_Event = .No_Event ∧
    (∀ edge ∈ suffix, CallSetup.stackChange edge = .keep) ∧
    ∃ r' m', LinuxUserProofs.Bridge.Path c.boundary m' r' c.final ∧ c.live r' v := by
  revert r m ram hlive hsolo hready hevent notRet
  induction edges with
  | nil =>
    intro r m ram hlive hsolo hready hevent _
    exact ⟨hsolo, hready, hevent, (fun _ h => nomatch h), r, m, ram, hlive⟩
  | @cons k d u es tail v step allow rest ih =>
    intro r m ram hlive hsolo hready hevent notRet
    have notRetHead := notRet ⟨k, d, u, es⟩ (List.mem_cons_self ..)
    have notRetTail : ∀ edge ∈ tail, edge.after.external.current = some pid1 →
        ¬ (edge.after.RIP = c.boundary.rip ∧ edge.after.regValue .rsp = c.boundary.rsp) :=
      fun edge hmem => notRet edge (List.mem_cons_of_mem _ hmem)
    by_cases own : ∃ i, d = .run i ∧ k.external.current = some pid1
    · obtain ⟨i, rfl, hcur⟩ := own
      have hform := c.cert.covered hlive hcur
      cases ram with
      | last hs =>
        exfalso
        obtain ⟨w, ord, done⟩ := c.cert.finish hlive hcur hform hs i
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
        exact notRetHead done.selected ⟨done.pc, done.sp⟩
      | next hs later =>
        obtain ⟨w, ord, hlive'⟩ := c.cert.advance hlive hcur hform hs i
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
        have hframe := c.ownFrame hlive ord
        have hsolo' : Solo pid1 u := hsolo.of_tables hframe.tables
        have hnp : u.external.backing.nextPage = k.external.backing.nextPage := by
          rw [hframe.exactMem]; exact applyWrites_nextPage k _
        obtain ⟨ref, _, hrun⟩ := ord
        have hmstep := run_first_step_of_nextPage hrun hnp
        obtain ⟨bytes, hsite, _⟩ := c.formBytes hform
        have hrip : r.RIP = k.RIP := (c.active hlive hcur).1.rip
        have hnotK : ReleasePC.reached k.RIP.toNat = false := by
          rw [← hrip]; exact crypto_site_not_reached im hsite
        have hcurU : u.external.current = some pid1 := by rw [hframe.tables]; exact hcur
        have hform' := c.cert.covered hlive' hcurU
        obtain ⟨bytes', hsite', _⟩ := c.formBytes hform'
        have hrip' : _ = u.RIP := (c.active hlive' hcurU).1.rip
        have hnotU : ReleasePC.reached u.RIP.toNat = false := by
          rw [← hrip']; exact crypto_site_not_reached im hsite'
        have hkeepHead : CallSetup.stackChange ⟨k, .run i, u, []⟩ = .keep :=
          stackChange_keep_of_not_reached hnotK hnotU
        have hfetch := c.fetch hlive hcur hsite
        obtain ⟨helig, hne, hle15⟩ := crypto_strictEligible im hsite
        obtain ⟨codeAt, low⟩ := codeAt_of_codeIn hfetch (by omega) (by omega)
        have hcv := step_keepsCore_of_strictEligible i.tsc i.pageFaultPresent
          (attemptState k i.bits) u
          (userModeReady_of_coreView (s := k) rfl hready) hevent
          bytes helig codeAt low hmstep
        have hcv' : coreView u = coreView k := hcv
        obtain ⟨hs', hr', he', hkeepTail, hrest⟩ := ih later hlive' hsolo'
          (userModeReady_of_coreView hcv' hready)
          ((congrArg CoreView.currentEvent hcv').trans hevent) notRetTail
        refine ⟨hs', hr', he', fun edge hmem => ?_, hrest⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact hkeepHead
        · exact hkeepTail edge htl
    · have other : Other pid1 k d := fun i hd hc => own ⟨i, hd, hc⟩
      have hsame : SameProcessView k u :=
        (hsolo.interleaving (fun _ _ => False) other step).elim id False.elim
      have hcv : coreView u = coreView k := by rw [hsame.cpu]
      have hlive' : c.live r u := c.cert.frame hlive other step (allow other)
      have hkeepHead : CallSetup.stackChange ⟨k, d, u, es⟩ = .keep :=
        stackChange_keep_of_other other
      obtain ⟨hs', hr', he', hkeepTail, hrest⟩ := ih ram hlive' (hsame.solo hsolo)
        (userModeReady_of_coreView hcv hready)
        ((congrArg CoreView.currentEvent hcv).trans hevent) notRetTail
      refine ⟨hs', hr', he', fun edge hmem => ?_, hrest⟩
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hkeepHead
      · exact hkeepTail edge htl

/-! ### Main exported theorems for `Control.LiveCrypto` -/

/-- Every accepted PID-1 run step inside `Control.LiveCrypto` preserves `coreView` (hence `RFLAGS.DF`),
`task? pid1`, `current`, and `KernelTables`, with empty event list. -/
theorem liveCrypto_step_core {h s w i u es}
    (inv : Invariant installed h s w) (hliveC : Control.LiveCrypto h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    Ordinary pid1 s i u ∧ es = [] ∧ KernelTables s u ∧ coreView u = coreView s ∧
    ReleasePC.reached s.RIP.toNat = false ∧
    ((ReleasePC.reached u.RIP.toNat = false ∧ (u.RIP.toNat < 0x400000 ∨ 0x407000 ≤ u.RIP.toNat)) ∨
      ∃ pre e suffix im ret, h = pre ++ e :: suffix ∧ CryptoCall im e ret ∧
        CallSetup.callStack h = ⟨e, 5⟩ :: CallSetup.callStack pre ∧
        (⟨e, 5⟩ : CallSetup.CallFrame).continuation = BitVec.ofNat 64 ret ∧
        (⟨e, 5⟩ : CallSetup.CallFrame).slot + 8 = e.before.regValue .rsp ∧
        u.RIP = BitVec.ofNat 64 ret ∧ u.regValue .rsp = e.before.regValue .rsp ∧
        ReleasePC.reached ret = true ∧ 0x4011a0 ≤ ret ∧ ret < 0x407000) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨pre, e, suffix, im, ret, hsplit, call, c, edges, notRet, _, _, _, _⟩ := hliveC
  have hget : h[pre.length]? = some e := by rw [hsplit]; simp
  obtain ⟨prior, invPre⟩ := inv.prefix pre.length e hget
  rw [hsplit, List.take_left] at invPre
  obtain ⟨hsolo0, hready0, hevent0⟩ := cryptoCall_after_state invPre call
  obtain ⟨_, hready, hevent, hkeepSuffix, r, m, ram, hlive⟩ :=
    liveCrypto_suffix_state c c.path c.entry hsolo0 hready0 hevent0 edges notRet
  have hcur : s.external.current = some pid1 := active.1
  have hform := c.cert.covered hlive hcur
  obtain ⟨bytes, hsite, _⟩ := c.formBytes hform
  have hrip : r.RIP = s.RIP := (c.active hlive hcur).1.rip
  have hnotReachedS : ReleasePC.reached s.RIP.toNat = false := by
    rw [← hrip]; exact crypto_site_not_reached im hsite
  obtain ⟨helig, hne, hle15⟩ := crypto_strictEligible im hsite
  have hfetch := c.fetch hlive hcur hsite
  obtain ⟨codeAt, low⟩ := codeAt_of_codeIn hfetch (by omega) (by omega)
  cases ram with
  | next hs later =>
    obtain ⟨w', ord, hlive'⟩ := c.cert.advance hlive hcur hform hs i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have hframe := c.ownFrame hlive ord
    have hnp : u.external.backing.nextPage = s.external.backing.nextPage := by
      rw [hframe.exactMem]; exact applyWrites_nextPage s _
    obtain ⟨ref, hliveRef, hrun⟩ := ord
    have hmstep := run_first_step_of_nextPage hrun hnp
    have hcv : coreView u = coreView s :=
      step_keepsCore_of_strictEligible i.tsc i.pageFaultPresent
        (attemptState s i.bits) u (userModeReady_of_coreView (s := s) rfl hready)
        hevent bytes helig codeAt low hmstep
    have hcurU : u.external.current = some pid1 := by rw [hframe.tables]; exact hcur
    have hform' := c.cert.covered hlive' hcurU
    obtain ⟨bytes', hsite', _⟩ := c.formBytes hform'
    have hrip' : _ = u.RIP := (c.active hlive' hcurU).1.rip
    have hnotReachedU : ReleasePC.reached u.RIP.toNat = false := by
      rw [← hrip']; exact crypto_site_not_reached im hsite'
    have houtU : u.RIP.toNat < 0x400000 ∨ 0x407000 ≤ u.RIP.toNat := by
      rw [← hrip']; exact crypto_site_outside_gate im hsite'
    exact ⟨⟨ref, hliveRef, hrun⟩, rfl, hframe.tables, hcv, hnotReachedS, .inl ⟨hnotReachedU, houtU⟩⟩
  | last hs =>
    obtain ⟨w', ord, done⟩ := c.cert.finish hlive hcur hform hs i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have hframe := c.ownFrame hlive ord
    have hnp : u.external.backing.nextPage = s.external.backing.nextPage := by
      rw [hframe.exactMem]; exact applyWrites_nextPage s _
    obtain ⟨ref, hliveRef, hrun⟩ := ord
    have hmstep := run_first_step_of_nextPage hrun hnp
    have hcv : coreView u = coreView s :=
      step_keepsCore_of_strictEligible i.tsc i.pageFaultPresent
        (attemptState s i.bits) u (userModeReady_of_coreView (s := s) rfl hready)
        hevent bytes helig codeAt low hmstep
    have hchk := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_checked _ call.call)
    obtain ⟨_, hhiE, hne83E, hadd5E, hlen5E, hretR, hretLo, hretHi⟩ := hchk
    dsimp only at hhiE hne83E hadd5E hlen5E hretR hretLo hretHi
    have huRip : u.RIP = BitVec.ofNat 64 ret := by
      apply BitVec.toNat_inj.mp
      have h1 : u.RIP.toNat = ret := (congrArg BitVec.toNat done.pc).trans c.returnPC
      rw [h1]
      simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
    have huSp : u.regValue .rsp = e.before.regValue .rsp := done.sp.trans c.returnSP
    have hcsH : CallSetup.callStack h = ⟨e, 5⟩ :: CallSetup.callStack pre := by
      have h1 : h = (pre ++ [e]) ++ suffix := by simpa [List.append_assoc] using hsplit
      rw [h1, callStack_append_keep (pre ++ [e]) suffix hkeepSuffix, CallSetup.callStack_snoc]
      obtain ⟨inputsE, hdecE, ordE⟩ := call.run
      have ⟨refE, _, _⟩ := ordE
      have selE : Control.selected e.before :=
        ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
      have hscE : CallSetup.stackChange e = .push ⟨e, 5⟩ := by
        unfold CallSetup.stackChange
        rw [hdecE]
        simp [selE, ordE, hne83E, hlen5E]
      rw [hscE]; rfl
    have hcont : (⟨e, 5⟩ : CallSetup.CallFrame).continuation = BitVec.ofNat 64 ret := by
      apply BitVec.toNat_inj.mp
      let rip : BitVec 64 := e.before.RIP
      change (rip + (5 : BitVec 64)).toNat = (BitVec.ofNat 64 ret).toNat
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (e.before.RIP.toNat + 5 % 2 ^ 64) % 2 ^ 64 = ret % 2 ^ 64
      omega
    have hslot : (⟨e, 5⟩ : CallSetup.CallFrame).slot + 8 = e.before.regValue .rsp := by
      show (e.before.regValue .rsp - 8) + 8 = e.before.regValue .rsp
      exact BitVec.sub_add_cancel _ _
    exact ⟨⟨ref, hliveRef, hrun⟩, rfl, hframe.tables, hcv, hnotReachedS,
      .inr ⟨pre, e, suffix, im, ret, hsplit, call, hcsH, hcont, hslot, huRip, huSp, hretR, hretLo, hretHi⟩⟩

/-- Direct `Pid1Phase.RunRow` for any accepted PID-1 run step inside `Control.LiveCrypto`. -/
theorem liveCrypto_runRow {h s w i u es}
    (inv : Invariant installed h s w) (hliveC : Control.LiveCrypto h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    Pid1Phase.RunRow s u := by
  obtain ⟨_, _, tables, hcv, _, _⟩ := liveCrypto_step_core inv hliveC active step
  refine ⟨by rw [tables]; rfl, by rw [tables], fun hdf => (df_of_coreView hcv).trans hdf⟩

/-- Stack-change classification for any accepted PID-1 run step inside `Control.LiveCrypto`. -/
theorem liveCrypto_step_stack {h s w i u es}
    (inv : Invariant installed h s w) (hliveC : Control.LiveCrypto h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ReleasePC.reached s.RIP.toNat = false ∧ es = [] ∧ Control.selected u ∧
    ((ReleasePC.reached u.RIP.toNat = false ∧ (u.RIP.toNat < 0x400000 ∨ 0x407000 ≤ u.RIP.toNat) ∧
        CallSetup.stackChange ⟨s, .run i, u, es⟩ = .keep) ∨
      (∃ pre e suffix im ret, h = pre ++ e :: suffix ∧ CryptoCall im e ret ∧
        CallSetup.callStack h = ⟨e, 5⟩ :: CallSetup.callStack pre ∧
        (⟨e, 5⟩ : CallSetup.CallFrame).continuation = BitVec.ofNat 64 ret ∧
        (⟨e, 5⟩ : CallSetup.CallFrame).slot + 8 = e.before.regValue .rsp ∧
        u.RIP = BitVec.ofNat 64 ret ∧ u.regValue .rsp = e.before.regValue .rsp ∧
        ReleasePC.reached ret = true ∧ 0x4011a0 ≤ ret ∧ ret < 0x407000 ∧
        CallSetup.stackChange ⟨s, .run i, u, es⟩ = .pop)) := by
  obtain ⟨ord, rfl, tables, _, hnotS, hnext⟩ := liveCrypto_step_core inv hliveC active step
  have selU : Control.selected u := ⟨by rw [tables]; exact active.1, by rw [tables]; exact active.2⟩
  have hne83 : s.RIP.toNat ≠ 0x400083 := by
    intro eq; rw [eq] at hnotS
    have : ReleasePC.reached 0x400083 = true := by decide +kernel
    rw [this] at hnotS; cases hnotS
  have hnotCall : CallSetup.gateCallLength s.RIP.toNat = none := by
    simp [CallSetup.gateCallLength, hnotS, guard, failure, Alternative.failure]
  refine ⟨hnotS, rfl, selU, ?_⟩
  rcases hnext with ⟨hnotU, houtU⟩ |
      ⟨pre, e, suffix, im, ret, hsplit, call, hcsH, hcont, hslot, huRip, huSp, hretR, hretLo, hretHi⟩
  · left
    refine ⟨hnotU, houtU, ?_⟩
    simp [CallSetup.stackChange, returnsToCaller_eq, active, ord, hne83, hnotCall, hnotS, hnotU]
  · right
    have huR : ReleasePC.reached u.RIP.toNat = true := by
      have hto : u.RIP.toNat = ret := by
        rw [huRip]
        simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
      rw [hto]; exact hretR
    refine ⟨pre, e, suffix, im, ret, hsplit, call, hcsH, hcont, hslot, huRip, huSp, hretR, hretLo, hretHi, ?_⟩
    simp [CallSetup.stackChange, returnsToCaller_eq, active, ord, hne83, hnotCall, hnotS, huR]

end ProvableZdr.Gate.Proof.Census.LiveCryptoDF
