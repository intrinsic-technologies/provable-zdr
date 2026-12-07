import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartSkel
import ProvableZdr.Gate.Proof.ReceiveArgs
import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy

/-! # The AES call of the REQ/END walk

The call at `0x401256` and the steps inside `aes128gcm_decrypt_in_place`. Along the call the walk
carries `record_phase`'s saved `%r12` (`Slot`, outside the wrapper's footprint) and, for a REQ, the
call arguments that `Receive.record_open_history` turns into the open result at the return. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge Census WriteCensus
open Receive

section CryptoRegion
local instance instStartCryptoBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

expose_eqn ProvableZdr.Gate.Contracts.CallSetup.CallStack ProvableZdr.Gate.Proof.CallSetup.returnsToCaller as start_returnsToCaller_eq

/-- Copy of `ReqEndControl.crypto_call_401256_enters`, with the image fixed as in
`WeightsControl.crypto_call_401398_enters` and the call edge exposed. -/
theorem crypto_enters {h s w i u es w'}
    (inv : Invariant installed h s w) (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (active : Control.selected s) (atPC : s.RIP = 0x401256)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ es = [] ∧
      callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 5⟩ :: callStack h ∧
      u.RIP = 0x30001240 ∧ u.regValue .r8 = s.regValue .r8 ∧
      CryptoCall .aesGcm ⟨s, .run i, u, []⟩ 0x40125b ∧
      ∃ (c : CertifiedInvocation .aesGcm ⟨s, .run i, u, []⟩ 0x40125b) (r : RamState) (n : Nat),
        LinuxUserProofs.Bridge.Path c.boundary n r c.final ∧ c.live r u := by
  obtain ⟨ord, esEq, selU, ripU, _, regs, stkEq⟩ :=
    direct_call_exec (dest := 0x30001240) inv.endpoint.refined.machine active
      (by rw [atPC]; decide +kernel) (by rw [atPC]; decide +kernel) step
  subst esEq
  have notGate : ¬ Control.GateInstruction u := by
    intro gate
    obtain ⟨loc, located, _⟩ := gate.location
    rw [ripU] at located
    have no : ReleasePC.reached 0x30001240 = false := by decide +kernel
    simp [Control.locate, no, guard, bind, Option.bind, failure, Alternative.failure] at located
  have liveU : Control.LiveCrypto (h ++ [⟨s, .run i, u, []⟩]) u :=
    (invU.endpoint.refined.machine.control selU).resolve_left notGate
  obtain ⟨preC, callC, suffixC, imC, retC, histC, issuedC, cCert, edgesC, noRetC, rC, nC, pathC, liveC⟩ := liveU
  have sufEmpty : suffixC = [] := Classical.byContradiction fun nonEmpty => by
    letI : X86.Machine.Bindings := Platform.Profile.bindings 0
    have lastEdge : ⟨s, .run i, u, []⟩ ∈ suffixC := by
      cases hs : suffixC.reverse with
      | nil => exact (nonEmpty (List.reverse_eq_nil_iff.mp hs)).elim
      | cons last rest =>
        have eqSuf : suffixC = rest.reverse ++ [last] := by
          simpa using congrArg List.reverse hs
        rw [eqSuf] at histC
        have eqLast : last = ⟨s, .run i, u, []⟩ := by
          have h1 : h ++ [⟨s, .run i, u, []⟩] = (preC ++ callC :: rest.reverse) ++ [last] := by
            simpa [List.append_assoc] using histC
          exact (List.append_singleton_inj.mp h1).2.symm
        rw [eqSuf, eqLast]
        simp
    have res := CryptoBridge.interval cCert.cert
      (I := fun k => (∃ r', cCert.live r' k) ∨ (k.external.current = some pid1 ∧ k.RIP = cCert.boundary.rip ∧ k.regValue .rsp = cCert.boundary.rsp))
      (fun l => .inl ⟨_, l⟩) (fun d => .inr ⟨let ⟨ref, _⟩ := d.user; ref.selected, d.pc, d.sp⟩)
      cCert.path cCert.entry edgesC
    rcases res with ⟨allAt, _⟩ | ⟨preI, postI, wI, eqI, trI, doneI, _⟩
    · have atE := allAt ⟨s, .run i, u, []⟩ lastEdge
      rcases atE.1 with ⟨rBefore, liveBefore⟩ | ⟨_, ripB, _⟩
      · obtain ⟨bytes, site, _⟩ := cCert.formBytes (cCert.cert.covered liveBefore active.1)
        have ipEq : rBefore.RIP = s.RIP := (cCert.active liveBefore active.1).1.rip
        rw [ipEq, atPC] at site
        obtain ⟨idx, bnd, eqn, _, _⟩ := site
        have hpc : (0x401256 : BitVec 64).toNat = 0x401256 := rfl
        cases imC with
        | p256 =>
          change (0x401256 : BitVec 64).toNat = 0x100000 + idx at eqn
          rw [hpc] at eqn
          have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
          change idx < CryptoBridge.p256Text.lengths.size at bnd
          omega
        | aesGcm =>
          change (0x401256 : BitVec 64).toNat = 0x30000000 + idx at eqn
          rw [hpc] at eqn; omega
        | hkdf =>
          change (0x401256 : BitVec 64).toNat = 0x20000000 + idx at eqn
          rw [hpc] at eqn; omega
      · have prevOrStart : s = callC.after ∨ ∃ prev ∈ suffixC, prev.after = s := by
          have go {a xs b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a xs b)
              {x} (mem : x ∈ xs) : x.before = a ∨ ∃ prev ∈ xs, prev.after = x.before := by
            induction tr with
            | nil => cases mem
            | @cons k d v e' tail b' st al rest ih =>
              rcases List.mem_cons.mp mem with rfl | later
              · exact .inl rfl
              · rcases ih later with eqV | ⟨pr, hp, eqP⟩
                · exact .inr ⟨⟨k, d, v, e'⟩, List.mem_cons_self, eqV.symm⟩
                · exact .inr ⟨pr, List.mem_cons_of_mem _ hp, eqP⟩
          exact go edgesC lastEdge
        rcases prevOrStart with eqStart | ⟨prev, memPrev, eqPrev⟩
        · exact cCert.inside cCert.entry (eqStart ▸ active.1) ⟨eqStart ▸ ripB, eqStart ▸ ‹_›⟩
        · exact noRetC prev memPrev (eqPrev ▸ active.1) ⟨eqPrev ▸ ripB, eqPrev ▸ ‹_›⟩
    · have doneSel : wI.external.current = some pid1 := let ⟨ref, _⟩ := doneI.user; ref.selected
      have preNonEmpty : preI ≠ [] := by
        intro empty
        subst empty
        cases trI
        exact cCert.inside cCert.entry doneSel ⟨doneI.pc, doneI.sp⟩
      cases hr : preI.reverse with
      | nil => exact (preNonEmpty (List.reverse_eq_nil_iff.mp hr)).elim
      | cons lastP initP =>
        have eqPre : preI = initP.reverse ++ [lastP] := by simpa using congrArg List.reverse hr
        have memLast : lastP ∈ suffixC := by rw [eqI, eqPre]; simp
        have afterW : lastP.after = wI := by
          have go {a xs} {z : Edge} {b} (tr : CryptoBridge.Edges pid1 (fun _ _ _ => True) a (xs ++ [z]) b) : z.after = b := by
            induction xs generalizing a with
            | nil => cases tr with | cons _ _ rest => cases rest; rfl
            | cons _ _ ih => cases tr with | cons _ _ rest => exact ih rest
          exact go (eqPre ▸ trI)
        exact noRetC lastP memLast (afterW ▸ doneSel) ⟨afterW ▸ doneI.pc, afterW ▸ doneI.sp⟩
  subst sufEmpty
  have eqCall : callC = ⟨s, .run i, u, []⟩ := by
    have h1 : h ++ [⟨s, .run i, u, []⟩] = preC ++ [callC] := by simpa using histC
    exact (List.append_singleton_inj.mp h1).2.symm
  have retEq : retC = 0x40125b := by
    have mem := issuedC.call
    rw [eqCall] at mem
    simp only at mem
    rw [atPC, ripU] at mem
    have check : ReleasePC.cryptoCalls.all (fun row =>
        !(row.1 == (0x401256 : BitVec 64).toNat && row.2.1 == (0x30001240 : BitVec 64).toNat) ||
        row.2.2 == 0x40125b) = true := by decide +kernel
    have hrow := List.all_eq_true.mp check _ mem
    simpa using hrow
  subst retEq
  subst eqCall
  have eqIm : imC = .aesGcm := by
    obtain ⟨w', hwText, hwEntry⟩ := issuedC.image
    dsimp only at hwEntry; rw [ripU] at hwEntry
    have hw : w' = .openGcm := by
      cases w' <;> first | rfl | (exfalso; revert hwEntry; decide +kernel)
    subst hw
    have hbase := congrArg (·.base) hwText
    cases imC <;> first | rfl | (exfalso; revert hbase; decide +kernel)
  subst eqIm
  exact ⟨selU, rfl, stkEq, ripU, regs 8 (by decide), issuedC, cCert, rC, nC, pathC, liveC⟩

/-- Copy of `ReqEndControl.crypto_site_not_reached`. -/
theorem crypto_site_not_reached {im : CryptoImage} {pc : Nat} {bytes : List UInt8}
    (site : im.text.Site pc bytes) : ReleasePC.reached pc = false := by
  cases h : ReleasePC.reached pc with
  | false => rfl
  | true =>
    exfalso
    have bnds := reached_bounds h
    obtain ⟨i, bound, eqn, _, _⟩ := site
    cases im with
    | p256 =>
      change pc = 0x100000 + i at eqn
      change i < CryptoBridge.p256Text.lengths.size at bound
      have : CryptoBridge.p256Text.lengths.size < 0x300000 := by decide +kernel
      omega
    | aesGcm =>
      change pc = 0x30000000 + i at eqn
      omega
    | hkdf =>
      change pc = 0x20000000 + i at eqn
      omega


/-! ### Data along the call -/

/-- `record_phase`'s saved `%r12` is outside the open wrapper's footprint. -/
theorem slot_outside {callE : Edge} {c : CertifiedInvocation .aesGcm callE 0x40125b}
    (afterPC : callE.after.RIP = 0x30001240) (r8 : callE.after.regValue .r8 = 0x4510c8)
    (rspB : callE.before.regValue .rsp = 0x4479d0) (rspA : callE.after.regValue .rsp = 0x4479c8)
    {a : Nat} (lo : 0x44bf90 ≤ a) (hi : a < 0x44bf98) :
    ¬ c.wrapper.writeFootprint (CryptoImage.aesGcm.output callE.after)
      (callE.after.regValue .rsp).toNat (callE.before.regValue .rsp).toNat a := by
  have hw : c.wrapper = .openGcm := c.measured .openGcm (by rw [afterPC]; decide)
  rw [hw]
  have hout : CryptoImage.aesGcm.output callE.after = (0x4510c8, (callE.after.regValue .r9).toNat) := by
    simp only [CryptoImage.output, r8, afterPC]
    simp
  rw [hout, rspA, rspB]
  have hsp1 : (0x4479c8 : BitVec 64).toNat = 0x4479c8 := rfl
  have hsp2 : (0x4479d0 : BitVec 64).toNat = 0x4479d0 := rfl
  rw [hsp1, hsp2]
  simp only [Wrapper.writeFootprint, Wrapper.mayWrite, inRange, Wrapper.arena, Wrapper.stackBudget]
  intro foot
  rcases foot with ⟨h0, h1⟩ | ⟨h2, h3⟩ | ⟨h4, h5⟩ <;> omega

/-- The REQ call arguments `Receive.record_open_history` takes, at the call. -/
def CallArgs (g : Ghost) (t : KernelState) : Prop :=
  keysAt t g.keys ∧ bytesAt t 0x4510c0 g.body ∧
  bytesAt t (Control.phaseSP + 0x1e0) (nonce 0 g.index) ∧
  reg t .rdi = 0x451060 ∧ reg t .rsi = Control.phaseSP + 0x1e0 ∧
  reg t .rdx = 0x407000 + OpenLabel.request.offset ∧ reg t .rcx = 15 ∧ reg t .r8 = 0x4510c8 ∧
  reg t .r9 = g.body.size - 8 ∧ g.body.extract 0 8 = Hpke.be 8 g.index

theorem callArgs_of_front {h s} (m : Control.MachineControl h s) (sel : Control.selected s) {g : Ghost}
    (wf : Wf g) (k2 : g.K2) (f : Front g 50 s) : CallArgs g s := by
  have rin := wf.req k2
  have fr := f.req k2
  have here {addr : Nat} {b : ByteArray} (sb : Seen g.s0 addr b) (lo : 0x451060 ≤ addr)
      (hi : addr + b.data.toList.length ≤ 0x5510d8) : bytesAt s addr b :=
    bytesAt_of_seen m sel (seen_of_same sb (fun i hi' => f.snap (addr + i) (by omega) (by omega)))
  have reqLen : g.keys.req.data.toList.length = 16 := by
    have := rin.reqSize; simp only [ByteArray.size] at this; simpa using this
  have repLen : g.keys.rep.data.toList.length = 16 := by
    have := rin.repSize; simp only [ByteArray.size] at this; simpa using this
  have bodyLen : g.body.data.toList.length = 1048 := by
    have := rin.size; simp only [ByteArray.size] at this; simpa using this
  have get := fun {r lo hi v} (mem : (⟨r, lo, hi, v⟩ : Fact) ∈ reqFacts) (inside : lo ≤ 50 ∧ 50 ≤ hi) =>
    fr.regs.get mem inside
  refine ⟨⟨rin.reqSize, rin.repSize, here rin.req (by omega) (by omega), here rin.rep (by omega) (by omega)⟩,
    here rin.body (by omega) (by omega),
    Sub.SealSite.nonce_from_words m sel rin.small (fr.lo (by omega)) (fr.hi (by omega)), ?_, ?_, ?_, ?_, ?_, ?_,
    fr.counter (by omega)⟩
  · show (s.regValue .rdi).toNat = _
    rw [get (r := .rdi) (lo := 47) (hi := 50) (v := fun _ => 0x451060) (by simp [reqFacts]) ⟨by omega, by omega⟩]; rfl
  · show (s.regValue .rsi).toNat = _
    rw [get (r := .rsi) (lo := 45) (hi := 50) (v := fun _ => 0x447bb0) (by simp [reqFacts]) ⟨by omega, by omega⟩]; rfl
  · show (s.regValue .rdx).toNat = _
    rw [get (r := .rdx) (lo := 48) (hi := 50) (v := fun _ => 0x4072c6) (by simp [reqFacts]) ⟨by omega, by omega⟩]; rfl
  · show (s.regValue .rcx).toNat = _
    rw [get (r := .rcx) (lo := 46) (hi := 50) (v := fun _ => 15) (by simp [reqFacts]) ⟨by omega, by omega⟩]; rfl
  · show (s.regValue .r8).toNat = _
    rw [f.regs.get (r := .r8) (lo := 49) (hi := 50) (v := fun _ => 0x4510c8) (by simp [facts]) ⟨by omega, by omega⟩]; rfl
  · show (s.regValue .r9).toNat = _
    rw [get (r := .r9) (lo := 50) (hi := 50) (v := fun _ => 1040) (by simp [reqFacts]) ⟨by omega, by omega⟩, rin.size]; rfl

/-- An accepted open of a REQ frame whose counter matched opens the frame. -/
theorem ok_of_open {g : Ghost} {t : KernelState} (wf : Wf g) (k2 : g.K2)
    (counter : g.body.extract 0 8 = Hpke.be 8 g.index)
    (actual : OpenReturn t 0x4510c8 g.keys.req (nonce 0 g.index) reqAAD (g.body.extract 8 g.body.size))
    (succ : success t) : g.ok := by
  have rin := wf.req k2
  have eq : openReq g.keys g.index ⟨2, g.body⟩ =
      Hpke.gcmOpen g.keys.req (nonce 0 g.index) reqAAD (g.body.extract 8 g.body.size) := by
    simp [openReq, rin.small, rin.size, counter, guard]
  show (openReq g.keys g.index ⟨2, g.body⟩).isSome = true
  rw [eq]
  cases hg : Hpke.gcmOpen g.keys.req (nonce 0 g.index) reqAAD (g.body.extract 8 g.body.size) with
  | none => simp [OpenReturn, hg] at actual; exact absurd succ actual
  | some p => rfl

/-- What the walk carries inside the AES call entered on `callE`. -/
structure CryptoData (g : Ghost) (callE : Edge) (h : List Edge) (s : KernelState) : Prop where
  hist : ∃ pre post, h = pre ++ callE :: post ∧
    ∀ e ∈ post, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = 0x40125b ∧ reg e.before .rsp = reg callE.before .rsp)
  call : CryptoCall .aesGcm callE 0x40125b
  callPC : callE.before.RIP = 0x401256
  afterPC : callE.after.RIP = 0x30001240
  r8 : callE.after.regValue .r8 = 0x4510c8
  rspB : callE.before.regValue .rsp = 0x4479d0
  rspA : callE.after.regValue .rsp = 0x4479c8
  args : g.K2 → CallArgs g callE.before
  slot : Slot g s

/-- A PID 1 step inside the call: still inside with the data, or the return to `0x40125b` with the
saved `%r12` and the open result. -/
theorem crypto_step {g : Ghost} {base h s i u es w'} (wf : Wf g)
    (cert : ImageCertificate .aesGcm) (auth : Crypto.AtCall Crypto.openOp)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (step : Engine.step P s (.run i) = .next u es) (solo : Solo pid1 s)
    (sel : Control.selected s) {callE : Edge} (c : CertifiedInvocation .aesGcm callE 0x40125b)
    {r n} (path : LinuxUserProofs.Bridge.Path c.boundary n r c.final) (live : c.live r s)
    {f_crypto f_phase f_rec : CallFrame} (stk : callStack h = f_crypto :: f_phase :: f_rec :: base)
    (cd : CryptoData g callE h s) :
    Solo pid1 u ∧ es = [] ∧
      ((∃ r' n', LinuxUserProofs.Bridge.Path c.boundary n' r' c.final ∧ c.live r' u ∧
          callStack (h ++ [⟨s, .run i, u, es⟩]) = f_crypto :: f_phase :: f_rec :: base ∧
          CryptoData g callE (h ++ [⟨s, .run i, u, es⟩]) u) ∨
       (u.RIP = 0x40125b ∧ callStack (h ++ [⟨s, .run i, u, es⟩]) = f_phase :: f_rec :: base ∧
          Slot g u ∧ (g.K2 → success u → g.ok))) := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have form := c.cert.covered live solo.current
  have sNotReached : ReleasePC.reached s.RIP.toNat = false := by
    obtain ⟨bytes, site, _⟩ := c.formBytes form
    have ipEq : r.RIP = s.RIP := (c.active live solo.current).1.rip
    exact crypto_site_not_reached (ipEq ▸ site)
  have sNotStop : (s.RIP.toNat == 0x400083) = false := by
    cases hst : (s.RIP.toNat == 0x400083)
    · rfl
    · have eq : s.RIP.toNat = 0x400083 := beq_iff_eq.mp hst
      rw [eq] at sNotReached
      have bad : (true : Bool) = false := (by decide +kernel : ReleasePC.reached 0x400083 = true).symm.trans sNotReached
      cases bad
  have sNotCall : gateCallLength s.RIP.toNat = none := by
    simp [gateCallLength, sNotReached, guard, failure, Alternative.failure]
  have notRet : ¬ (ParentUser s ∧ s.RIP.toNat = 0x40125b ∧ reg s .rsp = reg callE.before .rsp) := by
    rintro ⟨_, ip, _⟩
    rw [ip] at sNotReached
    exact absurd sNotReached (by decide +kernel)
  obtain ⟨pre, post, hEq, inside⟩ := cd.hist
  have hist' : h ++ [e] = pre ++ callE :: (post ++ [e]) := by simp [hEq]
  have inside' : ∀ x ∈ post ++ [e], ¬ (ParentUser x.before ∧ x.before.RIP.toNat = 0x40125b ∧
      reg x.before .rsp = reg callE.before .rsp) := by
    intro x mem
    rcases List.mem_append.mp mem with old | last
    · exact inside x old
    · rw [List.mem_singleton.mp last]; exact notRet
  have slotOf {v : KernelState} (ord : Ordinary pid1 s i v) : Slot g v :=
    cd.slot.step fun a lo hi => crypto_frame_gateByte live ord solo
      (by unfold LinuxUserProofs.Memory.userLimit; omega)
      (slot_outside cd.afterPC cd.r8 cd.rspB cd.rspA lo hi)
  cases path with
  | next first rest =>
    obtain ⟨v, ord, nextLive⟩ := c.cert.advance live solo.current form first i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have soloU := solo.of_tables (c.ownFrame live ord).tables
    have uNotReached : ReleasePC.reached u.RIP.toNat = false := by
      obtain ⟨bytes, site, _⟩ := c.formBytes (c.cert.covered nextLive soloU.current)
      have ipEq := (c.active nextLive soloU.current).1.rip
      exact crypto_site_not_reached (ipEq ▸ site)
    have keep : stackChange e = .keep := by
      classical
      unfold stackChange
      dsimp only [e]
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]
      dsimp only
      rw [start_returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uNotReached]
      rfl
    have stkU : callStack (h ++ [e]) = f_crypto :: f_phase :: f_rec :: base := by
      rw [callStack_snoc, keep]; exact stk
    exact ⟨soloU, rfl, .inl ⟨_, _, rest, nextLive, stkU,
      { cd with hist := ⟨pre, post ++ [e], hist', inside'⟩, slot := slotOf ord }⟩⟩
  | last lastStep =>
    obtain ⟨v, ord, done⟩ := c.cert.finish live solo.current form lastStep i
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ord.step)
    have soloU := solo.of_tables (c.ownFrame live ord).tables
    have selU := selected_of_solo soloU
    have ripU : u.RIP = 0x40125b :=
      BitVec.toNat_inj.mp ((congrArg BitVec.toNat done.pc).trans c.returnPC)
    have uReached : ReleasePC.reached u.RIP.toNat = true := by rw [ripU]; decide +kernel
    have pop : stackChange e = .pop := by
      classical
      unfold stackChange
      dsimp only [e]
      rw [if_pos ⟨sel, ord⟩, sNotStop, if_neg Bool.false_ne_true, sNotCall]
      dsimp only
      rw [start_returnsToCaller_eq, sNotReached, if_neg Bool.false_ne_true, uReached]
      rfl
    have stkU : callStack (h ++ [e]) = f_phase :: f_rec :: base := by
      rw [callStack_snoc, pop]; simp [adjustStack, stk]
    refine ⟨soloU, rfl, .inr ⟨ripU, stkU, slotOf ord, fun k2 succ => ?_⟩⟩
    have rspU := phase_rsp invU.endpoint.refined.machine selU (by rw [ripU]; decide)
    have retd : ParentUser u ∧ u.RIP.toNat = 0x40125b ∧ reg u .rsp = reg callE.before .rsp :=
      ⟨selU, by rw [ripU]; rfl, by simp only [reg, rspU, cd.rspB]⟩
    have hInv : Invariant installed (pre ++ callE :: (post ++ [e])) u w' := hist' ▸ invU
    obtain ⟨keysIn, body, iv, rdi, rsi, rdx, rcx, r8, r9, counter⟩ := cd.args k2
    have rin := wf.req k2
    have actual := record_open_history (f := ⟨2, g.body⟩) false hInv cd.call cd.callPC inside' retd
      cert auth keysIn body (by rw [rin.size]; decide) iv rdi rsi rdx rcx r8 r9
    exact ok_of_open wf k2 counter actual succ

end CryptoRegion

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
