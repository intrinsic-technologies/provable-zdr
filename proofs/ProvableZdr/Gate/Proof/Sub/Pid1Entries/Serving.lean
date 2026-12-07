import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ServeRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqState
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCalls
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkAll
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Proof.Crypto.Word

/-! # `LaunchServing`: the serving facts at `0x400ec8`

`Cut.LaunchServing` (`Machine/Cut/RestSources.lean`), with `ServingAt` unfolded and its unused
`MachineInv` premise dropped: at `0x400ec8`,
before the launch call `0x400eca`, the received inputs carry keys that sit at `0x451060`, the
cursor is ready, and its counter is at `0x5510d0`.

1. **The row.** `launchServe` (`ServeRow.lean`) holds at `0x400ec8`: PID 1's last anchor step was
   the REQ/END marker `0x400e89` (`mov $0x44e040,%rdi`, which stores nothing:
   `W400980P1.write400e89`), and since then the keys `[0x451060, 0x451080)` and the counter
   `[0x5510d0, 0x5510d8)` are unchanged. Its dead positions are `reqState`'s
   (`State.dead_never`). Its spans hold no SYSCALL (`calls`); the open `0x401256` writes
   `[0x4510c8, 0x4510c8 + r9)` with `r9 ≤ 0x100008`, below the counter (`serveCrypto_of`, a copy of
   `State.stateCryptoApart_of` with `CryptoOutputRegisters`); the
   decrypt-failure wipe is the premise `WipeBelowCounter`.
2. **The record point.** At the marker the walk's clause `.request` (`ReqAt`) gives `Since h0 s0 w0`
   from a record point with state 3 (`Since.static`), so the record point's `RecordMemory` is
   `.ready k i` (`record_ready`): `HasKeys (rxAt h0) k`, the keys and the counter `i` in BSS,
   `w0.ready = true`, `w0.next = i < 2^64`. `Since.static` carries the bytes to the marker.
3. **Cursor and keys.** No edge since the record point emits vsock output: `Since.tail` up to the
   marker, then the marker's own step and every later edge (`suffix_quiet`: PID 1's own steps are
   silent, other call-free edges are idle (`IdleFrame`), and a PID-1 call would have its issuing
   SYSCALL on the row). So the cursor is `w0` (`Cut.cursor_of_suffix`), and `loadKeys` of the
   longer history extends that of `h0` (`Reply.loadKeys_extends`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Serving
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup
open Census Census.Prov
open Sub.Kept

/-! ### The wipe premise -/

/-- The decrypt-failure wipe of `gate_phase` (`0x401270`, `0x401280 .. 0x40129b`) writes only inside
`[0x4510c8, 0x5510d0)`: the decrypted buffer, below the counter. This is
`PhaseLoops.StoreWithin pc 0x4510c8 0x5510d0` at each PC of `wipePCs`;
`PhaseLoopsDecrypt.decrypt_within` proves it with the bound
`0x5510d1`, one byte looser. -/
def WipeBelowCounter : Prop :=
  ∀ pc ∈ wipePCs, ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, (a < 0x4510c8 ∨ 0x5510d0 ≤ a) → Control.gateByte u a = Control.gateByte s a

/-! ### The row's bytes -/

theorem serve_bounds {a : Nat} (q : launchServe.Q a) :
    (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x5510d0 ≤ a ∧ a < 0x5510d8) := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [launchServe, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨lo, hi⟩
  · exact .inr ⟨lo, hi⟩

theorem q_keys {a : Nat} (lo : 0x451060 ≤ a) (hi : a < 0x451080) : launchServe.Q a :=
  ⟨(0x451060, 0x451080), by simp [launchServe], lo, hi⟩

theorem q_counter {a : Nat} (lo : 0x5510d0 ≤ a) (hi : a < 0x5510d8) : launchServe.Q a :=
  ⟨(0x5510d0, 0x5510d8), by simp [launchServe], lo, hi⟩

/-- The wipe keeps the row's bytes. -/
theorem hand (wipe : WipeBelowCounter) : ∀ pc ∈ launchServe.byHand, OwnStepKeeps launchServe pc := by
  intro pc mem h s w i u es inv _ _ sel at_ _ step a q
  have b := serve_bounds q
  exact wipe pc mem inv sel at_ step a (by omega)

/-! ### Crypto outputs -/

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- Copy of `State.stateCryptoApart_of` for the row's bytes: every crypto output
misses the keys and the counter. The two session opens (`0x401256`, `0x401398`) lie in
`[0x4510c0, 0x5510d0)`, the two seals (`0x401319`, `0x40659f`) start at `0x5510e9` and `0x5510f1`,
every other output lies in the phase frame. -/
theorem serveCrypto_of (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
      ∀ a, launchServe.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro h w im e ret inv parts past call a addr out
  replace addr := serve_bounds addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := Sub.Kept.cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp Sub.Kept.crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  by_cases scalar : s.RIP = 0x401547
  · have p1 : s.RIP.toNat = 0x401547 := by rw [scalar]; rfl
    have t1 : u.RIP.toNat = 0x1019f0 := by rw [p1] at mem; omega
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call scalar
    change reg u .rcx ≤ a ∧ a < reg u .rcx + reg u .r8 at out
    rw [frame.output, frame.capacity] at out
    omega
  · have gate := gateInstruction_in_gate inv.endpoint.refined.machine active bounds.1 bounds.2
    have R := regs inv parts.machine parts.stack parts.liveFrames parts.frames
      (fun sp => (past sp).frames) active gate scalar step im ret call
    unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
    dsimp only at R
    rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
    all_goals
      rw [p1] at R
      rw [t1] at img
      simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
      subst img
    all_goals first
      | exact absurd (BitVec.toNat_inj.mp (by rw [p1]; rfl)) scalar
      | skip
    all_goals
      obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
      simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
      simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at out
      try simp at out
      first
        | (have hl' := hl _ rfl; omega)
        | omega

/-! ### The calls at live positions -/

theorem spans_noSys : (launchServe.live ++ launchServe.anchors).all Phase.noSys = true := by
  decide +kernel

theorem calls (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    ∀ p ∈ launchServe.live, CallMisses launchServe p := by
  intro p mem
  have sys : Phase.noSys p = true :=
    List.all_eq_true.mp spans_noSys p (List.mem_append_left _ mem)
  exact {
    pending := fun _ parts call on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact (Phase.sys_off sys parts.machine found (Or.inl phase) on).elim
    blocked := fun _ parts task entry wait found phase on =>
      (Phase.sys_off sys parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
    crypto := fun inv parts call _ a q =>
      serveCrypto_of regs inv parts (past_of_inv inv) call a q }

/-- The row at every reachable state. -/
theorem serve_holds (coverage : GateTransferCoverage)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) (wipe : WipeBelowCounter)
    {h s w} (inv : Invariant installed h s w) : launchServe.Holds h s :=
  Row.holds launchServe launchServe_closed (hand wipe) (calls regs)
    (State.dead_never coverage partsOf) inv

/-! ### The record point -/

/-- State 3 at a record point: the phase is `.ready keys index`, the received inputs carry the
keys, the keys and the counter are in BSS, and the cursor is ready at `index`. -/
theorem record_ready {s : KernelState} {rx : Received} {p : Phase} {ready : Bool} {next : Nat}
    (rec : RecordMemory s rx p ready next) (state : Control.gateByte s 0x5510e0 = some 3) :
    ∃ keys index, p = .ready keys index ∧ HasKeys rx keys ∧ keysAt s keys ∧
      bytesAt s 0x5510d0 (littleBytes 8 index) ∧ index < 2^64 ∧ ready = true ∧ next = index := by
  cases p <;> simp only [RecordMemory] at rec
  case attest => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case load key => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case weights kw k j => exact absurd ((stateByte rec.1).symm.trans state) (by decide)
  case ready k i => exact ⟨k, i, rfl, rec.2⟩

/-! ### Cursor and keys across a quiet suffix -/

/-- Copy of `Receive.vsockOut_quiet_append` (private in `Contracts/Receive/ReadFrameMonitor.lean`). -/
theorem vsockOut_quiet_append (h0 tail : List Edge)
    (quiet : ∀ e ∈ tail, e.events.filterMap installed.vsock.output = []) :
    vsockOut installed.vsock (history (h0 ++ tail)) = vsockOut installed.vsock (history h0) := by
  unfold vsockOut history
  rw [List.flatMap_append]
  have hNil : tail.flatMap
      (fun e => (e.events.filterMap installed.vsock.output).map (e.actor, ·)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e mem
    rw [quiet e mem]
    rfl
  rw [hNil, List.append_nil]

/-- The cursor is unchanged across a suffix with no vsock output. -/
theorem cursor_of_quiet {h0 tail s0 w0 s w} (inv0 : Invariant installed h0 s0 w0)
    (inv : Invariant installed (h0 ++ tail) s w)
    (quiet : ∀ e ∈ tail, e.events.filterMap installed.vsock.output = []) : w = w0 := by
  have out := vsockOut_quiet_append h0 tail quiet
  exact Cut.cursor_of_suffix inv0 inv
    (by simp only [framesAt, sessionFrames]; rw [out])
    (by simp only [rawAt]; rw [out])

/-- The received inputs keep their keys along a longer history. -/
theorem hasKeys_append {h0 : List Edge} (tail : List Edge) {k : Keys}
    (keys : HasKeys (rxAt installed h0) k) : HasKeys (rxAt installed (h0 ++ tail)) k := by
  obtain ⟨kw, rest, loaded⟩ := keys
  obtain ⟨fr, dr, ns⟩ := Contracts.Reply.received_prefix installed h0 tail
  obtain ⟨extra, eq⟩ := fr
  exact ⟨kw, rest ++ extra, Contracts.Reply.loadKeys_extends loaded eq.symm dr ns⟩

/-! ### No vsock output along the row -/

theorem sysRows_reached : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true := by
  decide +kernel

theorem reached_of_row {pc nr : Nat} (row : (pc, nr) ∈ Coverage.syscallRows) :
    ReleasePC.reached pc = true :=
  sysRows_reached (pc, nr) row

/-- Along the row's suffix after the anchor edge `e1` no edge emits vsock output: with no child
outstanding, PID 1's own steps are silent, the other call-free edges are idle, and a call edge
would be PID 1's, whose issuing SYSCALL would be at a position of the row. -/
theorem suffix_quiet (idle : IdleFrame) {h : List Edge} {s : KernelState} {w : Cursor}
    {h1 : List Edge} {e1 : Edge} {rest : List Edge}
    (inv : Invariant installed h s w) (eq : h = h1 ++ e1 :: rest)
    (child1 : outstandingChild (h1 ++ [e1]) = none)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ launchServe.live ++ launchServe.anchors, onSpan (h1 ++ e1 :: pre) ctx' p) :
    ∀ x ∈ rest, x.events.filterMap installed.vsock.output = [] := by
  have main : ∀ n pre post, pre.length = n → rest = pre ++ post →
      outstandingChild (h1 ++ e1 :: pre) = none ∧
        ∀ x ∈ pre, x.events.filterMap installed.vsock.output = [] := by
    intro n
    induction n with
    | zero =>
      intro pre _ len _
      obtain rfl := List.eq_nil_of_length_eq_zero len
      exact ⟨by simpa using child1, by simp⟩
    | succ n ih0 =>
      intro pre0 post len split
      rcases List.eq_nil_or_concat pre0 with rfl | ⟨pre, x, rfl⟩
      · simp at len
      simp only [List.concat_eq_append] at len split ⊢
      have ih : ∀ post, rest = pre ++ post →
          outstandingChild (h1 ++ e1 :: pre) = none ∧
            ∀ x ∈ pre, x.events.filterMap installed.vsock.output = [] :=
        fun post sp => ih0 pre post (by simpa using len) sp
      have split' : rest = pre ++ x :: post := by rw [split]; simp
      obtain ⟨child, quietPre⟩ := ih (x :: post) split'
      have hsplit : h = (h1 ++ e1 :: pre) ++ x :: post := by rw [eq, split']; simp
      obtain ⟨c, invx⟩ := inv_split inv hsplit
      have mi : MachineInv x.before := (parts_of_inv invx).machine
      have step : Engine.step P x.before x.decision = .next x.after x.events :=
        Cleanup.reached_member_step inv.reached (by rw [hsplit]; simp)
      have edge : outstandingChild ((h1 ++ e1 :: pre) ++ [x]) = none ∧
          x.events.filterMap installed.vsock.output = [] := by
        obtain ⟨xs, xd, xu, xes⟩ := x
        dsimp only at step mi invx split' ⊢
        by_cases own : ∃ j, xd = .run j ∧ Control.selected xs
        · obtain ⟨j, rfl, sel⟩ := own
          obtain ⟨nil, _⟩ := ReceiveEndSilent.pid1_run_silent mi sel.1 step
          subst nil
          refine ⟨?_, rfl⟩
          have noCall := run_call_none xs xu j []
          rw [outstandingChild_snoc, child]
          simp [childAfter, noCall]
        · have notOwn : ∀ j, xd = .run j → ¬ Control.selected xs :=
            fun j e sel => own ⟨j, e, sel⟩
          cases call : (Edge.mk xs xd xu xes).call with
          | none =>
            have idl := idle invx mi child step notOwn call
            exact ⟨idl.child, idl.quiet⟩
          | some c =>
            have pid := call_pid1 invx child call
            obtain ⟨task, entry, found, carries, _⟩ := carried_of_call call pid
            dsimp only at found
            have hereX : Here xs (Pid1Prov.savedIssueContext entry) :=
              .inr ⟨task, entry, found, carries, rfl⟩
            have row := Phase.saved_row mi found carries
            have reach : ReleasePC.reached (Pid1Prov.savedIssueContext entry).RIP.toNat = true :=
              reached_of_row row
            obtain ⟨p, memP, on⟩ := stay pre ⟨xs, xd, xu, xes⟩ post split' _ hereX reach
            have sys : Phase.noSys p = true := List.all_eq_true.mp spans_noSys p memP
            exact (Phase.sys_off sys mi found carries on).elim
      have hx : h1 ++ e1 :: (pre ++ [x]) = (h1 ++ e1 :: pre) ++ [x] := by simp
      rw [hx]
      refine ⟨edge.1, fun y mem => ?_⟩
      rcases List.mem_append.mp mem with old | new
      · exact quietPre y old
      · rw [List.mem_singleton.mp new]
        exact edge.2
  intro x mem
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  exact (main _ (pre ++ [x]) post rfl (by rw [split]; simp)).2 x (by simp)

/-! ### `LaunchServing` -/

/-- **The serving facts at `0x400ec8`**, before the launch call `0x400eca`, from the transfer
coverage, the engine's parts, the read-section walk, the idle frame, the crypto output registers
and the wipe bound. -/
theorem launchServing_of (coverage : GateTransferCoverage)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (walk : ∀ {h s w}, Invariant installed h s w → Walk h s) (idle : IdleFrame)
    (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) (wipe : WipeBelowCounter) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x400ec8 →
      ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
        bytesAt s 0x5510d0 (littleBytes 8 w.next) := by
  intro h s w inv sel pc
  have here : Here s (ThreadContext.capture s) := .inl (Control.activeContext sel.1 sel.2)
  have onLive : ∃ p ∈ launchServe.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x400e90, 0x400ec8, []⟩, by simp [launchServe], ?_, ?_, List.nil_prefix⟩
    · show 0x400e90 ≤ s.RIP.toNat
      omega
    · show s.RIP.toNat ≤ 0x400ec8
      omega
  obtain ⟨h1, e1, w1, rest, i, eq, inv1, dec1, sel1, anch, _, bytes, stay, _⟩ :=
    serve_holds coverage partsOf regs wipe inv _ here onLive
  have pc1 : e1.before.RIP.toNat = 0x400e89 := by
    rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp only [launchServe, List.mem_singleton] at mem
      subst mem
      change 0x400e89 ≤ e1.before.RIP.toNat at lo
      change e1.before.RIP.toNat ≤ 0x400e89 at hi
      omega
    · simp [launchServe] at mem
  -- the walk's clause at the REQ marker
  have vis := (walk inv1).live sel1
  rw [pc1] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400e89 = some .request from by decide] at vis
  obtain ⟨⟨_, _, _, h0, s0, w0, _, since, _, _, _, _, state⟩, child1⟩ := vis
  have state0 : Control.gateByte s0 0x5510e0 = some 3 :=
    (since.static 0x5510e0 (.inr ⟨by omega, by omega⟩)).symm.trans state
  obtain ⟨k, idx, _, has0, ⟨req16, rep16, reqAt0, repAt0⟩, counterAt0, small, ready0, next0⟩ :=
    record_ready since.record state0
  have counterSize := Crypto.littleBytes_size idx
  -- the static block at the marker
  have reqAt1 : bytesAt e1.before 0x451060 k.req :=
    since.bytes reqAt0 (by omega) fun j hj => .inl ⟨by omega, by omega⟩
  have repAt1 : bytesAt e1.before 0x451070 k.rep :=
    since.bytes repAt0 (by omega) fun j hj => .inl ⟨by omega, by omega⟩
  have counterAt1 : bytesAt e1.before 0x5510d0 (littleBytes 8 idx) :=
    since.bytes counterAt0 (by omega) fun j hj => .inr ⟨by omega, by omega⟩
  -- the marker's own step stores nothing
  have stepE : Engine.step P e1.before (.run i) = .next e1.after e1.events := by
    have st := Cleanup.reached_member_step inv.reached (e := e1) (by rw [eq]; simp)
    rwa [dec1] at st
  have rip1 : e1.before.RIP = 0x400e89 := BitVec.eq_of_toNat_eq (by rw [pc1]; rfl)
  have keep : ∀ a, Control.gateByte e1.after a = Control.gateByte e1.before a := fun a =>
    (WriteCensus.W400980P1.write400e89 inv1 sel1 rip1 stepE).1 a
      (by simp [WriteCensus.WriteKind.MayWrite])
  have atS : ∀ a, launchServe.Q a → Control.gateByte s a = Control.gateByte e1.before a :=
    fun a q => (bytes a q).trans (keep a)
  have reqAt : bytesAt s 0x451060 k.req :=
    Receive.bytesAt_of_gateByte_eq reqAt1 (by omega) fun j hj => atS _ (q_keys (by omega) (by omega))
  have repAt : bytesAt s 0x451070 k.rep :=
    Receive.bytesAt_of_gateByte_eq repAt1 (by omega) fun j hj => atS _ (q_keys (by omega) (by omega))
  have counterAt : bytesAt s 0x5510d0 (littleBytes 8 idx) :=
    Receive.bytesAt_of_gateByte_eq counterAt1 (by omega) fun j hj =>
      atS _ (q_counter (by omega) (by omega))
  -- no vsock output since the record point
  obtain ⟨restA, split1, quietA⟩ := since.tail
  have e1quiet : e1.events.filterMap installed.vsock.output = [] := by
    obtain ⟨nil, _⟩ := ReceiveEndSilent.pid1_run_silent (parts_of_inv inv1).machine sel1.1 stepE
    rw [nil]
    rfl
  have noCall1 : e1.call = none := by
    obtain ⟨b, d, a, es⟩ := e1
    dsimp only at dec1
    subst dec1
    exact run_call_none b a i es
  have child1' : outstandingChild (h1 ++ [e1]) = none := by
    rw [outstandingChild_snoc, child1]
    simp [childAfter, noCall1]
  have quietRest := suffix_quiet idle inv eq child1' stay
  have hsplit : h = h0 ++ (restA ++ e1 :: rest) := by rw [eq, split1]; simp
  have quietAll : ∀ e ∈ restA ++ e1 :: rest, e.events.filterMap installed.vsock.output = [] := by
    intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact quietA e old
    · rcases List.mem_cons.mp new with first | later
      · rw [first]
        exact e1quiet
      · exact quietRest e later
  have invH : Invariant installed (h0 ++ (restA ++ e1 :: rest)) s w := hsplit ▸ inv
  have weq : w = w0 := cursor_of_quiet since.inv0 invH quietAll
  subst weq
  have hasH : HasKeys (rxAt installed h) k := by
    rw [hsplit]
    exact hasKeys_append _ has0
  refine ⟨k, hasH, ⟨req16, rep16, reqAt, repAt⟩, ready0, ?_, ?_⟩
  · rw [next0]
    exact small
  · rw [next0]
    exact counterAt

/-- **`LaunchServing`** with the main proof's suppliers: the transfer coverage and the walk's other
inputs (`walkPremises`), the engine's parts (`Sub.Kept.parts_of_inv`), the walk
(`walk_of_run`, as `walkAt`), the idle frame (`idleFrame`) and the crypto output
registers (`Sub.Pid1Stack.cryptoOutputRegisters`). The wipe bound stays a premise here;
`ServingWipe.lean` supplies it (`launchServing_holds`). -/
theorem launchServing_of_wipe (wipe : WipeBelowCounter) :
    ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = 0x400ec8 →
      ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
        bytesAt s 0x5510d0 (littleBytes 8 w.next) :=
  launchServing_of walkPremises.coverage parts_of_inv
    (walk_of_run walkPremises idleFrame readEdge_holds (Walk.run walkPremises)) idleFrame
    Sub.Pid1Stack.cryptoOutputRegisters wipe

end ProvableZdr.Gate.Proof.Pid1Entries.Serving
