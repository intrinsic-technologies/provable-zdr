import ProvableZdr.Gate.Proof.Machine.Cut.RestSources
import ProvableZdr.Gate.Proof.ReplySealCaller
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt
import ProvableZdr.Gate.Proof.WriteCensus.All
import ProvableZdr.Gate.Proof.ReceiveEndSilent
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # The serving facts before the reply AES call

`aesServing : AesServing`: at `0x40659c` (`mov r9, rax` before the reply AES call `0x40659f`)
a selected PID 1 has the serving facts. They are `MachineCuts.serving` at the reply seal call
`0x403af3`, carried through `gcm_seal`'s prologue:

* the measured path into `0x40659c` (`ReplySealCaller`'s `replySealPath`, no exceptional
  incoming edge) puts the call `0x403af3` and the eight prologue instructions on the history,
  with PID 1's context visible before every later edge (`visible_history`);
* no edge on that suffix completes a PID-1 call (`visible_peer`), so the received inputs and
  the session output stay, and with them the cursor (`cursor_of_suffix`);
* an idle edge keeps the PID-1 BSS (`idle_avoid`); of the nine path instructions only the call
  (push at `RSP - 8`, `RSP = 0x4479d0`) and `0x406595` (`mov [rsp], rsi`, `RSP = 0x4479b0`)
  store, both on the stack, away from the keys `0x451060..0x451080` and the counter
  `0x5510d0..0x5510d8` (`path_keeps`). -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

namespace AesPath

/-- The reply seal path (`ReplySealCaller`). -/
abbrev sealPath : InstructionPath :=
  privconst% ProvableZdr.Gate.Proof.ReplySealCaller ProvableZdr.Gate.Proof.replySealPath

/-- The reply seal call and `gcm_seal`'s prologue before `0x40659c`. -/
def pathPCs : List Nat :=
  [0x403af3, 0x406580, 0x406584, 0x406587, 0x40658c, 0x406590, 0x406593, 0x406595, 0x406599]

/-- The write kind of a path instruction: none, the call's push, or `mov [rsp], rsi`. -/
def pathKind (p : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  !(pathPCs.contains p.1.toNat) || p.2 == .none || (p.1.toNat == 0x403af3 && p.2 == .call 5) ||
    (p.1.toNat == 0x406595 && p.2 == .regDisp 4 0 8)

theorem pathKinds : WriteCensus.All.allEntries.all pathKind = true := by decide +kernel

theorem reached_path {pc : Nat} (mem : pc ∈ pathPCs) : ReleasePC.reached pc = true := by
  simp only [pathPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem rspIn_call : Sub.Pid1Stack.rspIn 0x403af3 = (0x4479d0, 0x4479d0) := by decide +kernel
theorem rspIn_store : Sub.Pid1Stack.rspIn 0x406595 = (0x4479b0, 0x4479b0) := by decide +kernel

/-- The serving bytes: both keys and the counter. -/
def Served (a : Nat) : Prop := (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x5510d0 ≤ a ∧ a < 0x5510d8)

theorem toNat_add_small {x : BitVec 64} {c j : Nat} (eq : x.toNat = c) (lt : c + j < 2^64) :
    (x + BitVec.ofNat 64 j).toNat = c + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, eq]
  omega

/-- A path instruction keeps the serving bytes. -/
theorem path_keeps {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ pathPCs) (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, Served a → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨wk, mem, spec⟩ := WriteCensus.All.writeSpec_of_reached (reached_path pc)
  have kind := List.all_eq_true.mp pathKinds _ mem
  have rsp := Sub.Pid1Stack.rsp_in_of_selected inv.extra.pid1Frames.2.1 sel
  have contains : pathPCs.contains s.RIP.toNat = true := by simpa using pc
  simp only [pathKind, contains, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at kind
  intro a served
  apply (spec inv sel rfl step).1
  intro may
  unfold Served at served
  rcases kind with (none | ⟨at1, call⟩) | ⟨at2, store⟩
  · subst none; exact may
  · subst call
    rw [at1, rspIn_call] at rsp
    obtain ⟨j, lt, eq⟩ := may
    have r : (s.regValue .rsp).toNat = 0x4479d0 := by simp only at rsp; omega
    have p : (X86Proofs.pushAddr s).toNat = 0x4479c8 := by
      rw [show X86Proofs.pushAddr s = s.regValue .rsp - 8 from rfl, BitVec.toNat_sub_of_le
        (by show (8 : BitVec 64).toNat ≤ (s.regValue .rsp).toNat; rw [r]; decide), r]
      all_goals decide
    rw [toNat_add_small p (by omega)] at eq
    omega
  · subst store
    rw [at2, rspIn_store] at rsp
    obtain ⟨j, lt, eq⟩ := may
    have r : (WriteCensus.gpr64 s 4 + 0).toNat = 0x4479b0 := by
      rw [show WriteCensus.gpr64 s 4 + 0 = s.regValue .rsp from BitVec.add_zero _]
      simp only at rsp; omega
    rw [toNat_add_small r (by omega)] at eq
    omega

/-- The facts carried from the reply seal call. -/
structure Carried (pre : List Edge) (k : Keys) (n : Nat) (g : List Edge) (t : KernelState) : Prop where
  keys : HasKeys (rxAt installed g) k
  stored : keysAt t k
  counter : bytesAt t 0x5510d0 (littleBytes 8 n)
  frames : framesAt installed g = framesAt installed pre
  raw : rawAt installed g = rawAt installed pre

/-- An edge of the suffix: PID 1's context is visible before it, and it is idle or a path
instruction. -/
def OnPath (x : Edge) : Prop :=
  (∃ pc, parentAt x.before pc) ∧ (parentInstruction x = none ∨ ∃ p, parentInstruction x = some p ∧ p.toNat ∈ pathPCs)

theorem instr_facts {x : Edge} {p : BitVec 64} (pi : parentInstruction x = some p) :
    (∃ i, x.decision = .run i) ∧ Control.selected x.before ∧ x.before.RIP = p := by
  rcases x with ⟨s, d, u, es⟩
  obtain ⟨⟨i, rfl⟩, sel⟩ := run_of_parentInstruction (s := s) (d := d) (u := u) (es := es)
    (by rw [pi]; simp)
  refine ⟨⟨i, rfl⟩, sel, ?_⟩
  have own : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
    simp [parentInstruction, sel.1, sel.2]
  exact Option.some.inj (own.symm.trans pi)

theorem bytes_keep {s u : KernelState} {addr : Nat} {b : ByteArray} (pos : 0 < b.size)
    (same : ∀ j < b.size, Control.gateByte u (addr + j) = Control.gateByte s (addr + j))
    (old : bytesAt s addr b) : bytesAt u addr b :=
  Sub.SealSite.bytesAt_of_same old pos (fun j lt => same j lt)

/-- One edge of the suffix keeps `Carried`. -/
theorem carried_step {pre k n g x w₁ w₂} (invb : Invariant installed g x.before w₁)
    (inv' : Invariant installed (g ++ [x]) x.after w₂)
    (step : Engine.step P x.before x.decision = .next x.after x.events) (on : OnPath x)
    (old : Carried pre k n g x.before) : Carried pre k n (g ++ [x]) x.after := by
  obtain ⟨⟨_, ctx, shown, _⟩, kind⟩ := on
  have mi := reached_machineInv invb
  have peer := visible_peer shown
  have pk := invb.extra.prefixData mi
  -- the output stays and the serving bytes stay
  have both : x.events.filterMap installed.vsock.output = [] ∧
      ∀ a, Served a → Control.gateByte x.after a = Control.gateByte x.before a := by
    rcases kind with idle | ⟨p, pi, mem⟩
    · have idle' : parentInstruction ⟨x.before, x.decision, x.after, x.events⟩ = none := idle
      have kept : BssKept x.before x.after :=
        BssKept.of_avoid (idle_avoid pk invb.extra.noKvmDevice mi step idle' shown).1 pk
      refine ⟨idle_silent invb inv' pk step idle shown, fun a served => kept a ?_⟩
      unfold Served at served
      show 0x408000 ≤ a ∧ a - 0x408000 < 0x14c728
      omega
    · obtain ⟨⟨i, dec⟩, sel, rip⟩ := instr_facts pi
      rw [dec] at step
      refine ⟨?_, path_keeps invb sel (by rw [rip]; exact mem) step⟩
      simp [(ReceiveEndSilent.pid1_run_silent mi sel.1 step).1]
  obtain ⟨silent, same⟩ := both
  have out := vsockOut_quiet_snoc g x silent
  obtain ⟨rq, rp, kq, kp⟩ := old.stored
  have little : (littleBytes 8 n).size = 8 := by rw [Crypto.littleBytes_size]
  refine ⟨(hasKeys_peer peer).2 old.keys, ⟨rq, rp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact bytes_keep (by omega) (fun j lt => same _ (.inl ⟨by omega, by omega⟩)) kq
  · exact bytes_keep (by omega) (fun j lt => same _ (.inl ⟨by omega, by omega⟩)) kp
  · exact bytes_keep (by omega) (fun j lt => same _ (.inr ⟨by omega, by omega⟩)) old.counter
  · rw [← old.frames]; simp only [framesAt, sessionFrames]; rw [out]
  · rw [← old.raw]; simp only [rawAt]; rw [out]

theorem reached_last_step {pre e s} (r : Reached installed (pre ++ [e]) s) :
    Reached installed pre e.before ∧ s = e.after ∧
      Engine.step P e.before e.decision = .next e.after e.events := by
  generalize split : pre ++ [e] = hist at r
  cases r with
  | boot => simp at split
  | snoc prior step =>
    have prev := List.append_inj_left' split rfl
    have edge := Option.some.inj (by simpa using congrArg List.getLast? split)
    cases prev
    cases edge
    exact ⟨prior, rfl, step⟩

/-- Carry a fact along a suffix of a history with its invariants. -/
theorem carry_suffix {Q : List Edge → KernelState → Prop} {R : Edge → Prop} {pre : List Edge}
    {t0 : KernelState}
    (keep : ∀ {g x w₁ w₂}, Invariant installed g x.before w₁ → Invariant installed (g ++ [x]) x.after w₂ →
      Engine.step P x.before x.decision = .next x.after x.events → R x → Q g x.before →
      Q (g ++ [x]) x.after)
    (start : Q pre t0) :
    ∀ (len : Nat) {suf h s w}, suf.length = len → Invariant installed h s w → h = pre ++ suf →
      (∀ e ∈ suf, R e) → (∀ x rest, suf = x :: rest → x.before = t0) → (suf = [] → s = t0) → Q h s := by
  intro len
  induction len with
  | zero =>
    intro suf h s w hl _ eq _ _ last
    have nil : suf = [] := List.eq_nil_of_length_eq_zero hl
    subst nil
    subst eq
    rw [last rfl, List.append_nil]
    exact start
  | succ len ih =>
    intro suf h s w hl inv eq rs first _
    rcases List.eq_nil_or_concat suf with nil | ⟨suf, x, cat⟩
    · subst nil; simp at hl
    rw [List.concat_eq_append] at cat
    subst cat
    have hl' : suf.length = len := by simpa using hl
    have eqh : h = (pre ++ suf) ++ [x] := by rw [eq, List.append_assoc]
    subst eqh
    obtain ⟨_, rfl, step⟩ := reached_last_step inv.reached
    obtain ⟨w₁, src⟩ := inv.prefix (pre ++ suf).length x (by simp)
    have src' : Invariant installed (pre ++ suf) x.before w₁ := by
      simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length] using src
    have q := ih hl' src' rfl (fun e m => rs e (List.mem_append_left _ m))
      (fun y rest e => first y (rest ++ [x]) (by rw [e]; rfl))
      (fun e => first x [] (by rw [e]; rfl))
    exact keep src' inv step (rs x (List.mem_append_right _ (List.mem_singleton_self x))) q

/-- The serving facts at `0x40659c`. -/
theorem aesServing : AesServing := by
  intro h s w inv mi sel pc
  have safe : NoExceptionalIncoming sealPath :=
    (privconst% ProvableZdr.Gate.Proof.ReplySealCaller ProvableZdr.Gate.Proof.reply_seal_incoming)
      Coverage.gateTransferCoverage_local (fun inv => reached_machineInv inv)
  have away : ∀ j : Fin 10, sealPath.pc (j.val + 1) ≠ 0x400000 := by decide +kernel
  have atTarget : parentAt s (sealPath.pc 9) :=
    ⟨_, Control.activeContext sel.1 sel.2, (rip_of_toNat pc).trans (by decide +kernel)⟩
  obtain ⟨past, body, split, trace, seen⟩ := NoExceptionalIncoming.visible_history safe inv
    (fun n lt => away ⟨n, lt⟩) (k := 9) (by decide) atTarget
  have measured : body.filterMap parentInstruction = [0x403af3, 0x406580, 0x406584, 0x406587,
      0x40658c, 0x406590, 0x406593, 0x406595, 0x406599] := trace
  obtain ⟨idle, c, tail, seg, _, first, after⟩ := List.filterMap_eq_cons_iff.mp measured
  subst seg
  have cut : h = (past ++ idle) ++ c :: tail := by rw [split, List.append_assoc]
  subst cut
  obtain ⟨v, archive⟩ := inv.prefix (past ++ idle).length c (by simp)
  have src : Invariant installed (past ++ idle) c.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length] using archive
  obtain ⟨_, selC, ripC⟩ := instr_facts first
  obtain ⟨k, hk, keys, ready, lt, counter⟩ := src.endpoint.memory.serving selC.1
    (by rw [ripC]; decide)
  have onPath : ∀ e ∈ c :: tail, OnPath e := by
    intro e mem
    refine ⟨seen e (List.mem_append_right _ mem), ?_⟩
    cases pe : parentInstruction e with
    | none => exact .inl rfl
    | some p =>
      refine .inr ⟨p, rfl, ?_⟩
      rcases List.mem_cons.mp mem with same | inTail
      · subst same
        rw [first] at pe
        cases pe
        decide
      · have later : p ∈ tail.filterMap parentInstruction := List.mem_filterMap.mpr ⟨e, inTail, pe⟩
        rw [after] at later
        simp only [List.mem_cons, List.not_mem_nil, or_false] at later
        simp only [pathPCs]
        rcases later with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have carried : Carried (past ++ idle) k v.next ((past ++ idle) ++ c :: tail) s :=
    carry_suffix (Q := Carried (past ++ idle) k v.next) (R := OnPath)
      (fun invb inv' step on old => carried_step invb inv' step on old)
      ⟨hk, keys, counter, rfl, rfl⟩ _ rfl inv rfl onPath (fun x rest e => by cases e; rfl)
      (fun e => by cases e)
  have wv : w = v := cursor_of_suffix src inv carried.frames carried.raw
  subst wv
  exact ⟨k, carried.keys, carried.stored, ready, lt, carried.counter⟩

end AesPath

export AesPath (aesServing)

end ProvableZdr.Gate.Proof.Cut
