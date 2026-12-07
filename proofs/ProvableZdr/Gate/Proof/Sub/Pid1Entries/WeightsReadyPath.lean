import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsResultRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Serving
import ProvableZdr.Gate.Proof.ReadySealCaller

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept Census.Prov WriteCensus

set_option maxRecDepth 100000

abbrev readyChain : List Nat := [0x400020, 0x400e45]

/-- From the READY fallthrough to the AES call, preserving both session-key slots. -/
def readyKeys : Row where
  anchors := [.at 0x400e2a]
  live := [⟨0x400e30, 0x400e45, []⟩, ⟨0x400014, 0x400020, [0x400e45]⟩,
    ⟨0x4011a0, 0x4011ba, readyChain⟩, ⟨0x4012ad, 0x401319, readyChain⟩]
  bytes := [(0x451060, 0x451080)]
  byHand := [0x4012c5, 0x4012d9, 0x4012e7]

set_option maxRecDepth 100000 in
theorem readyKeys_closed : readyKeys.closed = true := by decide +kernel

private theorem readyKeys_bounds {a} (q : readyKeys.Q a) : 0x451060 ≤ a ∧ a < 0x451080 := by
  obtain ⟨p, mem, lo, hi⟩ := q
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨lo, hi⟩

private theorem readyKeys_hand : ∀ pc ∈ readyKeys.byHand, OwnStepKeeps readyKeys pc := by
  intro pc mem h s w i u es inv _ _ sel ip _ run a q
  have bounds := readyKeys_bounds q
  have check : readyKeys.byHand.all (fun n => decide (0x4012ad ≤ n ∧ n ≤ 0x4012e7)) = true := by decide
  have pcRange : 0x4012ad ≤ pc ∧ pc ≤ 0x4012e7 := of_decide_eq_true (List.all_eq_true.mp check pc mem)
  have rb := Session.rbx_session inv sel (lo := 0x4012ad) (hi := 0x4012e7)
    (by decide +kernel) (ip ▸ pcRange.1) (ip ▸ pcRange.2)
  simp only [readyKeys, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals have ip64 : s.RIP = BitVec.ofNat 64 s.RIP.toNat := by simp
  all_goals rw [ip] at ip64
  all_goals first | apply (W4011a0P00.write4012c5 inv sel ip64 run).1 | apply (W4011a0P00.write4012d9 inv sel ip64 run).1 | apply (W4011a0P00.write4012e7 inv sel ip64 run).1
  all_goals
    rintro ⟨j, lt, eq⟩
    change a = (s.regValue .rbx + _ + BitVec.ofNat 64 j).toNat at eq
    rw [rb] at eq
    first | change a = ((0x5510e1 : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
          | change a = ((0x5510e5 : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
          | change a = ((0x5510ed : BitVec 64) + BitVec.ofNat 64 j).toNat at eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    first | change a = (0x5510e1 + j % 2^64) % 2^64 at eq
          | change a = (0x5510e5 + j % 2^64) % 2^64 at eq
          | change a = (0x5510ed + j % 2^64) % 2^64 at eq
    omega

private theorem readyKeys_calls : ∀ p ∈ readyKeys.live, CallMisses readyKeys p := by
  intro p mem
  have sys := List.all_eq_true.mp (by decide +kernel : readyKeys.live.all Phase.noSys = true) p mem
  exact {
    pending := fun _ parts call on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact (Phase.sys_off sys parts.machine found (Or.inl phase) on).elim
    blocked := fun _ parts task entry wait found phase on =>
      (Phase.sys_off sys parts.machine found (Or.inr (Or.inl ⟨wait, phase⟩)) on).elim
    crypto := fun inv parts call _ a q =>
      Serving.serveCrypto_of Sub.Pid1Stack.cryptoOutputRegisters inv parts (past_of_inv inv) call a
        (Serving.q_keys (readyKeys_bounds q).1 (readyKeys_bounds q).2) }

/-- A live frame with either of the two READY continuations has a unique measured call site. -/
private theorem readyCalls {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (mem : f ∈ callStack h) :
    (f.continuation.toNat = 0x400025 → Sub.Pid1Stack.callPC f = 0x400020) ∧
    (f.continuation.toNat = 0x400e4a → Sub.Pid1Stack.callPC f = 0x400e45) := by
  obtain ⟨_, _, _, cont⟩ := frame_fn inv mem
  obtain ⟨_, _, flow⟩ := frame_flow inv mem
  have check : successors.all (fun row => match row.2 with
    | .call _ ret => (ret != 0x400025 || row.1 == 0x400020) && (ret != 0x400e4a || row.1 == 0x400e45)
    | _ => true) = true := by decide +kernel
  have yes := List.all_eq_true.mp check _ flow
  change ((Sub.Pid1Stack.callPC f + f.length != 0x400025 || Sub.Pid1Stack.callPC f == 0x400020) &&
    (Sub.Pid1Stack.callPC f + f.length != 0x400e4a || Sub.Pid1Stack.callPC f == 0x400e45)) = true at yes
  rw [← cont] at yes
  rw [Bool.and_eq_true] at yes
  exact ⟨fun ret => by simpa [ret] using yes.1, fun ret => by simpa [ret] using yes.2⟩

theorem readyChain_at_aes {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401319) : readyChain <+: callSites h := by
  have frames := ready_aes_caller_frames Coverage.gateTransferCoverage_local
    (fun inv => (parts_of_inv inv).machine) Receive.pid1VisibleKept_closed inv sel pc
  obtain ⟨suffix, eq⟩ := frames
  cases stack : callStack h with
  | nil => simp [stack] at eq
  | cons f rest =>
    cases rest with
    | nil => simp [stack] at eq
    | cons g tail =>
      simp only [stack, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at eq
      have first := (readyCalls inv (f := f) (by simp [stack])).1 eq.1.symm
      have second := (readyCalls inv (f := g) (by simp [stack])).2 eq.2.1.symm
      rw [callSites_of stack]
      simp [readyChain, first, second]

/-- Every reached READY AES call inherits both the keys and the sending phase from the
fallthrough of the state-byte discriminator at 0x400e2a. -/
def ReadyFall : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = 0x400e2a →
    Engine.step P s (.run i) = .next u es → u.RIP = 0x400e30 →
    ∃ k f nx, (monAt installed h).session.phase = .sending f nx ∧ sealReady k = some f ∧ keysAt s k

theorem readyCallSending_of_fall (branch : ReadyFall) : ReadyCallSending := by
  intro h s w inv sel pc
  have on : ∃ p ∈ readyKeys.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4012ad, 0x401319, readyChain⟩, by simp [readyKeys],
      by change _ ≤ s.RIP.toNat; rw [pc]; decide, by change s.RIP.toNat ≤ _; rw [pc]; decide,
      readyChain_at_aes inv sel pc⟩
  obtain ⟨h0, e, _, tail, i, split, src, dec, active, anch, _, bytes, stay, _⟩ :=
    Row.holds readyKeys readyKeys_closed readyKeys_hand readyKeys_calls
      (by simp [readyKeys]) inv _ (here_capture sel) on
  rcases anch with ⟨_, p, pm, atBranch⟩ | ⟨_, bad, _⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400e2a := BitVec.eq_of_toNat_eq (rip_of_on atBranch).1
    have run := (after_edge (split ▸ inv.reached)).1
    rw [dec] at run
    obtain ⟨ext, _, _, dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x400e2a) (cc := 5) (d := 0x25a)
      (T := 0x40108a) (F := 0x400e30) src.endpoint.refined.machine active ip (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide) run
    have fall : e.after.RIP = 0x400e30 := by
      split at dest
      · exfalso
        obtain ⟨_, p, mem, pos⟩ := after_anchor_on inv (here_capture sel) on split stay
          (Receive.selected_of_tables active (by unfold CryptoBridge.KernelTables; rw [ext]))
          (by rw [dest]; decide)
        exact not_on_of_all (pc := 0x40108a) (L := readyKeys.live ++ readyKeys.anchors) (by decide +kernel)
          (congrArg BitVec.toNat dest) ⟨p, mem, pos⟩
      · exact dest
    obtain ⟨k, f, nx, sending, sealed, reqSize, repSize, req, rep⟩ := branch src active ip run fall
    have keys {a} (lo : 0x451060 ≤ a) (hi : a < 0x451080) :
        Control.gateByte s a = Control.gateByte e.before a := by
      rw [bytes a ⟨_, List.mem_singleton_self _, lo, hi⟩]
      simp only [Control.gateByte, ext]
    refine ⟨k, f, nx, ?_, sealed, reqSize, repSize, ?_, ?_⟩
    · rw [split]
      exact Sub.SealSite.quiet_stretch _ sending
        (since_quiet (r := readyKeys) (by decide +kernel) (split ▸ inv) dec stay)
    · exact Receive.bytesAt_of_gateByte_eq req (by omega) (fun j lt => keys (by omega) (by omega))
    · exact Receive.bytesAt_of_gateByte_eq rep (by omega) (fun j lt => keys (by omega) (by omega))
  · simp [readyKeys] at bad

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
