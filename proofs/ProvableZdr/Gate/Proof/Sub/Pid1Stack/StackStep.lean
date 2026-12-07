import ProvableZdr.Gate.Proof.Sub.Pid1Stack.NonRun
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.KeepBytes
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Contracts.Coverage.ChildFrame
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFrame

/-! # `InvariantExtra.stack_step` from the source tuple

Copied: the `%r12`-slot step at one edge, the protected-byte definitions and the crypto step
(`r12Slot_and_phaseSlot_step_at`, `PhaseLive`, `R12BytesKept`, `SlotBytesKept`, `GateRunKeeps`,
`CryptoApart`, `crypto_keeps` and their helpers) are copied, with three changes: the archive of
the source tuple (`SourceFacts.past`) replaces the global `reached_machineInv` and `PrefixFacts`;
the crypto entry frame is `CertifiedInvocation.entryFrame` itself; the kernel case is
`avoidRel_nonPid1Run` with the source `pid1Writes` (no `KernelKeeps`).

`GateRunKeeps` is restated with the source premises (`Pid1Frames`, its archive and the table
facts `HoldsAt gateTable` at the step) and proved here (`gateRunKeeps_of`): the byte facts are
`Sub.Pid1Stack.gate_keeps_bytes`, and a CALL's new slot is `Sub.Pid1Stack.gate_pushed`. Its
crypto conjunct is split off as the remaining named fact `CryptoCallApart` (the output buffer of a
crypto CALL avoids the protected bytes). Pointer stores use the hypothesis
`Sub.Pid1Stack.PointerStoreFrame`, the statement of
`pointerStore_frame_of_table`. The stack bounds of the live frames come from the archived
`Pid1Frames` at each CALL (`Sub.Pid1Stack.frame_slot_bounds`), in place of
`Coverage.OtherGatePushBounds`. -/

namespace ProvableZdr.Gate.Proof.Census.Pid1StackCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup FrameTable

attribute [local irreducible] FrameTable.frameOf

/-- `gate_phase`'s return frame is on the call stack of `h`. -/
abbrev PhaseLive (h : List Edge) : Prop :=
  ∃ f ∈ callStack h, f.continuation = 0x400025 ∧ f.slot = 0x447ff8

/-- The 40 bytes of `gate_phase`'s save area `[0x447fd0, 0x447ff8)` are unchanged: the saved
`%r12` (the first 8 bytes, which `R12SlotInv` reads), `%r13`, `%r14`, `%r15` and `%rbp`. -/
abbrev R12BytesKept (s u : KernelState) : Prop :=
  ∀ j < 40, Control.gateByte u (0x447fd0 + j) = Control.gateByte s (0x447fd0 + j)

/-- The bytes of every live return slot of `h` are unchanged. -/
abbrev SlotBytesKept (h : List Edge) (s u : KernelState) : Prop :=
  ∀ f ∈ callStack h, ∀ j < 8,
    Control.gateByte u (f.slot + BitVec.ofNat 64 j).toNat =
      Control.gateByte s (f.slot + BitVec.ofNat 64 j).toNat


/-! ### The `%r12`-slot step at one edge (`StackAligned.r12Slot_and_phaseSlot_step`, local form) -/

private theorem capture_rip' (s : KernelState) : (Machine.ThreadContext.capture s).RIP = s.RIP := rfl

private theorem syscallEmpty_of_selected' {u} (sel : Control.selected u) : SyscallEmpty u := by
  intro task entry found hc
  have hu : task.phase.isUser = true := by simpa [found] using sel.2
  have huser : task.phase = .user := by
    revert hu; cases task.phase <;> first | (intro; rfl) | (intro h; cases h)
  rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [huser] at h; cases h)

private theorem unique_phase_frame' {f g f' g' : CallFrame} {tail above below : List CallFrame}
    (hno : NoPhaseInStack (g :: tail))
    (heq : f :: g :: tail = above ++ f' :: g' :: below)
    (hcont : f'.continuation = 0x400025) : f' = f ∧ g' = g := by
  cases above with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    exact ⟨heq.1.symm, heq.2.1.symm⟩
  | cons a rest =>
    simp only [List.cons_append, List.cons.injEq] at heq
    have hmem : f' ∈ g :: tail := by rw [heq.2]; simp
    exact (hno f' hmem hcont).elim

private theorem gateInstruction_of_in_gate' {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

private theorem push_cont_ne_400025' {s u : KernelState} {i : StepInputs} {es : List Event}
    {fNew : CallFrame} (hsc : stackChange ⟨s, .run i, u, es⟩ = .push fNew)
    (hne20 : s.RIP ≠ 0x400020) : fNew.continuation ≠ 0x400025 :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.push_cont_ne_400025)
    hsc hne20

private theorem r12Top' {h s} (ih : StackSwitchR12 h s) :
    Control.selected s → s.RIP = 0x4057ec →
    ∀ {f g tail}, callStack h = f :: g :: tail → f.continuation = 0x400025 →
    stackTop s = g.slot - 8 :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.r12Top_of_stackSwitchR12) ih

/-- `StackAligned.r12Slot_and_phaseSlot_step` with the slot premise taken at this edge only. -/
theorem r12Slot_and_phaseSlot_step_at
    (handlers : Pid1HandlerPremises)
    {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (ih : StackSwitchR12 h s)
    (r12Here : PhaseLive h → (∀ i, d = .run i → Control.selected s → s.RIP ∉ phaseProPCs) →
      R12BytesKept s u) :
    (∀ f ∈ callStack (h ++ [⟨s, d, u, es⟩]), f.continuation = 0x400025 → f.slot = 0x447ff8) ∧
      R12SlotInv (h ++ [⟨s, d, u, es⟩]) u := by
  let e : Edge := ⟨s, d, u, es⟩
  by_cases hown : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := hown
    have m := inv.endpoint.refined.machine
    have hPrevVis := ih.toSS.visible _ (Control.activeContext active.1 active.2)
    by_cases hpro : s.RIP ∈ phaseProPCs
    · have hpcDisj : s.RIP = 0x4011a0 ∨ s.RIP = 0x4011a1 ∨ s.RIP = 0x4011a3 ∨
          s.RIP = 0x4011a5 ∨ s.RIP = 0x4011a7 := by
        simpa [phaseProPCs] using hpro
      have hbounds : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by
        rcases hpcDisj with p | p | p | p | p <;> (rw [p]; decide)
      have gate := gateInstruction_of_in_gate' m active hbounds.1 hbounds.2
      obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
      have hkindChk := List.all_eq_true.mp FrameTable.phasePro_exact_kinds (s.RIP, kind) hmem
      dsimp only at hkindChk
      have handlePro : ∀ (nxt : BitVec 64),
          kind = .ord (.add 0xfffffffffffffff8) (.fall nxt) →
          (∀ f g tail, callStack h = f :: g :: tail → f.continuation = 0x400025 → f.slot = 0x447ff8 →
            NoPhaseInStack (g :: tail) →
            Control.selected u → callStack (h ++ [e]) = callStack h → u.RIP = nxt →
            R12SlotInv (h ++ [e]) u) →
          (∀ f ∈ callStack (h ++ [e]), f.continuation = 0x400025 → f.slot = 0x447ff8) ∧
            R12SlotInv (h ++ [e]) u := by
        intro nxt hkind mkR12
        subst hkind
        have hspec := hspecFn inv active rfl step
        have row := hspec.1
        have hse := hspec.2.1
        have hnp := hspec.2.2
        have selU : Control.selected u :=
          ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        have hcs : callStack (h ++ [e]) = callStack h := by
          rw [callStack_snoc, hse.2]; rfl
        have hripU : u.RIP = nxt := hnp.1
        have hfrPro : ∃ off, frameOf s.RIP.toNat = .phasePro off := by
          rcases hpcDisj with p | p | p | p | p
          · exact ⟨_, by rw [p]; exact FrameTable.frameOf_4011a0⟩
          · exact ⟨_, by rw [p]; exact FrameTable.frameOf_4011a1⟩
          · exact ⟨_, by rw [p]; exact FrameTable.frameOf_4011a3⟩
          · exact ⟨_, by rw [p]; exact FrameTable.frameOf_4011a5⟩
          · exact ⟨_, by rw [p]; exact FrameTable.frameOf_4011a7⟩
        obtain ⟨off, hfr⟩ := hfrPro
        rw [AlignedAt, capture_rip', hfr] at hPrevVis
        dsimp only [AlignedAtSpec] at hPrevVis
        obtain ⟨f, g, tail, hcsH, hcont, hfSlot, _, hnoG, _, _, _⟩ := hPrevVis
        refine ⟨by rw [hcs]; exact ih.phaseSlot, mkR12 f g tail hcsH hcont hfSlot hnoG selU hcs hripU⟩
      have proR12 : ∀ (nxt : BitVec 64), s.RIP ≠ 0x4011a7 →
          kind = .ord (.add 0xfffffffffffffff8) (.fall nxt) →
          (nxt = 0x4011a1 ∨ nxt = 0x4011a3 ∨ nxt = 0x4011a5 ∨ nxt = 0x4011a7) →
          (∀ f ∈ callStack (h ++ [e]), f.continuation = 0x400025 → f.slot = 0x447ff8) ∧
            R12SlotInv (h ++ [e]) u := by
        intro nxt _ hkind hnxt
        exact handlePro nxt hkind fun f g tail hcsH hcont hfSlot _ selU hcs hripU =>
          .inl ⟨f, g, tail, hcs.trans hcsH, hcont, hfSlot,
            (fun ctx hsc => by
              cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans hsc)
              rw [capture_rip', hripU]
              rcases hnxt with rfl | rfl | rfl | rfl <;> decide),
            syscallEmpty_of_selected' selU⟩
      rcases hpcDisj with hpc | hpc | hpc | hpc | hpc
      · rw [hpc] at hkindChk
        exact proR12 0x4011a1 (by rw [hpc]; decide) (by simpa using hkindChk) (.inl rfl)
      · rw [hpc] at hkindChk
        exact proR12 0x4011a3 (by rw [hpc]; decide) (by simpa using hkindChk) (.inr (.inl rfl))
      · rw [hpc] at hkindChk
        exact proR12 0x4011a5 (by rw [hpc]; decide) (by simpa using hkindChk) (.inr (.inr (.inl rfl)))
      · rw [hpc] at hkindChk
        exact proR12 0x4011a7 (by rw [hpc]; decide) (by simpa using hkindChk) (.inr (.inr (.inr rfl)))
      · rw [hpc] at hkindChk
        have hkind : kind = .ord (.add 0xfffffffffffffff8) (.fall 0x4011a9) := by
          simpa using hkindChk
        rw [AlignedAt, capture_rip', hpc, show (0x4011a7 : BitVec 64).toNat = 0x4011a7 from rfl,
            FrameTable.frameOf_4011a7] at hPrevVis
        dsimp only [AlignedAtSpec] at hPrevVis
        obtain ⟨f, g, tail, hcsH, hcont, hfSlot, _, hnoG, hrspS, hr12S, _⟩ := hPrevVis
        have hrspA7 : stackPtr s = 0x447fd8 := by
          change stackPtr s = f.slot + BitVec.ofNat 64 0xffffffffffffffe0 at hrspS
          rw [hrspS, hfSlot]; decide
        have hsavedU : R12SlotSaved u (g.slot - 8) :=
          (show s.regValue .r12 = g.slot - 8 from hr12S) ▸ step_4011a7_push_r12 m active hpc hrspA7 step
        subst hkind
        have hse := (hspecFn inv active rfl step).2.1
        have hcs : callStack (h ++ [e]) = callStack h := by
          rw [callStack_snoc, hse.2]; rfl
        refine ⟨by rw [hcs]; exact ih.phaseSlot, .inr ?_⟩
        intro above f' g' below hsplit hcont'
        rw [hcs, hcsH] at hsplit
        obtain ⟨_, rfl⟩ := unique_phase_frame' hnoG hsplit hcont'
        exact hsavedU
    · have hsavedS : ∀ {above f g below}, callStack h = above ++ f :: g :: below →
          f.continuation = 0x400025 → R12SlotSaved s (g.slot - 8) := by
        rcases ih.r12Slot with ⟨_, _, _, _, _, _, hproS, _⟩ | hok
        · exact (hpro (hproS _ (Control.activeContext active.1 active.2))).elim
        · exact hok
      by_cases h20 : s.RIP = 0x400020
      · have gate := gateInstruction_of_in_gate' m active (by rw [h20]; decide) (by rw [h20]; decide)
        obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (gate_reached_of_gateInstruction gate)
        have hkindChk := List.all_eq_true.mp FrameTable.phasePro_exact_kinds (s.RIP, kind) hmem
        dsimp only at hkindChk
        rw [h20] at hkindChk
        have hkind : kind = .ord (.callPush 5) (.callDirect 0x4011a0) := by
          simpa using hkindChk
        subst hkind
        have hspec := hspecFn inv active rfl step
        have row := hspec.1
        have hse := hspec.2.1
        have hnp := hspec.2.2
        have selU : Control.selected u :=
          ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        have hripU : u.RIP = 0x4011a0 := hnp.1
        rw [AlignedAt, capture_rip', h20, show (0x400020 : BitVec 64).toNat = 0x400020 from rfl,
            FrameTable.frameOf_400020] at hPrevVis
        dsimp only [AlignedAtSpec] at hPrevVis
        obtain ⟨g, tail, hcsH, _, _, hrspPivot, _, _⟩ := hPrevVis
        let fNew : CallFrame := ⟨e, 5⟩
        have hcs : callStack (h ++ [e]) = fNew :: g :: tail := by
          rw [callStack_snoc, hse.2, hcsH]; rfl
        have hfCont : fNew.continuation = 0x400025 := by
          change BitVec.add s.RIP (BitVec.ofNat 64 5) = 0x400025
          rw [h20]; decide
        have hfSlot : fNew.slot = 0x447ff8 := by
          change stackPtr s - 8 = 0x447ff8
          rw [show stackPtr s = 0x448000 from hrspPivot]; decide
        refine ⟨?_, .inl ⟨fNew, g, tail, hcs, hfCont, hfSlot, ?_, syscallEmpty_of_selected' selU⟩⟩
        · intro x hx hcx
          rw [hcs] at hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact hfSlot
          · exact ih.phaseSlot x (hcsH ▸ hm) hcx
        · intro ctx hsc
          cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans hsc)
          rw [capture_rip', hripU]; decide
      · have hguard : ∀ i', Decision.run i = Decision.run i' → Control.selected s → s.RIP ∉ phaseProPCs :=
          fun _ _ _ => hpro
        cases hsc : stackChange e with
        | retire =>
          have hcs : callStack (h ++ [e]) = [] := by rw [callStack_snoc, hsc]; rfl
          refine ⟨(fun _ hm _ => by rw [hcs] at hm; cases hm), .inr ?_⟩
          intro above f g below hsplit _
          rw [hcs] at hsplit
          cases above <;> simp at hsplit
        | keep =>
          have hcs : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, hsc]; rfl
          refine ⟨by rw [hcs]; exact ih.phaseSlot, .inr ?_⟩
          intro above f g below hsplit hcont
          rw [hcs] at hsplit
          have hmem : f ∈ callStack h := by rw [hsplit]; simp
          have hbytes := r12Here ⟨f, hmem, hcont, ih.phaseSlot f hmem hcont⟩ hguard
          intro j hj
          exact (hbytes j (by omega)).trans (hsavedS hsplit hcont j hj)
        | pop =>
          have hcs : callStack (h ++ [e]) = (callStack h).tail := by rw [callStack_snoc, hsc]; rfl
          refine ⟨fun x hx hc => ih.phaseSlot x (List.mem_of_mem_tail (hcs ▸ hx)) hc, .inr ?_⟩
          intro above f g below hsplit hcont
          rw [hcs] at hsplit
          cases hch : callStack h with
          | nil => rw [hch] at hsplit; cases above <;> simp at hsplit
          | cons top rest =>
            rw [hch] at hsplit
            have hsplitH : callStack h = (top :: above) ++ f :: g :: below := by
              rw [hch, List.cons_append]; exact congrArg (top :: ·) hsplit
            have hmem : f ∈ callStack h := by rw [hsplitH]; simp
            have hbytes := r12Here ⟨f, hmem, hcont, ih.phaseSlot f hmem hcont⟩ hguard
            intro j hj
            exact (hbytes j (by omega)).trans (hsavedS hsplitH hcont j hj)
        | push fNew =>
          have hcs : callStack (h ++ [e]) = fNew :: callStack h := by rw [callStack_snoc, hsc]; rfl
          have hfNewNe : fNew.continuation ≠ 0x400025 := push_cont_ne_400025' hsc h20
          refine ⟨?_, .inr ?_⟩
          · intro x hx hc
            rw [hcs] at hx
            rcases List.mem_cons.mp hx with rfl | hm
            · exact (hfNewNe hc).elim
            · exact ih.phaseSlot x hm hc
          · intro above f g below hsplit hcont
            rw [hcs] at hsplit
            cases above with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hsplit
              exact (hfNewNe (hsplit.1 ▸ hcont)).elim
            | cons a rest =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              have hsplitH : callStack h = rest ++ f :: g :: below := hsplit.2
              have hmem : f ∈ callStack h := by rw [hsplitH]; simp
              have hbytes := r12Here ⟨f, hmem, hcont, ih.phaseSlot f hmem hcont⟩ hguard
              intro j hj
              exact (hbytes j (by omega)).trans (hsavedS hsplitH hcont j hj)
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => hown ⟨i, hd, sel⟩
    obtain ⟨hf, hkeep⟩ := nonPid1Frame_step handlers inv mi step notOwn
    have hcs : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, hkeep]; rfl
    refine ⟨by rw [hcs]; exact ih.phaseSlot, ?_⟩
    rcases ih.r12Slot with ⟨f, g, below, hcsH, hcont, hfSlot, hpro, hemp⟩ | hsaved
    · refine .inl ⟨f, g, below, hcs.trans hcsH, hcont, hfSlot, ?_, ?_⟩
      · intro ctx hsc
        rcases hf.visible ctx hsc with hold | ⟨old, entry, _, was, hc, _⟩
        · exact hpro ctx hold
        · exact (hemp old entry was hc).elim
      · intro task entry found hc
        obtain ⟨old, was, hcOld⟩ := hf.carries task entry found hc
        exact hemp old entry was hcOld
    · refine .inr ?_
      intro above f g below hsplit hcont
      rw [hcs] at hsplit
      have hmem : f ∈ callStack h := by rw [hsplit]; simp
      have hbytes := r12Here ⟨f, hmem, hcont, ih.phaseSlot f hmem hcont⟩
        (fun i hd sel => (notOwn i hd sel).elim)
      intro j hj
      exact (hbytes j (by omega)).trans (hsaved hsplit hcont j hj)

/-! ### `CoreStep` by decision -/

/-- The bytes `CoreStep` keeps at history `h`: every live return slot and, while `gate_phase`'s
frame is live, the 40 bytes of its save area. -/
abbrev ProtByte (h : List Edge) (a : Nat) : Prop :=
  (∃ f ∈ callStack h, ∃ j < 8, a = (f.slot + BitVec.ofNat 64 j).toNat) ∨
    (PhaseLive h ∧ ∃ j < 40, a = 0x447fd0 + j)

/-- At a crypto CALL `e` from history `h`: the caller's protected bytes and the new return slot lie
at or above the callee's entry `%rsp` and outside the call's output buffer. -/
abbrev CryptoApart (h : List Edge) (im : CryptoImage) (e : Edge) : Prop :=
  ∀ a, (ProtByte h a ∨ ∃ j < 8, a = (e.after.regValue .rsp).toNat + j) →
    (e.after.regValue .rsp).toNat ≤ a ∧ ¬ CryptoBridge.inRange (im.output e.after) a

/-- A selected PID-1 gate instruction keeps every live return slot and, outside `gate_phase`'s
prologue, its save area; a CALL saves its continuation. Source premises: `Pid1Frames`,
and its archive; the table facts at the step are its `Pid1Table` part. -/
def GateRunKeeps : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → StackSwitchR12 h s →
    LiveFrames h s → Sub.Pid1Stack.Pid1Frames h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before) →
    Control.selected s → Control.GateInstruction s →
    Engine.step P s (.run i) = .next u es →
    (∀ f, stackChange ⟨s, .run i, u, es⟩ = .push f → SlotSaved u f) ∧
      SlotBytesKept h s u ∧ (PhaseLive h → s.RIP ∉ phaseProPCs → R12BytesKept s u)

/-- `GateRunKeeps` from the census tables, given the pointer-store frame. -/
theorem gateRunKeeps_of (ptr : Sub.Pid1Stack.PointerStoreFrame) : GateRunKeeps :=
  fun inv _ _ _ frames arch active gate step =>
    have facts := frames.2.2.2.2.1 active
      (Sub.Pid1Stack.row_of_reached (Census.gate_reached_of_gateInstruction gate))
    have bytes := Sub.Pid1Stack.gate_keeps_bytes ptr inv frames arch facts active gate step
    ⟨Sub.Pid1Stack.gate_pushed inv frames active step, bytes.1, bytes.2⟩

/-- Named fact (program, gate text): a crypto CALL leaves the caller's protected bytes and its
own return slot above the callee's stack and outside the call's output buffer. -/
def CryptoCallApart : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → MachineInv s → StackSwitchR12 h s →
    LiveFrames h s → Sub.Pid1Stack.Pid1Frames h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before) →
    Control.selected s → Control.GateInstruction s →
    Engine.step P s (.run i) = .next u es →
    ∀ im ret, CryptoCall im ⟨s, .run i, u, es⟩ ret → CryptoApart h im ⟨s, .run i, u, es⟩

/-! ### Steps inside a certified crypto call -/

/-- A footprint frame keeps PID 1's byte at an address outside the footprint. -/
private theorem gateByte_of_frame {ws inside s u} (frame : CryptoBridge.FootprintFrame ws inside s u)
    (ref : KernelData.UserExecution s.external pid1) {a : Nat} (lt : a < 2 ^ 64)
    (out : ¬ inside a) : Control.gateByte u a = Control.gateByte s a := by
  have mem := frame.memory ref a 1 (by omega) (fun j hj => by
    have : j = 0 := by omega
    subst this; simpa using out)
  cases hs : Control.gateByte s a with
  | some b => exact Cleanup.gateByte_of_memory (mem.trans (Control.memory_byte hs))
  | none =>
    cases hu : Control.gateByte u a with
    | none => rfl
    | some b =>
      have back := Cleanup.gateByte_of_memory (mem.symm.trans (Control.memory_byte hu))
      rw [hs] at back
      cases back

/-- A BSS byte above the entry `%rsp` and outside the output is outside the call's footprint. -/
private theorem outside_footprint {w : CryptoBridge.Wrapper} {output : Nat × Nat} {sp a : Nat}
    (above : sp ≤ a) (notOut : ¬ CryptoBridge.inRange output a) (lo : 0x408000 ≤ a)
    (hi : a < 0x554728) : ¬ w.writeFootprint output sp sp a := by
  unfold CryptoBridge.Wrapper.writeFootprint CryptoBridge.Wrapper.mayWrite
  rintro (out | ⟨_, lt⟩ | arena)
  · exact notOut out
  · omega
  · cases w <;> simp [CryptoBridge.Wrapper.arena, CryptoBridge.inRange] at arena <;> omega

private theorem cryptoCalls_rows :
    ReleasePC.cryptoCalls.all (fun row =>
      decide (0x400000 ≤ row.1 ∧ row.1 < 0x407000 ∧ row.1 ≠ 0x400083 ∧
        row.1 + 5 = row.2.2 ∧ CallSetup.gateCallLength row.1 = some 5 ∧
        0x4011a0 ≤ row.2.2)) = true := by decide +kernel

private theorem slot_toNat {f : CallFrame} {j : Nat} (hj : j < 8) (hi : f.slot.toNat + 8 ≤ 0x554728) :
    (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The source tuple at an earlier edge (copy of the main proof's `SourceFacts.earlier`, `Machine/Carried.lean`,
which imports `Machine.Extra`). -/
private theorem sourceFacts_earlier {h pre : List Edge} {x : Edge} {tail : List Edge} {s : KernelState}
    (src : SourceFacts h s) (split : h = pre ++ x :: tail) : SourceFacts pre x.before := by
  refine ⟨(src.past split).1.1, (src.past split).1.2, ?_⟩
  intro p y rest cut
  exact src.past (pre := p) (x := y) (tail := rest ++ x :: tail) (by rw [split, cut]; simp)

/-- A step inside a certified crypto call keeps every protected byte: the entry frame keeps
everything at or above the entry `%rsp` outside the output, and the gate placed the caller's
protected bytes and the call's own return slot there at the CALL. -/
theorem crypto_keeps (apart : CryptoCallApart) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before)
    (liveC : Control.LiveCrypto h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    SlotBytesKept h s u ∧ (PhaseLive h → R12BytesKept s u) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  obtain ⟨ord, -, -⟩ := LiveCryptoDF.liveCrypto_step_core inv liveC active step
  obtain ⟨pre, e, suffix, im, ret, hsplit, call, c, edges, notRet, -⟩ := liveC
  have framesE := arch hsplit
  have archE : ∀ {p x t}, pre = p ++ x :: t → Sub.Pid1Stack.Pid1Frames p x.before :=
    fun {_ _ t} sp => arch (tail := t ++ e :: suffix) (by rw [hsplit, sp]; simp)
  have hget : h[pre.length]? = some e := by rw [hsplit]; simp
  obtain ⟨prior, invPre⟩ := inv.prefix pre.length e hget
  rw [hsplit, List.take_left] at invPre
  obtain ⟨hsolo0, hready0, hevent0⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state)
      invPre call
  obtain ⟨_, _, _, hkeepSuffix, r, m, _, hlive⟩ :=
    (privconst% ProvableZdr.Gate.Census.LiveCryptoDF ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
      c c.path c.entry hsolo0 hready0 hevent0 edges notRet
  have frame := c.entryFrame hlive ord
  obtain ⟨ref, _, _⟩ := ord
  -- The CALL edge and its row.
  have row := of_decide_eq_true (List.all_eq_true.mp cryptoCalls_rows _ call.call)
  obtain ⟨loE, hiE, ne83E, add5E, len5E, retLo⟩ := row
  dsimp only at loE hiE ne83E add5E len5E retLo
  have archived := (src.past hsplit).1
  have liveP := archived.2.liveFrames
  have ssP := archived.2.stack
  have miP := archived.1
  rcases e with ⟨eb, ed, ea, ees⟩
  obtain ⟨inputsE, hdecE, ordE⟩ := call.run
  have hevE := call.events
  dsimp only at hdecE hevE ordE invPre liveP ssP miP loE hiE ne83E add5E len5E retLo
  subst hdecE hevE
  have selE : Control.selected eb := by
    obtain ⟨refE, _, _⟩ := ordE
    exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
  have gateE := gateInstruction_of_in_gate' invPre.endpoint.refined.machine selE loE hiE
  have apart := apart invPre (sourceFacts_earlier src hsplit) miP ssP liveP framesE archE selE gateE ordE.step im ret call
  have hscE : stackChange ⟨eb, .run inputsE, ea, []⟩ = .push ⟨⟨eb, .run inputsE, ea, []⟩, 5⟩ := by
    unfold CallSetup.stackChange
    simp [selE, ordE, ne83E, len5E]
  have hcsH : callStack h = ⟨⟨eb, .run inputsE, ea, []⟩, 5⟩ :: callStack pre := by
    have h1 : h = (pre ++ [⟨eb, .run inputsE, ea, []⟩]) ++ suffix := by
      simpa [List.append_assoc] using hsplit
    rw [h1, (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.callStack_append_keep) _ suffix hkeepSuffix,
      CallSetup.callStack_snoc, hscE]
    rfl
  have newNe : (⟨⟨eb, .run inputsE, ea, []⟩, 5⟩ : CallFrame).continuation ≠ 0x400025 :=
    push_cont_ne_400025' hscE (by
      intro eq
      have : eb.RIP.toNat = 0x400020 := by rw [eq]; rfl
      omega)
  have spEq : (⟨⟨eb, .run inputsE, ea, []⟩, 5⟩ : CallFrame).slot.toNat = (ea.regValue .rsp).toNat := by
    have stk := call.stack
    dsimp only at stk
    show (eb.regValue .rsp - 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by
      show (8 : BitVec 64).toNat ≤ (eb.regValue .rsp).toNat
      simp; omega)]
    simp; omega
  -- Every protected byte of `h` is outside the footprint.
  have keepAt : ∀ a, a < 0x554728 → 0x408000 ≤ a →
      (ProtByte pre a ∨ ∃ j < 8, a = (ea.regValue .rsp).toNat + j) →
      Control.gateByte u a = Control.gateByte s a := by
    intro a hi lo prot
    obtain ⟨above, notOut⟩ := apart a prot
    exact gateByte_of_frame frame ref (by omega) (outside_footprint above notOut lo hi)
  refine ⟨?_, ?_⟩
  · intro f member j hj
    obtain ⟨lo, hi⟩ := Sub.Pid1Stack.frame_slot_bounds inv (fun split => (arch split).2.1) member
    rw [slot_toNat hj hi]
    apply keepAt _ (by omega) (by omega)
    rw [hcsH] at member
    rcases List.mem_cons.mp member with rfl | old
    · exact .inr ⟨j, hj, by rw [spEq]⟩
    · exact .inl (.inl ⟨f, old, j, hj, (slot_toNat hj hi).symm⟩)
  · intro phase j hj
    apply keepAt _ (by omega) (by omega)
    refine .inl (.inr ⟨?_, j, hj, rfl⟩)
    obtain ⟨f, member, cont, slot⟩ := phase
    rw [hcsH] at member
    rcases List.mem_cons.mp member with rfl | old
    · exact (newNe cont).elim
    · exact ⟨f, old, cont, slot⟩

/-! ### The stack component across one edge -/

/-- `InvariantExtra.stack_step` from the source tuple, the source `Pid1Frames` and its archive
(whose `Pid1Table` part gives the table facts at a selected gate instruction); pointer stores by the
frame
(`ptr`), crypto CALLs by `CryptoCallApart`. -/
theorem stack_step_proof (ptr : Sub.Pid1Stack.PointerStoreFrame) (cryptoApart : CryptoCallApart)
    {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (frames : Sub.Pid1Stack.Pid1Frames h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Pid1Stack.Pid1Frames pre x.before)
    (step : Engine.step P s d = .next u es) :
    LiveFrames (h ++ [⟨s, d, u, es⟩]) u ∧ StackSwitchR12 (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := src.machine
  have ss := src.extra.stack
  have live := src.extra.liveFrames
  have ihStrong : ∀ (p : List Edge) (e' : Edge) (suf : List Edge) (c : Cursor),
      h = p ++ e' :: suf → Invariant installed p e'.before c → StackAndSwitch p e'.before :=
    fun _ _ _ _ hsp _ => (src.past hsp).1.2.stack.toSS
  have core : LiveFrames (h ++ [⟨s, d, u, es⟩]) u ∧
      (PhaseLive h → (∀ i, d = .run i → Control.selected s → s.RIP ∉ phaseProPCs) →
        R12BytesKept s u) := by
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      have old : SlotBytesKept h s u → ∀ f ∈ callStack h, SlotSaved u f :=
        fun «slots» f member j hj => («slots» f member j hj).trans (live f member j hj)
      rcases inv.endpoint.refined.machine.control active with gateI | liveC
      · obtain ⟨pushed, «slots», r12⟩ := gateRunKeeps_of ptr inv mi ss live frames arch
          active gateI step
        refine ⟨(liveFrames_snoc (h := h) (e := ⟨s, .run i, u, es⟩)).mpr ?_,
          fun phase guard => r12 phase (guard i rfl active)⟩
        cases change : stackChange ⟨s, .run i, u, es⟩ with
        | push f => exact ⟨pushed f change, old «slots»⟩
        | pop => exact fun f member => old «slots» f (List.mem_of_mem_tail member)
        | retire => trivial
        | keep => exact old «slots»
      · obtain ⟨«slots», r12⟩ := crypto_keeps cryptoApart inv src arch liveC active step
        obtain ⟨_, _, _, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
        refine ⟨(liveFrames_snoc (h := h) (e := ⟨s, .run i, u, es⟩)).mpr ?_,
          fun phase _ => r12 phase⟩
        rcases hstk with ⟨_, _, keep⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pop⟩
        · rw [keep]; exact old «slots»
        · rw [pop]; exact fun f member => old «slots» f (List.mem_of_mem_tail member)
    · have notOwn : ∀ i, d = .run i → ¬Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
      have pk := src.extra.prefixData mi
      obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := Extra.ProtByte h) pk src.extra.noKvmDevice mi
        notOwn (fun _ call _ => src.extra.pid1Writes.reply call)
        (fun _ task entry wait _ => src.extra.pid1Writes.resume task entry wait) step
      refine ⟨Sub.Pid1Stack.liveFrames_nonRun inv src arch step notOwn, fun phase _ j hj => ?_⟩
      obtain ⟨f, mem, cont, _⟩ := phase
      exact rel.bytes pk _ (by unfold Pid1BssAddress; omega) (.inr ⟨⟨f, mem, cont⟩, 8 + j, by omega, by omega⟩)
  obtain ⟨liveNext, r12Here⟩ := core
  have ssNext : StackAndSwitch (h ++ [⟨s, d, u, es⟩]) u := by
    by_cases hown : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := hown
      exact (privconst% ProvableZdr.Gate.Census.StackAligned
        ProvableZdr.Gate.Proof.Census.stackAndSwitch_of_pid1Run) live (r12Top' ss) inv active step
        ss.toSS ihStrong
    · exact (privconst% ProvableZdr.Gate.Census.StackAligned
        ProvableZdr.Gate.Proof.Census.stackAndSwitch_of_nonPid1) Sub.Pid1Stack.handlers inv mi step
        (fun i hd sel => hown ⟨i, hd, sel⟩) ss.toSS
  obtain ⟨ph, r12⟩ := r12Slot_and_phaseSlot_step_at Sub.Pid1Stack.handlers inv mi step ss r12Here
  exact ⟨liveNext, ssNext, ph, r12⟩

end ProvableZdr.Gate.Proof.Census.Pid1StackCopy
