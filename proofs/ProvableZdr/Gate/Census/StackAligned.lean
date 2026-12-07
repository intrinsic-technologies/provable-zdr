import ProvableZdr.Gate.Census.FrameTable
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Census.R12Steps
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Boot.Fetch

/-! # Joint forward stack-alignment and switch-bound induction (Leaf 5 + unconditional Leaves 1–4)

Proves `StackAndSwitch h s` for every `Invariant installed h s w` by strong induction on `h.length`
using ONLY:
* the 4,841-PC gate census (`Census.All`),
* the certified crypto bodies (`LiveCryptoDF`),
* the 14 single-step switch-guard lemmas (`SwitchBounds`),
* the static 4,841-PC frame/switch table (`FrameTable`),
* the full-context non-PID-1 step frame (`NonPid1Frame`),
* the 8 `%r12`-tracking step lemmas (`0x400016`, `0x400019`, `0x4057ec`..`0x4057f5`), and
* the explicit named upstream premises (`Coverage.Pid1LiveFramesOwn`, `ReachedMachineInv`,
  `Pid1HandlerPremises`, and `PhaseR12Saved`).

Zero dependency on `GateTransferCoverage`, `PriorTransfers`, or `RetTransfer`!

Closes:
* **Leaf 5 (`Receive.Pid1RetAlignedOwn`)** — verbatim `Contracts/Receive/ReqEndPrelude.lean:51`;
* **Unconditional `SwitchBounds`** — immediately discharging **Leaves 1, 3, and 4**
  (`StrictPid1Run`, `Pid1Phase.Pid1RunCensus`, `Launch.Pid1NoNonRetToPrepCont`,
  `Receive.Pid1OnlyStartEntersMain`) with ZERO `GateTransferCoverage` dependency! -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup FrameTable

attribute [local irreducible] FrameTable.frameOf

/-! ### Explicit named upstream premise for `gate_phase`'s saved `%r12` slot + Leaf 5 statement -/

/-- Local frame alignment and saved return slot at every selected gate RET in strict prefixes
of `h` (exact verbatim `CallSetup.FramesAt`). -/
def FramesAt (h : List Edge) : Prop :=
  ∀ {pre : List Edge} {e : Edge} {tail : List Edge},
    h = pre ++ e :: tail → Control.selected e.before → Pid1Phase.RetSuccessor e.before →
    ∃ f older, callStack pre = f :: older ∧ stackPtr e.before = f.slot ∧ SlotSaved e.before f

/-- The 5 instructions of `gate_phase`'s prologue before `push %r12` completes (`0x4011a0..0x4011a7`). -/
def phaseProPCs : List (BitVec 64) :=
  [0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7]

/-! ### Joint stack-alignment and switch-bound forward invariant -/

/-- No frame on `cs` is `gate_phase`'s return frame (`continuation = 0x400025`). -/
def NoPhaseInStack (cs : List CallFrame) : Prop :=
  ∀ f ∈ cs, f.continuation ≠ 0x400025

/-- PID 1 has no pending or blocked syscall entry. -/
def SyscallEmpty (s : KernelState) : Prop :=
  ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry

/-- Well-formedness of the call stack (terminates cleanly at `.any` continuations so
`#[noreturn]` panics and calls from `gate_stop` require nothing below their frame). -/
def CallStackWellFormed : List CallFrame → Prop
  | [] => True
  | f :: tail =>
    match frameOf f.continuation.toNat with
    | .any => True
    | .boot | .r12Ready | .phasePro _ | .phaseEpi _ => False
    | .pivot =>
      f.continuation = 0x400025 ∧ f.slot = 0x447ff8 ∧
        (∃ g t', tail = g :: t' ∧ g.continuation ≠ 0x400025) ∧
        NoPhaseInStack tail ∧
        CallStackWellFormed tail
    | .rel off mode =>
      (∃ g t', tail = g :: t' ∧ f.slot + 8 = g.slot + BitVec.ofNat 64 off ∧
        (mode = .phase → ∃ h' t'', t' = h' :: t'' ∧ g.continuation = 0x400025 ∧
          g.slot = 0x447ff8 ∧ h'.continuation ≠ 0x400025 ∧ NoPhaseInStack (h' :: t'')) ∧
        (mode = .main → NoPhaseInStack (g :: t')) ∧
        (mode = .shared → g.continuation ≠ 0x400025)) ∧
      CallStackWellFormed tail

/-- Alignment predicate parameterized by `FrameSpec` so rewriting `Gate.frameOf ctx.RIP.toNat` reduces cleanly. -/
def AlignedAtSpec (spec : FrameSpec) (cs : List CallFrame) (ctx : Machine.ThreadContext) : Prop :=
  match spec with
  | .any => True
  | .boot => NoPhaseInStack cs
  | .r12Ready =>
    ∃ f tail, cs = f :: tail ∧ f.continuation ≠ 0x400025 ∧ NoPhaseInStack (f :: tail) ∧
      ctx.get .rsp = f.slot - 8 ∧ ctx.get .r12 = f.slot - 8 ∧ CallStackWellFormed cs
  | .pivot =>
    ∃ f tail, cs = f :: tail ∧ f.continuation ≠ 0x400025 ∧ NoPhaseInStack (f :: tail) ∧
      ctx.get .rsp = 0x448000 ∧ ctx.get .r12 = f.slot - 8 ∧ CallStackWellFormed cs
  | .phasePro off =>
    ∃ f g tail, cs = f :: g :: tail ∧ f.continuation = 0x400025 ∧ f.slot = 0x447ff8 ∧
      g.continuation ≠ 0x400025 ∧ NoPhaseInStack (g :: tail) ∧
      ctx.get .rsp = f.slot + BitVec.ofNat 64 off ∧ ctx.get .r12 = g.slot - 8 ∧
      CallStackWellFormed cs
  | .phaseEpi off =>
    ∃ f g tail, cs = f :: g :: tail ∧ f.continuation = 0x400025 ∧ f.slot = 0x447ff8 ∧
      g.continuation ≠ 0x400025 ∧ NoPhaseInStack (g :: tail) ∧
      ctx.get .rsp = f.slot + BitVec.ofNat 64 off ∧ ctx.get .r12 = g.slot - 8 ∧
      CallStackWellFormed cs
  | .rel off mode =>
    ∃ f tail, cs = f :: tail ∧ ctx.get .rsp = f.slot + BitVec.ofNat 64 off ∧
      (mode = .phase → ∃ g t', tail = g :: t' ∧ f.continuation = 0x400025 ∧
        f.slot = 0x447ff8 ∧ g.continuation ≠ 0x400025 ∧ NoPhaseInStack (g :: t')) ∧
      (mode = .main → NoPhaseInStack (f :: tail)) ∧
      (mode = .shared → f.continuation ≠ 0x400025) ∧
      CallStackWellFormed cs

/-- Alignment of a visible PID-1 `ThreadContext` against `callStack h`. -/
def AlignedAt (cs : List CallFrame) (ctx : Machine.ThreadContext) : Prop :=
  AlignedAtSpec (frameOf ctx.RIP.toNat) cs ctx

/-- Every pending/blocked PID-1 syscall entry completes to an aligned, non-switch-interior context. -/
def SyscallAligned (cs : List CallFrame) (s : KernelState) : Prop :=
  ∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    (∀ v, AlignedAt cs (entry.complete v)) ∧ (∀ v, SwitchGuardedCtx (entry.complete v))

/-- Joint forward invariant: visible alignment, syscall-entry alignment, and switch-guard tracking. -/
structure StackAndSwitch (h : List Edge) (s : KernelState) : Prop where
  visible : ∀ ctx, Control.scrubContext s = some ctx → AlignedAt (callStack h) ctx
  syscalls : SyscallAligned (callStack h) s
  switch : SwitchGuarded s

/-- Forward invariant for `gate_phase`'s saved `%r12` slot at `0x447fd0`:
either PID 1 is currently inside the 5-instruction `gate_phase` prologue (`0x4011a0..0x4011a7`)
with no pending syscall and `gate_phase`'s frame on top, OR every live `gate_phase` frame
`callStack h = above ++ f :: g :: below` (`f.continuation = 0x400025`) has `R12SlotSaved s (g.slot - 8)`. -/
def R12SlotInv (h : List Edge) (s : KernelState) : Prop :=
  (∃ f g below, callStack h = f :: g :: below ∧ f.continuation = 0x400025 ∧ f.slot = 0x447ff8 ∧
    (∀ ctx, Control.scrubContext s = some ctx → ctx.RIP ∈ phaseProPCs) ∧
    SyscallEmpty s) ∨
  (∀ {above f g below}, callStack h = above ++ f :: g :: below →
    f.continuation = 0x400025 → R12SlotSaved s (g.slot - 8))

/-- Extended joint forward invariant tracking `StackAndSwitch` together with `gate_phase`'s
return slot address (`0x447ff8`) and saved `%r12` slot (`0x447fd0`). -/
structure StackSwitchR12 (h : List Edge) (s : KernelState) : Prop where
  toSS : StackAndSwitch h s
  phaseSlot : ∀ f ∈ callStack h, f.continuation = 0x400025 → f.slot = 0x447ff8
  r12Slot : R12SlotInv h s

/-! ### Arithmetic and helper lemmas -/

private theorem capture_rip (s : KernelState) : (Machine.ThreadContext.capture s).RIP = s.RIP := rfl

private theorem capture_rsp (s : KernelState) : (Machine.ThreadContext.capture s).get .rsp = stackPtr s := rfl

private theorem phase_eq_user_of_isUser {ph : Task.Phase} (h : ph.isUser = true) : ph = .user := by
  cases ph <;> first | rfl | cases h

private theorem bitvec_add_ofNat_mod (x : BitVec 64) (a : Nat) (d : BitVec 64) :
    (x + BitVec.ofNat 64 a) + d = x + BitVec.ofNat 64 ((a + d.toNat) % 2 ^ 64) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.toNat_inj.mp
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sub_eight_eq_add (x : BitVec 64) :
    x - 8 = x + BitVec.ofNat 64 0xfffffffffffffff8 := by
  have h : (-8 : BitVec 64) = BitVec.ofNat 64 0xfffffffffffffff8 := by decide
  rw [← h, BitVec.sub_eq_add_neg]

private theorem gateCall_savedCont {h f} (member : f ∈ callStack h) :
    CallSetup.savedContinuation f.continuation.toNat = true := by
  obtain ⟨_, _, _, _, _, hlen⟩ := callStack_origin member
  obtain ⟨row, listed, atRow, size⟩ := gateCallSite_of_length hlen
  have h1 := List.all_eq_true.mp FrameTable.gateCallSites_savedCont row listed
  simpa only [CallFrame.continuation, atRow, ← size] using h1

private theorem not_mem_of_contains_false {xs : List Nat} {n : Nat}
    (h : (!xs.contains n) = true) : n ∉ xs := by
  simp only [Bool.not_eq_true'] at h
  intro hm
  have hc : xs.contains n = true := List.contains_iff_mem.mpr hm
  rw [hc] at h; cases h

private theorem switchGuardedCtx_of_not_savedCont {ctx : Machine.ThreadContext}
    (h : CallSetup.savedContinuation ctx.RIP.toNat = true) : SwitchGuardedCtx ctx := by
  apply switchGuardedCtx_of_not_interior
  intro hm
  have h1 := List.all_eq_true.mp FrameTable.savedCont_not_switchInterior ctx.RIP.toNat hm
  simp [h] at h1

/-! ### Base case (boot) -/

private theorem stackAndSwitch_boot {s w} (inv : Invariant installed [] s w) :
    StackAndSwitch [] s := by
  have hreach := inv.reached
  generalize hnil : ([] : List Edge) = h0 at hreach
  cases hreach with
  | boot _ loaded =>
    have bm := boot_machine (img := Img.image) rfl loaded
    obtain ⟨ref, _, _⟩ := bm.user
    have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
    have huser : ref.task.phase = .user := phase_eq_user_of_isUser ref.user
    have hcur : s.external.current = some pid1 := ref.selected
    have hsel : Control.selected s := ⟨hcur, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
    refine ⟨?_, ?_, ?_⟩
    · intro ctx hsc
      have heq : Machine.ThreadContext.capture s = ctx :=
        Option.some.inj ((Control.activeContext hsel.1 hsel.2).symm.trans hsc)
      rw [← heq, AlignedAt, capture_rip, bm.entry,
          show (0x400000 : BitVec 64).toNat = 0x400000 from rfl, FrameTable.boot_frame]
      intro _ hm; simp [callStack] at hm
    · intro task entry found hc
      cases Option.some.inj (htask.symm.trans found)
      rw [huser] at hc
      rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro ctx hsc
      have heq : Machine.ThreadContext.capture s = ctx :=
        Option.some.inj ((Control.activeContext hsel.1 hsel.2).symm.trans hsc)
      rw [← heq]
      apply switchGuardedCtx_of_not_interior
      rw [capture_rip, bm.entry]; decide
  | snoc _ _ =>
    have := congrArg List.length hnil
    simp at this

/-! ### Non-PID-1 step preservation -/

private theorem stackAndSwitch_of_nonPid1 (handlers : Pid1HandlerPremises)
    {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (ih : StackAndSwitch h s) :
    StackAndSwitch (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨hf, hkeep⟩ := nonPid1Frame_step handlers inv mi step notOwn
  have hcs : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, hkeep]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro ctx hsc
    rw [hcs]
    rcases hf.visible ctx hsc with hold | ⟨old, entry, v, was, hc, rfl⟩
    · exact ih.visible ctx hold
    · exact (ih.syscalls old entry was hc).1 v
  · intro task entry found hc
    rw [hcs]
    obtain ⟨old, was, hcOld⟩ := hf.carries task entry found hc
    exact ih.syscalls old entry was hcOld
  · intro ctx hsc
    rcases hf.visible ctx hsc with hold | ⟨old, entry, v, was, hc, rfl⟩
    · exact ih.switch ctx hold
    · exact (ih.syscalls old entry was hc).2 v

/-! ### Helper: `SyscallAligned` is vacuous whenever `Control.selected u` -/

private theorem syscallAligned_of_selected {cs u} (sel : Control.selected u) :
    SyscallAligned cs u := by
  intro task entry found hc
  have hu : task.phase.isUser = true := by simpa [found] using sel.2
  have huser : task.phase = .user := phase_eq_user_of_isUser hu
  rcases hc with h | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [huser] at h; cases h)

/-! ### Helper: step-edge transition (`fall` / `branch` / `rep` / `switch`) -/

private theorem aligned_of_stepEdge {h s w i u es se np}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (hmem : (s.RIP, .ord se np) ∈ All.allEntries)
    (hse : se.Holds s u i es)
    (hok : FrameTable.stepEdgeOk s.RIP.toNat se u.RIP.toNat = true)
    (hPrev : AlignedAt (callStack h) (Machine.ThreadContext.capture s))
    (hphase : Control.selected s → s.RIP = 0x4057ec →
      ∀ {f g tail}, callStack h = f :: g :: tail → f.continuation = 0x400025 →
      stackTop s = g.slot - 8) :
    AlignedAt (callStack (h ++ [⟨s, .run i, u, es⟩])) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  unfold FrameTable.stepEdgeOk at hok
  dsimp only at hok
  split at hok
  · -- pc = 0x400016 (`mov %rsp, %r12`)
    rename_i hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hcur, hseEq⟩, _⟩, hdst⟩ := hok
    subst hseEq
    have hpcBv : s.RIP = 0x400016 := BitVec.toNat_inj.mp (beq_iff_eq.mp hpc)
    have hr12 := step_400016_r12 m active hpcBv run
    have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, hse.2]; rfl
    rw [AlignedAt, capture_rip, hcur] at hPrev
    dsimp only [AlignedAtSpec] at hPrev
    obtain ⟨f, tail, hcsS, hrspS, _, hmain, _, hwf⟩ := hPrev
    have hno : NoPhaseInStack (f :: tail) := hmain rfl
    rw [AlignedAt, capture_rip, hdst, hcs]
    dsimp only [AlignedAtSpec]
    refine ⟨f, tail, hcsS, hno f List.mem_cons_self, hno, ?_, ?_, hwf⟩
    · change stackPtr u = f.slot - 8
      rw [hse.1]
      exact hrspS.trans (sub_eight_eq_add f.slot).symm
    · change u.regValue .r12 = f.slot - 8
      rw [hr12]
      exact hrspS.trans (sub_eight_eq_add f.slot).symm
  · split at hok
    · -- pc = 0x400019 (`lea ..., %rsp`)
      rename_i _ hpc
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨hcur, hseEq⟩, _⟩, hdst⟩ := hok
      subst hseEq
      have hpcBv : s.RIP = 0x400019 := BitVec.toNat_inj.mp (beq_iff_eq.mp hpc)
      have hr12 := step_400019_r12 m active hpcBv run
      have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc, hse.2]; rfl
      rw [AlignedAt, capture_rip, hcur] at hPrev
      dsimp only [AlignedAtSpec] at hPrev
      obtain ⟨f, tail, hcsS, hfNe, hno, _, hr12S, hwf⟩ := hPrev
      rw [AlignedAt, capture_rip, hdst, hcs]
      dsimp only [AlignedAtSpec]
      refine ⟨f, tail, hcsS, hfNe, hno, hse.1, ?_, hwf⟩
      change u.regValue .r12 = f.slot - 8
      rw [hr12]; exact hr12S
    · split at hok
      · -- pc = 0x400025 (`mov %r12, %rsp`)
        rename_i _ _ hpc
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨⟨hcur, hseEq⟩, _⟩, hdst⟩ := hok
        subst hseEq
        have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
          rw [callStack_snoc, hse.2]; rfl
        rw [AlignedAt, capture_rip, hcur] at hPrev
        dsimp only [AlignedAtSpec] at hPrev
        obtain ⟨f, tail, hcsS, _, hno, _, hr12S, hwf⟩ := hPrev
        rw [AlignedAt, capture_rip, hdst, hcs]
        dsimp only [AlignedAtSpec]
        refine ⟨f, tail, hcsS, ?_, (fun h => by cases h), (fun _ => hno), (fun h => by cases h), hwf⟩
        change stackPtr u = f.slot + BitVec.ofNat 64 0xfffffffffffffff8
        rw [hse.1]
        exact hr12S.trans (sub_eight_eq_add f.slot)
      · split at hok
        · -- pc = 0x4011a7 (`push %r12` at end of `gate_phase` prologue)
          rename_i _ _ _ hpc
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨⟨⟨hcur, hseEq⟩, _⟩, hdst⟩ := hok
          subst hseEq
          have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
            rw [callStack_snoc, hse.2]; rfl
          rw [AlignedAt, capture_rip, hcur] at hPrev
          dsimp only [AlignedAtSpec] at hPrev
          obtain ⟨f, g, t', hcsS, hcont, hfSlot, hgNe, hnoG, hrspS, _, hwf⟩ := hPrev
          rw [AlignedAt, capture_rip, hdst, hcs]
          dsimp only [AlignedAtSpec]
          refine ⟨f, g :: t', hcsS, ?_,
            (fun _ => ⟨g, t', rfl, hcont, hfSlot, hgNe, hnoG⟩),
            (fun h => by cases h), (fun h => by cases h), hwf⟩
          change stackPtr u = f.slot + BitVec.ofNat 64 0xffffffffffffffd8
          rw [hse.1]
          exact (congrArg (· + 0xfffffffffffffff8) hrspS).trans
            (bitvec_add_ofNat_mod f.slot 0xffffffffffffffe0 0xfffffffffffffff8)
        · split at hok
          · -- pc = 0x4057ec (`pop %r12` at end of `gate_phase`)
            rename_i _ _ _ _ hpc
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨⟨hcur, hseEq⟩, _⟩, hdst⟩ := hok
            subst hseEq
            have hpcBv : s.RIP = 0x4057ec := BitVec.toNat_inj.mp (beq_iff_eq.mp hpc)
            have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
              rw [callStack_snoc, hse.2]; rfl
            rw [AlignedAt, capture_rip, hcur] at hPrev
            dsimp only [AlignedAtSpec] at hPrev
            obtain ⟨f, tail, hcsS, hrspS, hph, _, _, hwf⟩ := hPrev
            obtain ⟨g, t', rfl, hcont, hfSlot, hgNe, hnoG⟩ := hph rfl
            have hrspEC : stackPtr s = 0x447fd0 := by
              change stackPtr s = f.slot + BitVec.ofNat 64 0xffffffffffffffd8 at hrspS
              rw [hrspS, hfSlot]; decide
            have hr12 := step_4057ec_r12 m active hpcBv hrspEC run
            have htop : stackTop s = g.slot - 8 := hphase active hpcBv hcsS hcont
            rw [AlignedAt, capture_rip, hdst, hcs]
            dsimp only [AlignedAtSpec]
            refine ⟨f, g, t', hcsS, hcont, hfSlot, hgNe, hnoG, ?_, ?_, hwf⟩
            · change stackPtr u = f.slot + BitVec.ofNat 64 0xffffffffffffffe0
              rw [hse.1]
              exact (congrArg (· + 8) hrspS).trans (bitvec_add_ofNat_mod f.slot 0xffffffffffffffd8 8)
            · change u.regValue .r12 = g.slot - 8
              exact hr12.trans htop
          · split at hok
            · -- pc = 0x400083 (`retireConst 0x44e000`)
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              rw [AlignedAt, capture_rip, hok.2]; trivial
            · split at hok
              · -- nxt ∈ anySeeds
                simp only [beq_iff_eq] at hok
                rw [AlignedAt, capture_rip, hok]; trivial
              · -- general case on `cur := Gate.frameOf s.RIP.toNat`
                cases hcur : frameOf s.RIP.toNat with
                | any =>
                  rw [hcur] at hok
                  simp only [beq_iff_eq] at hok
                  rw [AlignedAt, capture_rip, hok]; trivial
                | boot =>
                  rw [hcur] at hok
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                  obtain ⟨hseBoot, hdst⟩ := hok
                  have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
                    rcases hseBoot with rfl | rfl <;> (rw [callStack_snoc, hse.2]; rfl)
                  rw [AlignedAt, capture_rip, hcur] at hPrev
                  rw [AlignedAt, capture_rip, hdst, hcs]
                  exact hPrev
                | r12Ready | pivot =>
                  rw [hcur] at hok; cases hok
                | phasePro off =>
                  rw [hcur] at hok
                  cases se with
                  | add d =>
                    simp only [beq_iff_eq] at hok
                    have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
                      rw [callStack_snoc, hse.2]; rfl
                    rw [AlignedAt, capture_rip, hcur] at hPrev
                    dsimp only [AlignedAtSpec] at hPrev
                    obtain ⟨f, g, t', hcsS, hcont, hfSlot, hgNe, hnoG, hrspS, hr12S, hwf⟩ := hPrev
                    have hpcMem : s.RIP = 0x4011a0 ∨ s.RIP = 0x4011a1 ∨ s.RIP = 0x4011a3 ∨ s.RIP = 0x4011a5 := by
                      have h1 := List.all_eq_true.mp FrameTable.phasePro_add_pcs (s.RIP, .ord (.add d) np) hmem
                      dsimp only at h1
                      rw [hcur] at h1
                      simp only [Bool.or_eq_true, beq_iff_eq] at h1
                      rcases h1 with (((a | b) | c) | d') | e'
                      · exact .inl a
                      · exact .inr (.inl b)
                      · exact .inr (.inr (.inl c))
                      · exact .inr (.inr (.inr d'))
                      · rename_i _ _ _ hneA7 _ _ _
                        have : (s.RIP.toNat == 0x4011a7) = true := by rw [e']; rfl
                        exact (hneA7 this).elim
                    have hr12 : u.regValue .r12 = s.regValue .r12 := by
                      rcases hpcMem with p | p | p | p
                      · have hoff : off = 0 :=
                          FrameSpec.phasePro.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4011a0))
                        exact step_4011a0_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                      · have hoff : off = 0xfffffffffffffff8 :=
                          FrameSpec.phasePro.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4011a1))
                        exact step_4011a1_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                      · have hoff : off = 0xfffffffffffffff0 :=
                          FrameSpec.phasePro.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4011a3))
                        exact step_4011a3_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                      · have hoff : off = 0xffffffffffffffe8 :=
                          FrameSpec.phasePro.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4011a5))
                        exact step_4011a5_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                    rw [AlignedAt, capture_rip, hok, hcs]
                    dsimp only [AlignedAtSpec]
                    refine ⟨f, g, t', hcsS, hcont, hfSlot, hgNe, hnoG, ?_, ?_, hwf⟩
                    · change stackPtr u = f.slot + BitVec.ofNat 64 ((off + d.toNat) % 2 ^ 64)
                      rw [hse.1]
                      exact (congrArg (· + d) hrspS).trans (bitvec_add_ofNat_mod f.slot off d)
                    · change u.regValue .r12 = g.slot - 8
                      rw [hr12]; exact hr12S
                  | _ => simp at hok
                | phaseEpi off =>
                  rw [hcur] at hok
                  cases se with
                  | add d =>
                    simp only [beq_iff_eq] at hok
                    have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
                      rw [callStack_snoc, hse.2]; rfl
                    rw [AlignedAt, capture_rip, hcur] at hPrev
                    dsimp only [AlignedAtSpec] at hPrev
                    obtain ⟨f, g, t', hcsS, hcont, hfSlot, hgNe, hnoG, hrspS, hr12S, hwf⟩ := hPrev
                    have hpcMem : s.RIP = 0x4057ee ∨ s.RIP = 0x4057f0 ∨ s.RIP = 0x4057f2 ∨ s.RIP = 0x4057f4 := by
                      have h1 := List.all_eq_true.mp FrameTable.phaseEpi_add_pcs (s.RIP, .ord (.add d) np) hmem
                      dsimp only at h1
                      rw [hcur] at h1
                      simp only [Bool.or_eq_true, beq_iff_eq] at h1
                      rcases h1 with ((a | b) | c) | d'
                      · exact .inl a
                      · exact .inr (.inl b)
                      · exact .inr (.inr (.inl c))
                      · exact .inr (.inr (.inr d'))
                    have hr12 : u.regValue .r12 = s.regValue .r12 := by
                      rcases hpcMem with p | p | p | p
                      · have hoff : off = 0xffffffffffffffe0 :=
                          FrameSpec.phaseEpi.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4057ee))
                        exact step_4057ee_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                      · have hoff : off = 0xffffffffffffffe8 :=
                          FrameSpec.phaseEpi.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4057f0))
                        exact step_4057f0_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                      · have hoff : off = 0xfffffffffffffff0 :=
                          FrameSpec.phaseEpi.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4057f2))
                        exact step_4057f2_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                      · have hoff : off = 0xfffffffffffffff8 :=
                          FrameSpec.phaseEpi.inj (hcur.symm.trans (by rw [p]; exact FrameTable.frameOf_4057f4))
                        exact step_4057f4_r12 m active p (by change stackPtr s = _ at hrspS; rw [hrspS, hfSlot, hoff]; decide) run
                    rw [AlignedAt, capture_rip, hok, hcs]
                    dsimp only [AlignedAtSpec]
                    refine ⟨f, g, t', hcsS, hcont, hfSlot, hgNe, hnoG, ?_, ?_, hwf⟩
                    · change stackPtr u = f.slot + BitVec.ofNat 64 ((off + d.toNat) % 2 ^ 64)
                      rw [hse.1]
                      exact (congrArg (· + d) hrspS).trans (bitvec_add_ofNat_mod f.slot off d)
                    · change u.regValue .r12 = g.slot - 8
                      rw [hr12]; exact hr12S
                  | _ => simp at hok
                | rel off mode =>
                  rw [hcur] at hok
                  cases se with
                  | keep =>
                    simp only [beq_iff_eq] at hok
                    have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
                      rw [callStack_snoc, hse.2]; rfl
                    rw [AlignedAt, capture_rip, hcur] at hPrev
                    dsimp only [AlignedAtSpec] at hPrev
                    obtain ⟨f, tail, hcsS, hrspS, hph, hmain, hsh, hwf⟩ := hPrev
                    rw [AlignedAt, capture_rip, hok, hcs]
                    dsimp only [AlignedAtSpec]
                    refine ⟨f, tail, hcsS, ?_, hph, hmain, hsh, hwf⟩
                    change stackPtr u = f.slot + BitVec.ofNat 64 off
                    rw [hse.1]; exact hrspS
                  | add d =>
                    simp only [beq_iff_eq] at hok
                    have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
                      rw [callStack_snoc, hse.2]; rfl
                    rw [AlignedAt, capture_rip, hcur] at hPrev
                    dsimp only [AlignedAtSpec] at hPrev
                    obtain ⟨f, tail, hcsS, hrspS, hph, hmain, hsh, hwf⟩ := hPrev
                    rw [AlignedAt, capture_rip, hok, hcs]
                    dsimp only [AlignedAtSpec]
                    refine ⟨f, tail, hcsS, ?_, hph, hmain, hsh, hwf⟩
                    change stackPtr u = f.slot + BitVec.ofNat 64 ((off + d.toNat) % 2 ^ 64)
                    rw [hse.1]
                    exact (congrArg (· + d) hrspS).trans (bitvec_add_ofNat_mod f.slot off d)
                  | _ => simp at hok

/-! ### Helper: CALL transition (`callDirect` / `callIndirect`) -/

private theorem call_cont_toNat {pc : BitVec 64} {len : Nat}
    (hhi : pc.toNat < 0x407000) (hlen : len ≤ 16) :
    (BitVec.add (n := 64) pc (BitVec.ofNat 64 len)).toNat = pc.toNat + len := by
  let x : BitVec 64 := pc
  change (x + BitVec.ofNat 64 len).toNat = pc.toNat + len
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (pc.toNat + len % 2 ^ 64) % 2 ^ 64 = pc.toNat + len
  omega

private theorem aligned_of_call {h s i u es len np}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (hhi : s.RIP.toNat < 0x407000)
    (hmem : (s.RIP, .ord (.callPush len) np) ∈ All.allEntries)
    (hnpCase : (∃ tgt, np = .callDirect tgt) ∨ (∃ tgt, np = .callIndirect tgt))
    (hse : (StackEffect.callPush len).Holds s u i es)
    (hok : FrameTable.callOk s.RIP.toNat len u.RIP.toNat = true)
    (hPrev : AlignedAt (callStack h) (Machine.ThreadContext.capture s)) :
    AlignedAt (callStack (h ++ [⟨s, .run i, u, es⟩])) (Machine.ThreadContext.capture u) := by
  let e : Edge := ⟨s, .run i, u, es⟩
  let f : CallFrame := ⟨e, len⟩
  have hcs : callStack (h ++ [e]) = f :: callStack h := by
    rw [callStack_snoc, hse.2]; rfl
  have hslot : stackPtr u = f.slot := hse.1
  have hslot8 : f.slot + 8 = stackPtr s := by
    change pushAddr s + 8 = stackPtr s
    exact BitVec.sub_add_cancel _ _
  have hlen16 : len ≤ 16 :=
    of_decide_eq_true (List.all_eq_true.mp FrameTable.call_len_le16 (s.RIP, .ord (.callPush len) np) hmem)
  have hcontNat : f.continuation.toNat = s.RIP.toNat + len :=
    call_cont_toNat hhi hlen16
  have hcontNe : s.RIP ≠ 0x400020 → f.continuation ≠ 0x400025 := by
    intro hne heq
    have h1 := List.all_eq_true.mp FrameTable.call_cont_ne_400025 (s.RIP, .ord (.callPush len) np) hmem
    dsimp only at h1
    rcases hnpCase with ⟨tgt, rfl⟩ | ⟨tgt, rfl⟩ <;>
    · simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
      rcases h1 with h20 | hneNat
      · exact hne h20
      · exact hneNat (hcontNat.symm.trans (congrArg BitVec.toNat heq))
  unfold FrameTable.callOk at hok
  dsimp only at hok
  split at hok
  · -- pc = 0x40000a (`call 0x400980`, from `.boot` to `.rel 0 .main`)
    rename_i hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hcur, _⟩, htgtSpec⟩, _⟩, hretSpec⟩ := hok
    rw [AlignedAt, capture_rip, hcur] at hPrev
    have hne20 : s.RIP ≠ 0x400020 := by
      intro eq; rw [eq] at hpc; cases hpc
    have hnoNew : NoPhaseInStack (f :: callStack h) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hcontNe hne20
      · exact hPrev x hm
    rw [AlignedAt, capture_rip, htgtSpec, hcs]
    dsimp only [AlignedAtSpec]
    refine ⟨f, callStack h, rfl, (by rw [capture_rsp, hslot]; simp),
      (fun h => by cases h), (fun _ => hnoNew), (fun h => by cases h), ?_⟩
    unfold CallStackWellFormed
    rw [hcontNat, hretSpec]; trivial
  · split at hok
    · -- pc = 0x400020 (`call 0x4011a0`, from `.pivot` to `.phasePro 0`)
      rename_i _ hpc
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hcur, _⟩, htgtSpec⟩, hretPc⟩, hretSpec⟩ := hok
      have hpcBv : s.RIP = 0x400020 := BitVec.toNat_inj.mp (beq_iff_eq.mp hpc)
      rw [AlignedAt, capture_rip, hcur] at hPrev
      dsimp only [AlignedAtSpec] at hPrev
      obtain ⟨g, t', hcsS, hgNe, hnoG, hrspPivot, hr12S, hwfS⟩ := hPrev
      have hrsp20 : stackPtr s = 0x448000 := hrspPivot
      have hr12U : u.regValue .r12 = g.slot - 8 := (step_400020_r12 m active hpcBv hrsp20 run).trans hr12S
      have hcont25 : f.continuation = 0x400025 := BitVec.toNat_inj.mp (hcontNat.trans hretPc)
      have hfSlot : f.slot = 0x447ff8 := by
        change pushAddr s = 0x447ff8
        change stackPtr s - 8 = 0x447ff8
        rw [hrsp20]
        decide
      have hwf' : CallStackWellFormed (f :: callStack h) := by
        unfold CallStackWellFormed
        rw [hcontNat, hretSpec]
        exact ⟨hcont25, hfSlot, ⟨g, t', hcsS, hgNe⟩, hcsS ▸ hnoG, hwfS⟩
      rw [AlignedAt, capture_rip, htgtSpec, hcs, hcsS]
      dsimp only [AlignedAtSpec]
      exact ⟨f, g, t', rfl, hcont25, hfSlot, hgNe, hnoG,
        (by rw [capture_rsp, hslot]; simp), hr12U, hcsS ▸ hwf'⟩
    · rename_i _ hne20
      have hne20Bv : s.RIP ≠ 0x400020 := fun eq => by
        have := congrArg BitVec.toNat eq
        simp [this] at hne20
      split at hok
      · -- tgt ∈ anySeeds
        simp only [beq_iff_eq] at hok
        rw [AlignedAt, capture_rip, hok]; trivial
      · split at hok
        · -- External LiveCrypto call (`u.RIP < 0x400000 ∨ 0x407000 ≤ u.RIP`)
          rename_i hout
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hout
          rw [AlignedAt, capture_rip, FrameTable.frameOf_outside hout]; trivial
        · -- Normal internal call
          cases hcur : frameOf s.RIP.toNat with
          | any =>
            rw [hcur] at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            rw [AlignedAt, capture_rip, hok.1, hcs]
            dsimp only [AlignedAtSpec]
            refine ⟨f, callStack h, rfl, (by rw [capture_rsp, hslot]; simp),
              (fun h => by cases h), (fun h => by cases h), (fun _ => hcontNe hne20Bv), ?_⟩
            unfold CallStackWellFormed
            rw [hcontNat, hok.2]; trivial
          | rel off mode =>
            rw [hcur] at hok
            rw [AlignedAt, capture_rip, hcur] at hPrev
            dsimp only [AlignedAtSpec] at hPrev
            obtain ⟨g, t', hcsS, hrspS, hphS, hmainS, hshS, hwfS⟩ := hPrev
            cases mode with
            | main =>
              dsimp only at hok
              split at hok
              · -- `gate_main` calling `record_phase` (`0x400014`) -> `.rel 0 .main`
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                have hnoNew : NoPhaseInStack (f :: callStack h) := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hm
                  · exact hcontNe hne20Bv
                  · exact hmainS rfl x (hcsS ▸ hm)
                have hwf' : CallStackWellFormed (f :: callStack h) := by
                  unfold CallStackWellFormed
                  rw [hcontNat, hok.2]
                  exact ⟨⟨g, t', hcsS, hslot8.trans hrspS, hphS, hmainS, hshS⟩, hwfS⟩
                rw [AlignedAt, capture_rip, hok.1, hcs]
                dsimp only [AlignedAtSpec]
                exact ⟨f, callStack h, rfl, (by rw [capture_rsp, hslot]; simp),
                  (fun h => by cases h), (fun _ => hnoNew), (fun h => by cases h), hwf'⟩
              · -- `gate_main` calling shared helper -> `.rel 0 .shared`
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                have hwf' : CallStackWellFormed (f :: callStack h) := by
                  unfold CallStackWellFormed
                  rw [hcontNat, hok.2]
                  exact ⟨⟨g, t', hcsS, hslot8.trans hrspS, hphS, hmainS, hshS⟩, hwfS⟩
                rw [AlignedAt, capture_rip, hok.1, hcs]
                dsimp only [AlignedAtSpec]
                exact ⟨f, callStack h, rfl, (by rw [capture_rsp, hslot]; simp),
                  (fun h => by cases h), (fun h => by cases h), (fun _ => hcontNe hne20Bv), hwf'⟩
            | phase =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              have hwf' : CallStackWellFormed (f :: callStack h) := by
                unfold CallStackWellFormed
                rw [hcontNat, hok.2]
                exact ⟨⟨g, t', hcsS, hslot8.trans hrspS, hphS, hmainS, hshS⟩, hwfS⟩
              rw [AlignedAt, capture_rip, hok.1, hcs]
              dsimp only [AlignedAtSpec]
              exact ⟨f, callStack h, rfl, (by rw [capture_rsp, hslot]; simp),
                (fun h => by cases h), (fun h => by cases h), (fun _ => hcontNe hne20Bv), hwf'⟩
            | shared =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              have hwf' : CallStackWellFormed (f :: callStack h) := by
                unfold CallStackWellFormed
                rw [hcontNat, hok.2]
                exact ⟨⟨g, t', hcsS, hslot8.trans hrspS, hphS, hmainS, hshS⟩, hwfS⟩
              rw [AlignedAt, capture_rip, hok.1, hcs]
              dsimp only [AlignedAtSpec]
              exact ⟨f, callStack h, rfl, (by rw [capture_rsp, hslot]; simp),
                (fun h => by cases h), (fun h => by cases h), (fun _ => hcontNe hne20Bv), hwf'⟩
          | boot | r12Ready | pivot | phasePro _ | phaseEpi _ =>
            rw [hcur] at hok; cases hok

/-! ### Helper: RET transition -/

private theorem aligned_of_ret {h s w i u es} (hlive : LiveFrames h s)
    (inv : Invariant installed h s w) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (hse : StackEffect.retPop.Holds s u i es)
    (hnp : NextPC.ret.Holds s u)
    (hcurOk : (frameOf s.RIP.toNat = .rel 0 .main ∨ frameOf s.RIP.toNat = .rel 0 .shared) ∨
      (s.RIP.toNat = 0x4057f5 ∧ frameOf s.RIP.toNat = .phaseEpi 0))
    (hPrev : AlignedAt (callStack h) (Machine.ThreadContext.capture s)) :
    AlignedAt (callStack (h ++ [⟨s, .run i, u, es⟩])) (Machine.ThreadContext.capture u) ∧
      SwitchGuardedCtx (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  rcases hcurOk with hrel0 | ⟨hpc5, hepi0⟩
  · -- Normal RET at `.rel 0 .main` or `.rel 0 .shared`
    have hnorm : ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot ∧
        f.continuation ≠ 0x400025 ∧ CallStackWellFormed (callStack h) := by
      rcases hrel0 with hmain0 | hsh0
      · rw [AlignedAt, capture_rip, hmain0] at hPrev
        dsimp only [AlignedAtSpec] at hPrev
        obtain ⟨f, tail, hcsS, hrspS, _, hmain, _, hwfS⟩ := hPrev
        exact ⟨f, tail, hcsS, (by rw [← capture_rsp, hrspS]; simp), hmain rfl f List.mem_cons_self, hwfS⟩
      · rw [AlignedAt, capture_rip, hsh0] at hPrev
        dsimp only [AlignedAtSpec] at hPrev
        obtain ⟨f, tail, hcsS, hrspS, _, _, hsh, hwfS⟩ := hPrev
        exact ⟨f, tail, hcsS, (by rw [← capture_rsp, hrspS]; simp), hsh rfl, hwfS⟩
    obtain ⟨f, tail, hcsS, hrsp, hfNe, hwfS⟩ := hnorm
    have hmemF : f ∈ callStack h := hcsS ▸ List.mem_cons_self
    have htop : stackTop s = f.continuation := (hlive f hmemF).stackTop_eq active hrsp
    have huRip : u.RIP = f.continuation := hnp.2.trans htop
    have huRsp : stackPtr u = f.slot + 8 := by rw [hse.1, hrsp]
    have hcsU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
      rw [callStack_snoc, hse.2, hcsS]; rfl
    have hsw : SwitchGuardedCtx (Machine.ThreadContext.capture u) :=
      switchGuardedCtx_of_not_savedCont (by rw [capture_rip, huRip]; exact gateCall_savedCont hmemF)
    refine ⟨?_, hsw⟩
    rw [hcsS] at hwfS
    unfold CallStackWellFormed at hwfS
    rw [AlignedAt, capture_rip, huRip, hcsU]
    cases hfc : frameOf f.continuation.toNat with
    | any => trivial
    | boot | r12Ready | phasePro _ | phaseEpi _ => rw [hfc] at hwfS; exact hwfS.elim
    | pivot =>
      rw [hfc] at hwfS
      exact (hfNe hwfS.1).elim
    | rel off mode =>
      rw [hfc] at hwfS
      dsimp only [AlignedAtSpec]
      obtain ⟨⟨g, t', htail, hslotEq, hph, hmain, hsh⟩, hwfTail⟩ := hwfS
      exact ⟨g, t', htail, huRsp.trans hslotEq, hph, hmain, hsh, hwfTail⟩
  · -- `gate_phase` epilogue RET at `0x4057f5` (`.phaseEpi 0`)
    have hpcBv : s.RIP = 0x4057f5 := BitVec.toNat_inj.mp hpc5
    rw [AlignedAt, capture_rip, hepi0] at hPrev
    dsimp only [AlignedAtSpec] at hPrev
    obtain ⟨f, g, tail, hcsS, hcont, hfSlot, hgNe, hnoG, hrspS, hr12S, hwfS⟩ := hPrev
    have hrsp : stackPtr s = f.slot := by rw [← capture_rsp, hrspS]; simp
    have hmemF : f ∈ callStack h := hcsS ▸ List.mem_cons_self
    have htop : stackTop s = f.continuation := (hlive f hmemF).stackTop_eq active hrsp
    have huRip : u.RIP = 0x400025 := hnp.2.trans (htop.trans hcont)
    have huRsp : stackPtr u = 0x448000 := by
      rw [hse.1, hrsp, hfSlot]; decide
    have hr12U : u.regValue .r12 = g.slot - 8 := (step_4057f5_r12 m active hpcBv run).trans hr12S
    have hcsU : callStack (h ++ [⟨s, .run i, u, es⟩]) = g :: tail := by
      rw [callStack_snoc, hse.2, hcsS]; rfl
    have hsw : SwitchGuardedCtx (Machine.ThreadContext.capture u) :=
      switchGuardedCtx_of_not_savedCont (by rw [capture_rip, huRip, ← hcont]; exact gateCall_savedCont hmemF)
    rw [hcsS] at hwfS
    unfold CallStackWellFormed at hwfS
    rw [hcont, show (0x400025 : BitVec 64).toNat = 0x400025 from rfl, FrameTable.frameOf_400025] at hwfS
    refine ⟨?_, hsw⟩
    rw [AlignedAt, capture_rip, huRip, show (0x400025 : BitVec 64).toNat = 0x400025 from rfl,
        FrameTable.frameOf_400025, hcsU]
    dsimp only [AlignedAtSpec]
    exact ⟨g, tail, rfl, hgNe, hnoG, huRsp, hr12U, hwfS.2.2.2.2⟩

/-! ### Selected PID-1 instruction step (gate text + `LiveCrypto`) -/

private theorem stackAndSwitch_of_pid1Run
    {h s w i u es}
    (hlive : LiveFrames h s)
    (hphase : Control.selected s → s.RIP = 0x4057ec →
      ∀ {f g tail}, callStack h = f :: g :: tail → f.continuation = 0x400025 →
      stackTop s = g.slot - 8)
    (inv : Invariant installed h s w) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (ih : StackAndSwitch h s)
    (ihPrefix : ∀ (pre : List Edge) (e : Edge) (suffix : List Edge) (c : Cursor),
      h = pre ++ e :: suffix → Invariant installed pre e.before c → StackAndSwitch pre e.before) :
    StackAndSwitch (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have hPrevVis : AlignedAt (callStack h) (Machine.ThreadContext.capture s) :=
    ih.visible _ (Control.activeContext active.1 active.2)
  have hPrevSw : SwitchGuardedCtx (Machine.ThreadContext.capture s) :=
    ih.switch _ (Control.activeContext active.1 active.2)
  rcases m.control active with gate | live
  · -- Gate text instruction (`All.stepSpec_of_reached`)
    have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨_, hhi⟩ := LiveCryptoDF.reached_bounds hreached
    obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached hreached
    have hspec := hspecFn inv active rfl step
    have hfrOk := List.all_eq_true.mp FrameTable.allEntries_frameOk (s.RIP, kind) hmem
    have hswOk := List.all_eq_true.mp FrameTable.allEntries_notSwitchInterior (s.RIP, kind) hmem
    cases kind with
    | sys =>
      obtain ⟨task, entry, hfound, hphase, hissued, hrspE, _⟩ := hspec
      have hscNone : Control.scrubContext u = none := by
        simp [Control.scrubContext, hfound, hphase, bind, Option.bind]
      have hnotOrd : ¬ Ordinary pid1 s i u := by
        intro ord
        obtain ⟨ref, _, hrun⟩ := ord
        have hkept := Coverage.Kept.attempt ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i ref (.inl hrun)
        obtain ⟨old, was, hpk⟩ := hkept.saved task hfound
        rw [hphase] at hpk
        have hu : old.phase.isUser = true := by simpa [was] using active.2
        have huser : old.phase = .user := phase_eq_user_of_isUser hu
        rcases hpk with h | ⟨_, h⟩ <;> (rw [huser] at h; cases h)
      have hcsEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc]
        have hkeep : stackChange ⟨s, .run i, u, es⟩ = .keep := by
          unfold stackChange
          dsimp only
          split
          · rename_i hc; exact (hnotOrd hc.2).elim
          · rfl
        rw [hkeep]; rfl
      refine ⟨(fun ctx hsc => by rw [hscNone] at hsc; cases hsc), ?_,
              (fun ctx hsc => by rw [hscNone] at hsc; cases hsc)⟩
      intro t' e' f' hc'
      cases Option.some.inj (hfound.symm.trans f')
      rw [hphase] at hc'
      rcases hc' with hEq | ⟨_, hbad⟩ | ⟨_, hbad⟩
      · cases hEq
        rw [hcsEq]
        have hret2 : (entry.returnPoint.rip).toNat = s.RIP.toNat + 2 := by
          rw [hissued.ret]
          exact call_cont_toNat hhi (by decide)
        refine ⟨fun v => ?_, fun v => ?_⟩
        · dsimp only [entryFrameOk] at hfrOk
          rw [AlignedAt, capture_rip] at hPrevVis
          rw [AlignedAt, syscallComplete_rip, hret2]
          cases hcur : frameOf s.RIP.toNat with
          | any =>
            rw [hcur] at hfrOk
            rw [beq_iff_eq.mp hfrOk]; trivial
          | rel off mode =>
            rw [hcur] at hfrOk hPrevVis
            rw [beq_iff_eq.mp hfrOk]
            dsimp only [AlignedAtSpec] at hPrevVis ⊢
            obtain ⟨f, tail, hcsS, hrspS, hphS, hmainS, hshS, hwfS⟩ := hPrevVis
            refine ⟨f, tail, hcsS, ?_, hphS, hmainS, hshS, hwfS⟩
            rw [syscallComplete_rsp, hrspE]
            exact hrspS
          | boot | r12Ready | pivot | phasePro _ | phaseEpi _ =>
            rw [hcur] at hfrOk; cases hfrOk
        · apply switchGuardedCtx_of_not_interior
          rw [syscallComplete_rip, hissued.ret]
          exact not_mem_of_contains_false
            (List.all_eq_true.mp FrameTable.syscallCont_not_switchInterior s.RIP hissued.site)
      · cases hbad
      · cases hbad
    | ord se np =>
      have row := hspec.1
      have hse := hspec.2.1
      have hnp := hspec.2.2
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      have hscU : Control.scrubContext u = some (Machine.ThreadContext.capture u) :=
        Control.activeContext selU.1 selU.2
      have mkResult : AlignedAt (callStack (h ++ [⟨s, .run i, u, es⟩])) (Machine.ThreadContext.capture u) →
          SwitchGuardedCtx (Machine.ThreadContext.capture u) →
          StackAndSwitch (h ++ [⟨s, .run i, u, es⟩]) u := fun hAl hSw =>
        ⟨fun ctx hsc => by cases Option.some.inj (hscU.symm.trans hsc); exact hAl,
         syscallAligned_of_selected selU,
         fun ctx hsc => by cases Option.some.inj (hscU.symm.trans hsc); exact hSw⟩
      have swOfNotGuard : (s.RIP.toNat ∉ switchGuardPCs → u.RIP.toNat ∉ switchInteriorPCs) →
          SwitchGuardedCtx (Machine.ThreadContext.capture u) := fun hNot => by
        by_cases hgd : s.RIP.toNat ∈ switchGuardPCs
        · exact switchGuardedCtx_of_guard_step m active hPrevSw hgd step
        · exact switchGuardedCtx_of_not_interior (hNot hgd)
      dsimp only [entryFrameOk] at hfrOk
      dsimp only [entryNotSwitchInterior] at hswOk
      cases np with
      | fall nxt =>
        have hrip : u.RIP = nxt := hnp.1
        apply mkResult
        · exact aligned_of_stepEdge inv active step hmem hse (hrip ▸ hfrOk) hPrevVis hphase
        · apply swOfNotGuard; intro hgd
          have hc : switchGuardPCs.contains s.RIP.toNat = false := by
            cases h1 : switchGuardPCs.contains s.RIP.toNat with
            | false => rfl
            | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
          rw [hc] at hswOk
          exact not_mem_of_contains_false (hrip ▸ hswOk)
      | branch tgt fallOpt =>
        cases fallOpt with
        | none =>
          rcases hnp.2.2.2.2 with hrip | ⟨_, hbad, _, _⟩
          · apply mkResult
            · exact aligned_of_stepEdge inv active step hmem hse (hrip ▸ hfrOk) hPrevVis hphase
            · apply swOfNotGuard; intro hgd
              have hc : switchGuardPCs.contains s.RIP.toNat = false := by
                cases h1 : switchGuardPCs.contains s.RIP.toNat with
                | false => rfl
                | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
              rw [hc] at hswOk
              exact not_mem_of_contains_false (hrip ▸ hswOk)
          · cases hbad
        | some fl =>
          simp only [Bool.and_eq_true] at hfrOk
          rcases hnp.2.2.2.2 with hrip | ⟨f, hf, hrip, _⟩
          · apply mkResult
            · exact aligned_of_stepEdge inv active step hmem hse (hrip ▸ hfrOk.1) hPrevVis hphase
            · apply swOfNotGuard; intro hgd
              have hc : switchGuardPCs.contains s.RIP.toNat = false := by
                cases h1 : switchGuardPCs.contains s.RIP.toNat with
                | false => rfl
                | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
              simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hswOk
              exact not_mem_of_contains_false (hrip ▸ hswOk.1)
          · cases Option.some.inj hf
            apply mkResult
            · exact aligned_of_stepEdge inv active step hmem hse (hrip ▸ hfrOk.2) hPrevVis hphase
            · apply swOfNotGuard; intro hgd
              have hc : switchGuardPCs.contains s.RIP.toNat = false := by
                cases h1 : switchGuardPCs.contains s.RIP.toNat with
                | false => rfl
                | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
              simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hswOk
              exact not_mem_of_contains_false (hrip ▸ hswOk.2)
      | rep fl =>
        simp only [Bool.and_eq_true] at hfrOk
        rcases hnp.2.2.2 with hrip | hrip
        · apply mkResult
          · exact aligned_of_stepEdge inv active step hmem hse (hrip ▸ hfrOk.1) hPrevVis hphase
          · apply swOfNotGuard; intro hgd
            have hc : switchGuardPCs.contains s.RIP.toNat = false := by
              cases h1 : switchGuardPCs.contains s.RIP.toNat with
              | false => rfl
              | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
            simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hswOk
            exact not_mem_of_contains_false (hrip ▸ hswOk.1)
        · apply mkResult
          · exact aligned_of_stepEdge inv active step hmem hse (hrip ▸ hfrOk.2) hPrevVis hphase
          · apply swOfNotGuard; intro hgd
            have hc : switchGuardPCs.contains s.RIP.toNat = false := by
              cases h1 : switchGuardPCs.contains s.RIP.toNat with
              | false => rfl
              | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
            simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hswOk
            exact not_mem_of_contains_false (hrip ▸ hswOk.2)
      | switch j =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hfrOk
        obtain ⟨hripJ, hbound⟩ := hnp
        have hlt : (j.index s).toNat < j.count := ih.switch.bound active j hripJ
        have htgt : u.RIP = rodataTarget (j.offset + 8 * (j.index s).toNat) := (hbound hlt).1
        have hmemIdx : (j.index s).toNat ∈ List.range j.count := List.mem_range.mpr hlt
        have hstepOk := List.all_eq_true.mp hfrOk.2 (j.index s).toNat hmemIdx
        apply mkResult
        · exact aligned_of_stepEdge inv active step hmem hse (htgt ▸ hstepOk) hPrevVis hphase
        · apply swOfNotGuard; intro hgd
          have hc : switchGuardPCs.contains s.RIP.toNat = false := by
            cases h1 : switchGuardPCs.contains s.RIP.toNat with
            | false => rfl
            | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
          rw [hc] at hswOk
          exact not_mem_of_contains_false (htgt ▸ List.all_eq_true.mp hswOk (j.index s).toNat hmemIdx)
      | callDirect tgt =>
        cases se with
        | callPush len =>
          have hrip : u.RIP = tgt := hnp.1
          apply mkResult
          · exact aligned_of_call m active step hhi hmem (.inl ⟨tgt, rfl⟩) hse (hrip ▸ hfrOk) hPrevVis
          · apply swOfNotGuard; intro hgd
            have hc : switchGuardPCs.contains s.RIP.toNat = false := by
              cases h1 : switchGuardPCs.contains s.RIP.toNat with
              | false => rfl
              | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
            rw [hc] at hswOk
            exact not_mem_of_contains_false (hrip ▸ hswOk)
        | _ => cases hfrOk
      | callIndirect tgt =>
        cases se with
        | callPush len =>
          have hrip : u.RIP = tgt := hnp.1
          apply mkResult
          · exact aligned_of_call m active step hhi hmem (.inr ⟨tgt, rfl⟩) hse (hrip ▸ hfrOk) hPrevVis
          · apply swOfNotGuard; intro hgd
            have hc : switchGuardPCs.contains s.RIP.toNat = false := by
              cases h1 : switchGuardPCs.contains s.RIP.toNat with
              | false => rfl
              | true => exact (hgd (List.contains_iff_mem.mp h1)).elim
            rw [hc] at hswOk
            exact not_mem_of_contains_false (hrip ▸ hswOk)
        | _ => cases hfrOk
      | ret =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfrOk
        obtain ⟨hseEq, hcurOk⟩ := hfrOk
        subst hseEq
        obtain ⟨hAl, hSw⟩ := aligned_of_ret hlive inv active step hse hnp hcurOk hPrevVis
        exact mkResult hAl hSw
  · -- Inside `Control.LiveCrypto h s`
    obtain ⟨_, rfl, selU, hstk⟩ := LiveCryptoDF.liveCrypto_step_stack inv live active step
    have hscU : Control.scrubContext u = some (Machine.ThreadContext.capture u) :=
      Control.activeContext selU.1 selU.2
    rcases hstk with ⟨_, houtU, _⟩ |
        ⟨pre, ce, suffix, im, ret, hsplit, call, hcsH, _, _, huRip, huSp, _, _, hretHi, hpop⟩
    · -- Still inside crypto (`u.RIP < 0x400000 ∨ 0x407000 ≤ u.RIP`)
      refine ⟨fun ctx hsc => ?_, syscallAligned_of_selected selU, fun ctx hsc => ?_⟩
      · cases Option.some.inj (hscU.symm.trans hsc)
        rw [AlignedAt, capture_rip, FrameTable.frameOf_outside houtU]; trivial
      · cases Option.some.inj (hscU.symm.trans hsc)
        apply switchGuardedCtx_of_not_interior
        rw [capture_rip]
        intro hm
        have hbd : ∀ n ∈ switchInteriorPCs, 0x400000 ≤ n ∧ n < 0x407000 := by decide
        have := hbd _ hm; omega
    · -- Returning from crypto to gate continuation `ret`!
      have hget : h[pre.length]? = some ce := by rw [hsplit]; simp
      obtain ⟨cPre, invPreRaw⟩ := inv.prefix pre.length ce hget
      have invPre : Invariant installed pre ce.before cPre := by
        simpa [hsplit] using invPreRaw
      have ssPre := ihPrefix pre ce suffix cPre hsplit invPre
      obtain ⟨_, _, ordCE⟩ := call.run
      obtain ⟨refCE, _, _⟩ := ordCE
      have selCE : Control.selected ce.before :=
        ⟨refCE.selected, by rw [TaskAt.lookup refCE.toTaskAt]; exact refCE.user⟩
      have hAlCE : AlignedAt (callStack pre) (Machine.ThreadContext.capture ce.before) :=
        ssPre.visible _ (Control.activeContext selCE.1 selCE.2)
      have hcsU : callStack (h ++ [⟨s, .run i, u, []⟩]) = callStack pre := by
        rw [callStack_snoc, hpop, hcsH]; rfl
      have hretNat : u.RIP.toNat = ret := by
        rw [huRip]; simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
      have hfrCE := List.all_eq_true.mp FrameTable.cryptoCalls_frame_rel _ call.call
      dsimp only at hfrCE
      refine ⟨fun ctx hsc => ?_, syscallAligned_of_selected selU, fun ctx hsc => ?_⟩
      · cases Option.some.inj (hscU.symm.trans hsc)
        rw [AlignedAt, capture_rip] at hAlCE
        rw [AlignedAt, capture_rip, hretNat, hcsU]
        cases hcur : frameOf ce.before.RIP.toNat with
        | rel off mode =>
          rw [hcur] at hfrCE hAlCE
          rw [beq_iff_eq.mp hfrCE]
          dsimp only [AlignedAtSpec] at hAlCE ⊢
          obtain ⟨f, tail, hcsPre, hrspPre, hphPre, hmainPre, hshPre, hwfPre⟩ := hAlCE
          exact ⟨f, tail, hcsPre, huSp.trans hrspPre, hphPre, hmainPre, hshPre, hwfPre⟩
        | any | boot | r12Ready | pivot | phasePro _ | phaseEpi _ =>
          rw [hcur] at hfrCE; cases hfrCE
      · cases Option.some.inj (hscU.symm.trans hsc)
        apply switchGuardedCtx_of_not_interior
        rw [capture_rip, hretNat]
        exact not_mem_of_contains_false
          (List.all_eq_true.mp FrameTable.cryptoCalls_cont_not_switchInterior _ call.call)

/-! ### History-local strong induction on `h.length` (uses `MachineInv` only on strict prefixes of `h`) -/

private theorem retAligned_of_stackAndSwitch
    {h s w} (ss : StackAndSwitch h s) (inv : Invariant installed h s w)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3) :
    ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot := by
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have hreached := gate_reached_of_gateInstruction gate
    obtain ⟨kind, hmem, _⟩ := All.stepSpec_of_reached hreached
    have hchk := List.all_eq_true.mp FrameTable.ret_entry_frame_zero (s.RIP, kind) hmem
    dsimp only at hchk
    have hop : (Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) == 0xc3) = true :=
      beq_iff_eq.mpr opcode
    simp only [hop, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hchk
    have hAl := ss.visible (Machine.ThreadContext.capture s) (Control.activeContext active.1 active.2)
    rw [AlignedAt, capture_rip] at hAl
    rcases hchk with (hmain | hsh) | hepi
    · rw [hmain] at hAl
      dsimp only [AlignedAtSpec] at hAl
      obtain ⟨f, tail, hcs, hrsp, _, _, _, _⟩ := hAl
      exact ⟨f, tail, hcs, by rw [← capture_rsp, hrsp]; simp⟩
    · rw [hsh] at hAl
      dsimp only [AlignedAtSpec] at hAl
      obtain ⟨f, tail, hcs, hrsp, _, _, _, _⟩ := hAl
      exact ⟨f, tail, hcs, by rw [← capture_rsp, hrsp]; simp⟩
    · rw [hepi] at hAl
      dsimp only [AlignedAtSpec] at hAl
      obtain ⟨f, g, tail, hcs, _, _, _, _, hrsp, _, _⟩ := hAl
      exact ⟨f, g :: tail, hcs, by rw [← capture_rsp, hrsp]; simp⟩
  · exfalso
    letI : X86.Machine.Bindings := Platform.Profile.bindings 0
    obtain ⟨_, _, _, im, _, _, _, c, _, _, r, _, _, hlive⟩ := live
    have hform := c.cert.covered hlive active.1
    obtain ⟨_, hsite, _⟩ := c.formBytes hform
    have hrip : r.RIP = s.RIP := (c.active hlive active.1).1.rip
    have hout := LiveCryptoDF.crypto_site_outside_gate im hsite
    rw [hrip] at hout
    omega

/-! ### Global corollaries (exact original signatures preserved unchanged!) -/

/-! ### Discharging `PhaseR12Saved` (and history-local `PhaseR12OnPrefixes`) from `PhaseR12SlotStep` -/

private theorem gateInstruction_of_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s := by
  rcases m.control active with gate | live
  · exact gate
  · exfalso
    letI : X86.Machine.Bindings := Platform.Profile.bindings 0
    obtain ⟨_, _, _, im, _, _, _, c, _, _, r, _, _, hlive⟩ := live
    have hform := c.cert.covered hlive active.1
    obtain ⟨_, hsite, _⟩ := c.formBytes hform
    have hrip : r.RIP = s.RIP := (c.active hlive active.1).1.rip
    have hout := LiveCryptoDF.crypto_site_outside_gate im hsite
    rw [hrip] at hout
    omega

private theorem r12Top_of_stackSwitchR12 {h s} (ih : StackSwitchR12 h s) :
    Control.selected s → s.RIP = 0x4057ec →
    ∀ {f g tail}, callStack h = f :: g :: tail → f.continuation = 0x400025 →
    stackTop s = g.slot - 8 := by
  intro active hpc f g tail hcs hcont
  have hAl := ih.toSS.visible _ (Control.activeContext active.1 active.2)
  rw [AlignedAt, capture_rip, hpc, show (0x4057ec : BitVec 64).toNat = 0x4057ec from rfl,
      FrameTable.frameOf_4057ec] at hAl
  dsimp only [AlignedAtSpec] at hAl
  obtain ⟨f', tail', hcs', hrspS, hph, _, _, _⟩ := hAl
  obtain ⟨_, _, _, _, hfSlot, _, _⟩ := hph rfl
  have hrspEC : stackPtr s = 0x447fd0 := by
    change stackPtr s = f'.slot + BitVec.ofNat 64 0xffffffffffffffd8 at hrspS
    rw [hrspS, hfSlot]; decide
  rcases ih.r12Slot with ⟨_, _, _, _, _, _, hpro, _⟩ | hsaved
  · have hmem := hpro _ (Control.activeContext active.1 active.2)
    rw [capture_rip, hpc] at hmem
    simp [phaseProPCs] at hmem
  · exact (hsaved (above := []) hcs hcont).stackTop_eq active hrspEC

private theorem push_cont_ne_400025 {s u : KernelState} {i : StepInputs} {es : List Event}
    {fNew : CallFrame} (hsc : stackChange ⟨s, .run i, u, es⟩ = .push fNew)
    (hne20 : s.RIP ≠ 0x400020) : fNew.continuation ≠ 0x400025 := by
  let e : Edge := ⟨s, .run i, u, es⟩
  have hmem1 : fNew ∈ callStack [e] := by
    change fNew ∈ adjustStack [] (stackChange e)
    rw [hsc]
    exact List.mem_cons_self
  obtain ⟨he, _, _, _, _, hlen⟩ := callStack_origin hmem1
  have hfEdge : fNew.edge = e := List.mem_singleton.mp he
  obtain ⟨row, listed, atRow, size⟩ := gateCallSite_of_length hlen
  have hchk := List.all_eq_true.mp FrameTable.gateCallSites_cont_ne_400025 row listed
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with h20 | hne25
  · exact (hne20 (by simpa [hfEdge, e, h20] using atRow)).elim
  · intro heq
    apply hne25
    simpa only [CallFrame.continuation, atRow, ← size] using heq

end ProvableZdr.Gate.Proof.Census
