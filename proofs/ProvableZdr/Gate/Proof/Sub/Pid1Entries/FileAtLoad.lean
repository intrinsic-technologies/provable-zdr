import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtScrub
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtWrap
import ProvableZdr.Gate.Contracts.Receive.LoadCryptoStep
import ProvableZdr.Gate.Proof.ReceiveWeightsFd

/-! # The model file at the record point: the LOAD arm

After `open_load` returns, LOAD creates the model file and enters the record scrub:

```
400fdc  call 4003b0          open("/m", O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC, 0444)
400fe1  cmp  $-4, %rax
400fe5  je   400fdc          retry on EINTR
400fe7  cmp  $0x7fffffff, %rax
400fed  ja   40114b          give up
400ff3  mov  %eax, 0x5510dc  the descriptor
400ff9  movb $2, 0x5510e0    the state
401000  jmp  40108a          the record scrub
```

The monitor's phase at the wrapper's entry `0x4003b0` is `.creating` by the invariant's own cut
(`CreateOpenCut`), which also covers the retry. In `.creating` no attempt is active, so no child
is outstanding. The walk carries the phase and the four arguments to the SYSCALL, and from the
wrapper's RET the returned value in `%rax` with the created file (`Opened`) to the store at
`0x400ff3`, where the comparison at `0x400fe7` bounds the descriptor.

The edges while PID 1's saved entry is the creating open are the premise `CreateOpenFrame`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open CallSetup Census WriteCensus

/-! ### The creating open -/

/-- The creating open: `0x400fdc` calls the wrapper `0x4003b0`. -/
def openOnce : Wrapper := ⟨0x400fdc, [0x4003b0, 0x4003b7, 0x4003bc, 0x4003c1], 0x4003c6⟩

set_option maxRecDepth 32768 in
theorem openOnce_ok : openOnce.Ok where
  plain := by decide +kernel
  rows := by decide +kernel
  reached := by decide +kernel
  noCall := by decide +kernel
  only := by decide +kernel
  bound := by decide

/-- The monitor is in a creating phase. -/
def Creating (h : List Edge) : Prop :=
  ∃ kw keys, (monAt installed h).session.phase = .creating kw keys

/-- Descriptor `fd` of PID 1 is the model file, open for writing at offset 0: the content of
`Receive.ModelFileReady s 0` other than the descriptor stored at `0x5510dc`. -/
def Created (s : KernelState) (fd : Nat) : Prop :=
  ∃ (opened : OpenFile) (md : FileMetadata) (sz : Nat) (ps : VM.FilePageMap),
    descriptorFile? s pid1 fd = some opened ∧ opened.target = .file 7 ∧ opened.Writable ∧
    opened.offset = 0 ∧ s.external.fileSystem.metadata.get? 7 = some md ∧
    VM.FileWriteInvariant s.external 7 sz ps ∧ Files.WeightsStorage 222 s.external

/-- After the creating open returned `v`: no child is outstanding, and in a WEIGHTS phase the
chunk index is 0 and, when `v` is a descriptor the gate accepts, PID 1 is selected and `v` is the
created file. -/
def Opened (h : List Edge) (s : KernelState) (v : BitVec 64) : Prop :=
  outstandingChild h = none ∧
  ∀ kw keys j, (monAt installed h).session.phase = .weights kw keys j →
    j = 0 ∧ (v.toNat ≤ 0x7fffffff → Control.selected s ∧ Created s v.toNat)

/-- The saved entry of the creating open: number 2 with the path at `0x4070ef`, the flags
`O_WRONLY|O_CREAT|O_EXCL|O_CLOEXEC` and the mode `0444`. -/
def OpenEntry (entry : SyscallEntry) : Prop :=
  Engine.syscallNumber entry.context = 2 ∧
  (Engine.syscallArguments entry.context).arg1 = 0x4070ef ∧
  (Engine.syscallArguments entry.context).arg2 = 0x800c1 ∧
  (Engine.syscallArguments entry.context).arg3 = 0o444

/-- `CreateOpenFrame` with source facts at both ends of the edge (in place of `MachineInv s`). -/
def CreateOpenFrameSrc : Prop :=
  ∀ {h s w d u es v task entry}, Invariant installed h s w → SourceFacts h s →
    Invariant installed (h ++ [⟨s, d, u, es⟩]) u v → SourceFacts (h ++ [⟨s, d, u, es⟩]) u →
    Engine.step P s d = .next u es →
    s.external.task? pid1 = some task → task.phase = .syscall entry →
    entry.returnPoint.rip = 0x4003c8 → OpenEntry entry → Creating h →
    (u.external.task? pid1 = some task ∧ Creating (h ++ [⟨s, d, u, es⟩])) ∨
    (Control.selected u ∧ u.RIP = 0x4003c8 ∧
      Opened (h ++ [⟨s, d, u, es⟩]) u (u.regValue .rax))

/-- In a creating phase no child is outstanding. -/
theorem noChild_creating {h s w} (inv : Invariant installed h s w) (creating : Creating h) :
    outstandingChild h = none := by
  obtain ⟨kw, keys, phase⟩ := creating
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
  unfold Launch.activeChild
  rw [Receive.creating_idle phase]
  rfl

/-! ### The created file across stores -/

theorem created_stores {s u : KernelState} {fd : Nat} (stores : Stores s u)
    (created : Created s fd) : Created u fd := by
  obtain ⟨xs, ext⟩ := stores
  obtain ⟨opened, md, sz, ps, lookup, target, writable, offset, meta7, vm, storage⟩ := created
  obtain ⟨vm', storage'⟩ := Receive.fileWriteInv_of_applyByteStores ext vm storage
  exact ⟨opened, md, sz, ps,
    by simpa [descriptorFile?, KernelData.task?, KernelData.fileTable?, ext] using lookup,
    target, writable, offset, by rw [ext]; exact meta7, vm', storage'⟩

/-- With the descriptor stored, the created file is the ready model file. -/
theorem ready_created {u : KernelState} {fd : Nat} (small : fd ≤ 0x7fffffff)
    (bytes : bytesAt u 0x5510dc (littleBytes 4 fd)) (created : Created u fd) :
    Receive.ModelFileReady u 0 := by
  obtain ⟨opened, md, sz, ps, lookup, target, writable, offset, meta7, vm, storage⟩ := created
  exact ⟨⟨fd, opened, md, sz, ps, small, bytes, lookup, target, writable, offset, meta7, vm,
    storage⟩⟩

/-- A silent instruction keeps the monitor's session. -/
theorem session_nsm {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    {v : Cursor} (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) :
    (monAt installed (h ++ [⟨s, .run i, u, es⟩])).session = (monAt installed h).session :=
  (Launch.monAt_silent_fields invU (run_noCall s i u es) nsm).1

theorem creating_nsm {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    {v : Cursor} (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) (creating : Creating h) :
    Creating (h ++ [⟨s, .run i, u, es⟩]) := by
  obtain ⟨kw, keys, phase⟩ := creating
  exact ⟨kw, keys, by rw [session_nsm invU nsm]; exact phase⟩

/-- `Opened` across an instruction that keeps the kernel data and the value. -/
theorem opened_run {h : List Edge} {s u : KernelState} {i : StepInputs} {es : List Event}
    {v : Cursor} {a b : BitVec 64}
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v) (ext : u.external = s.external)
    (selU : Control.selected u) (same : b = a) (opened : Opened h s a) :
    Opened (h ++ [⟨s, .run i, u, es⟩]) u b := by
  subst same
  refine ⟨(child_run h s i u es).trans opened.1, fun kw keys j phase => ?_⟩
  rw [session_run invU (.of_ext ext)] at phase
  obtain ⟨z, file⟩ := opened.2 kw keys j phase
  exact ⟨z, fun small => ⟨selU, created_stores (.of_ext ext) (file small).2⟩⟩

/-- `Opened` across an edge that is not PID 1's own instruction, while PID 1 is visible. -/
theorem opened_other {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    {ctx : LinuxUser.Machine.ThreadContext} (vis : Control.scrubContext s = some ctx)
    {a : BitVec 64} (opened : Opened h s a) : Opened (h ++ [⟨s, d, u, es⟩]) u a := by
  have idle := idle_visible inv mi opened.1 step notOwn vis
  refine ⟨idle.child, fun kw keys j phase => ?_⟩
  rw [idle.session] at phase
  obtain ⟨z, file⟩ := opened.2 kw keys j phase
  refine ⟨z, fun small => ?_⟩
  obtain ⟨sel, o, md, sz, ps, lookup, target, writable, offset, meta7, vm, storage⟩ := file small
  have solo := Receive.solo_of_selected inv sel opened.1
  obtain ⟨view, _, _, _, _, lookup', meta7', vm', storage'⟩ :=
    Receive.solo_nonrun_preserves_weights (h := h) mi solo (fun i eq => notOwn i eq sel) step
      lookup target meta7 vm storage
  exact ⟨Receive.selected_of_solo (view.solo solo), o, md, sz, ps, lookup', target, writable,
    offset, meta7', vm', storage'⟩

/-! ### The instructions -/

private theorem frame_nil {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    (hw : eff.writes = []) :
    ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_nil, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, false_or] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with hm | hm <;> cases hm) rfl

private theorem frame_reg {eff : X86Proofs.Effect} {s u : KernelState} (holds : eff.Holds s u)
    {n : Nat} (d : BitVec 5) {v : BitVec n}
    (hw : eff.writes = [⟨(Operand.reg d : Operand n), v⟩]) :
    ∀ r : BitVec 5, r ≠ d → u.GPR[gprIndex r] = s.GPR[gprIndex r] := fun r hr =>
  holds.agrees.agree (.reg r) (by
    intro hm
    simp only [Effect.components, hw, List.map_cons, List.map_nil, Write.component,
      Operand.component, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    cases hfl : eff.flags <;> simp only [hfl, List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with hm | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
    · rcases hm with (hm | hm) | hm
      · exact hr (Component.reg.inj hm)
      · cases hm
      · cases hm) rfl

set_option maxRecDepth 32768 in
private theorem check_cmp0 :
    Receive.checkLoadInsn 0x400fe1 (.cmpR64Imm8 0x48 0xf8 0xfc) = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem check_cmp1 :
    Receive.checkLoadInsn 0x400fe7 (.cmpRaxImm32 0x48 0x7fffffff) = true := by decide +kernel

/-- `0x4003b0`: `mov $0x4070ef, %rdi`. -/
theorem mov_rdi {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x4003b0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ u.RIP = 0x4003b7 ∧
      u.regValue .rdi = 0x4070ef := by
  obtain ⟨_, nsm, tab, holds, _⟩ := Receive.LoadOp.step m active 0x4003b0
    (.movR64Imm32 0x48 0xc7 0x4070ef) Receive.check_open_mov0 at_ trivial step
  exact ⟨Receive.selected_of_tables active tab, nsm, holds.rip, holds.writes⟩

/-- `0x4003b7`: `mov $0x800c1, %esi`. -/
theorem mov_rsi {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x4003b7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ u.RIP = 0x4003bc ∧
      u.regValue .rsi = 0x800c1 ∧ u.regValue .rdi = s.regValue .rdi := by
  obtain ⟨_, nsm, tab, holds, _⟩ := Receive.LoadOp.step m active 0x4003b7
    (.movR32Imm32 0xbe 0x800c1) Receive.check_open_mov1 at_ trivial step
  have kp := frame_reg holds 6 rfl
  exact ⟨Receive.selected_of_tables active tab, nsm, holds.rip, holds.writes, kp 7 (by decide)⟩

/-- `0x4003bc`: `mov $0x124, %edx`. -/
theorem mov_rdx {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x4003bc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ u.RIP = 0x4003c1 ∧
      u.regValue .rdx = 0o444 ∧ u.regValue .rdi = s.regValue .rdi ∧
      u.regValue .rsi = s.regValue .rsi := by
  obtain ⟨_, nsm, tab, holds, _⟩ := Receive.LoadOp.step m active 0x4003bc
    (.movR32Imm32 0xba 0x124) Receive.check_open_mov2 at_ trivial step
  have kp := frame_reg holds 2 rfl
  exact ⟨Receive.selected_of_tables active tab, nsm, holds.rip, holds.writes, kp 7 (by decide),
    kp 6 (by decide)⟩

/-- `0x4003c1`: `mov $2, %eax`. -/
theorem mov_rax {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x4003c1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ u.RIP = 0x4003c6 ∧
      u.regValue .rax = 2 ∧ u.regValue .rdi = s.regValue .rdi ∧
      u.regValue .rsi = s.regValue .rsi ∧ u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨_, nsm, tab, holds, _⟩ := Receive.LoadOp.step m active 0x4003c1
    (.movR32Imm32 0xb8 0x2) Receive.check_open_mov3 at_ trivial step
  have kp := frame_reg holds 0 rfl
  exact ⟨Receive.selected_of_tables active tab, nsm, holds.rip, holds.writes, kp 7 (by decide),
    kp 6 (by decide), kp 2 (by decide)⟩

set_option maxRecDepth 32768 in
/-- `0x4003c8`: the wrapper's RET keeps the kernel data and every register but `rsp`. -/
theorem open_ret {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4003c8) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ ∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  have hlo : 0x400000 ≤ s.RIP.toNat := by rw [atPC]; decide
  have hhi : s.RIP.toNat < 0x407000 := by rw [atPC]; decide
  have hsingle : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [atPC]; decide
  have gate := m.gateAt active hlo hhi
  have site : s.RIP ∈ retGuardRows.map RetGuardRow.pc := by rw [atPC]; decide +kernel
  obtain ⟨r, _, hpc⟩ := List.mem_map.mp site
  have pre := r.pre gate hpc.symm i
  obtain ⟨task, live, _⟩ := m.user active
  have text : ∀ x ∈ codeRange s.RIP [0xc3], x ∈ Img.code := by
    rw [atPC]
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x3c8 1 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨code, low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  obtain ⟨v, step, _, holds, back⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready hsingle i)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data s.RIP) _ _)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data s.RIP) _ _) fetch pre
    (refusal_of_codeAt s [0xc3] (by decide) code low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have extEq : v.external = s.external := by
    simpa [retEffect, applyWrites, Write.apply, Operand.write] using back
  exact ⟨extEq, fun q hq => holds.agrees.agree (.reg q) (by
    simp only [retEffect, Effect.components, List.map, Write.component, Operand.component,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h)
    · exact hq (Component.reg.inj h)
    · cases h) rfl⟩

/-- `0x400fe1`: `cmp $-4, %rax`. -/
theorem cmp_eintr {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x400fe1) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.RIP = 0x400fe5 ∧
      ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  obtain ⟨_, _, _, holds, ext⟩ := Receive.LoadOp.step m active 0x400fe1
    (.cmpR64Imm8 0x48 0xf8 0xfc) check_cmp0 at_ trivial step
  exact ⟨ext, holds.rip, frame_nil holds rfl⟩

/-- `0x400fe5`: `je 0x400fdc`. -/
theorem jump_eintr {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x400fe5) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      (u.RIP = 0x400fdc ∨ u.RIP = 0x400fe7) := by
  obtain ⟨_, _, ext, _, regs, rip⟩ := Receive.loadJump_step (pc := 0x400fe5)
    (jf := .jcc8 4 0xf5) (by simp [Receive.loadJumps]) m active at_ step
  refine ⟨ext, regs, ?_⟩
  unfold Receive.jumpNextPC at rip
  dsimp only at rip
  cases cond : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true => rw [cond] at rip; exact .inl (rip.trans (by decide))
  | false => rw [cond] at rip; exact .inr (rip.trans (by decide))

/-- `0x400fe7`: `cmp $0x7fffffff, %rax`. If the following `ja` is not taken, `%rax` is at most
`0x7fffffff`. -/
theorem cmp_limit {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x400fe7) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.RIP = 0x400fed ∧
      (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      (condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = false →
        (s.regValue .rax).toNat ≤ 0x7fffffff) := by
  obtain ⟨_, _, _, holds, ext⟩ := Receive.LoadOp.step m active 0x400fe7
    (.cmpRaxImm32 0x48 0x7fffffff) check_cmp1 at_ trivial step
  refine ⟨ext, holds.rip, frame_nil holds rfl, fun cond => ?_⟩
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide ((s.regValue .rax).toNat < ((0x7fffffff : BitVec 32).signExtend 64).toNat) :=
    holds.flags.1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (s.regValue .rax - (0x7fffffff : BitVec 32).signExtend 64 == 0) := holds.flags.2.2.2.1
  have lit : ((0x7fffffff : BitVec 32).signExtend 64).toNat = 0x7fffffff := by decide
  rw [condHolds_7] at cond
  cases hcf : (StatusFlags.ofRFLAGS u.RFLAGS).CF with
  | true =>
    rw [hcf] at cf
    have lt := of_decide_eq_true cf.symm
    rw [lit] at lt
    omega
  | false =>
    rw [hcf] at cond
    have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true := by simpa using cond
    rw [hz] at zf
    have eq0 : s.regValue .rax - (0x7fffffff : BitVec 32).signExtend 64 = 0 := eq_of_beq zf.symm
    have eq : s.regValue .rax = (0x7fffffff : BitVec 32).signExtend 64 := by
      have h1 := congrArg (· + (0x7fffffff : BitVec 32).signExtend 64) eq0
      simp only [BitVec.sub_add_cancel] at h1
      exact h1.trans (BitVec.zero_add _)
    rw [eq, lit]
    exact Nat.le_refl _

/-- `0x400fed`: `ja 0x40114b`. -/
theorem jump_limit {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (at_ : s.RIP = 0x400fed) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      (u.RIP = 0x40114b ∨
        (condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false ∧ u.RIP = 0x400ff3)) := by
  obtain ⟨_, _, ext, _, regs, rip⟩ := Receive.loadJump_step (pc := 0x400fed)
    (jf := .jcc32 7 0x158) (by simp [Receive.loadJumps]) m active at_ step
  refine ⟨ext, regs, ?_⟩
  unfold Receive.jumpNextPC at rip
  dsimp only at rip
  cases cond : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) with
  | true => rw [cond] at rip; exact .inl (rip.trans (by decide))
  | false => rw [cond] at rip; exact .inr ⟨rfl, rip.trans (by decide)⟩

/-- Rows at `pc` fall through to `nxt`. -/
def fallOk (pc nxt : Nat) (p : BitVec 64 × StepKind) : Bool :=
  p.1.toNat != pc ||
    match p.2 with
    | .ord _ (.fall n) => n.toNat == nxt
    | _ => false

/-- A selected PID-1 instruction at a PC whose rows fall through lands on the next PC. -/
theorem fall_run (pc nxt : Nat) (sweep : All.allEntries.all (fallOk pc nxt) = true)
    (reached : ReleasePC.reached pc = true) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (at_ : s.RIP.toNat = pc) : u.RIP.toNat = nxt := by
  obtain ⟨kind, hmem, hspecFn⟩ := All.stepSpec_of_reached (by rw [at_]; exact reached)
  have hok := List.all_eq_true.mp sweep (s.RIP, kind) hmem
  have hspec := hspecFn inv active rfl step
  unfold fallOk at hok
  rcases (Bool.or_eq_true _ _).mp hok with ne | ok
  · exact ((bne_iff_ne.mp ne) at_).elim
  · cases kind with
    | sys => cases ok
    | ord se np =>
      obtain ⟨_, _, hnp⟩ := hspec
      cases np with
      | fall n => exact (congrArg BitVec.toNat hnp.1).trans (eq_of_beq ok)
      | branch _ _ => cases ok
      | callDirect _ => cases ok
      | callIndirect _ => cases ok
      | rep _ => cases ok
      | switch _ => cases ok
      | ret => cases ok

private theorem stored_little {w : BitVec 32} {fd : Nat} (eq : w.toNat = fd) :
    storedByte w 0 = UInt8.ofNat (fd % 256) ∧ storedByte w 1 = UInt8.ofNat (fd / 256 % 256) ∧
    storedByte w 2 = UInt8.ofNat (fd / 65536 % 256) ∧
    storedByte w 3 = UInt8.ofNat (fd / 16777216 % 256) := by
  subst eq
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp
     simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.reduceMul,
       Nat.reducePow]
     omega)

/-- `0x400ff3`: `mov %eax, 0x5510dc` stores an accepted descriptor as four little-endian
bytes. -/
theorem fd_stored {h s w i u es v} (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (active : Control.selected s) (selU : Control.selected u) (at_ : s.RIP = 0x400ff3)
    (step : Engine.step P s (.run i) = .next u es) {fd : Nat}
    (rax : (s.regValue .rax).toNat = fd) (small : fd ≤ 0x7fffffff) :
    bytesAt u 0x5510dc (littleBytes 4 fd) := by
  have read := Receive.weights_created_fd_store inv.endpoint.refined.machine active at_ step
  have mU := invU.endpoint.refined.machine
  have word : ((s.regValue .rax).setWidth 32).toNat = fd := by
    rw [BitVec.toNat_setWidth, rax]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
  obtain ⟨b0, b1, b2, b3⟩ := stored_little word
  have lit : (0x5510dc : BitVec 64).toNat = 0x5510dc := by decide
  have byte (k : Nat) (lt : k < 4) : Control.gateByte u (0x5510dc + k) =
      some (storedByte ((s.regValue .rax).setWidth 32) k) := by
    have at' := Receive.weights_bss_word_byte mU selU 0x5510dc _ read k (by omega)
      (by rw [lit]; omega) (by rw [lit]; omega)
    rwa [lit] at at'
  rw [Receive.littleBytes4_eq]
  apply Receive.bytesAt_of_gateBytes mU selU
  intro k
  obtain ⟨k, lt⟩ := k
  have lt4 : k < 4 := lt
  have which : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases which with rfl | rfl | rfl | rfl
  · exact (byte 0 (by decide)).trans (congrArg some b0)
  · exact (byte 1 (by decide)).trans (congrArg some b1)
  · exact (byte 2 (by decide)).trans (congrArg some b2)
  · exact (byte 3 (by decide)).trans (congrArg some b3)

/-! ### What the arm carries -/

/-- The registers of the open wrapper, by PC. -/
def OpenArgs (ctx : LinuxUser.Machine.ThreadContext) : Prop :=
  (ctx.RIP.toNat ∈ [0x4003b7, 0x4003bc, 0x4003c1, 0x4003c6] → ctx.get .rdi = 0x4070ef) ∧
  (ctx.RIP.toNat ∈ [0x4003bc, 0x4003c1, 0x4003c6] → ctx.get .rsi = 0x800c1) ∧
  (ctx.RIP.toNat ∈ [0x4003c1, 0x4003c6] → ctx.get .rdx = 0o444) ∧
  (ctx.RIP.toNat = 0x4003c6 → ctx.get .rax = 2)

/-- While the call at `0x400fdc` is on top of the call stack: before the SYSCALL the phase is
creating and the arguments are set; at the RET the open has returned; a saved entry is the
creating open, pending in a creating phase. -/
def Under (h : List Edge) (s : KernelState) : Prop :=
  (∀ ctx, Control.scrubContext s = some ctx →
    (ctx.RIP.toNat ≠ 0x4003c8 → Creating h ∧ OpenArgs ctx) ∧
    (ctx.RIP.toNat = 0x4003c8 → Opened h s (ctx.get .rax))) ∧
  (∀ task entry, s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    task.phase = .syscall entry ∧ OpenEntry entry ∧ Creating h)

/-- At the two last instructions: no child is outstanding, and in a WEIGHTS phase the chunk
index is 0 and the model file is ready at offset 0. -/
def Done (h : List Edge) (s : KernelState) : Prop :=
  outstandingChild h = none ∧
  ∀ kw keys j, (monAt installed h).session.phase = .weights kw keys j →
    j = 0 ∧ Receive.ModelFileReady s 0

/-- The arm's instructions after the call. -/
def loadTail : List Nat :=
  [0x400fe1, 0x400fe5, 0x400fe7, 0x400fed, 0x400ff3, 0x400ff9, 0x401000]

/-- The fact at a visible context after the call, by PC. -/
def TailAt (h : List Edge) (s : KernelState) (ctx : LinuxUser.Machine.ThreadContext) : Prop :=
  (ctx.RIP.toNat ∈ [0x400fe1, 0x400fe5, 0x400fe7] ∧ Opened h s (ctx.get .rax)) ∨
  (ctx.RIP.toNat = 0x400fed ∧ Opened h s (ctx.get .rax) ∧
    (condHolds 7 (StatusFlags.ofRFLAGS ctx.RFLAGS) = false →
      (ctx.get .rax).toNat ≤ 0x7fffffff)) ∨
  (ctx.RIP.toNat = 0x400ff3 ∧ Opened h s (ctx.get .rax) ∧ (ctx.get .rax).toNat ≤ 0x7fffffff) ∨
  (ctx.RIP.toNat ∈ [0x400ff9, 0x401000] ∧ Done h s)

/-- The arm's invariant. -/
def LoadInv (h : List Edge) (s : KernelState) : Prop :=
  (Caller h 0x400fdc → Under h s) ∧
  (∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat ∈ loadTail → TailAt h s ctx)

theorem openArgs_entry {ctx : LinuxUser.Machine.ThreadContext} (pc : ctx.RIP = 0x4003b0) :
    OpenArgs ctx := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro mem; rw [pc] at mem; exact absurd mem (by decide))

/-! ### Sweeps -/

/-- The sources of the arm's instructions after the continuation of the call. -/
def loadSrcs : List Nat := [0x400fe1, 0x400fe5, 0x400fe7, 0x400fed, 0x400ff3, 0x400ff9]

set_option maxRecDepth 32768 in
private theorem sweep_ret : All.allEntries.all (intoOk [] [0x400fe1]) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cont_ret : All.allEntries.all (contOk 0x400fdc [0x400fe1]) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem sweep_tail : All.allEntries.all (intoOk loadSrcs loadTail.tail) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem cont_tail : All.allEntries.all (noContOk loadTail.tail) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem fall_store : All.allEntries.all (fallOk 0x400ff3 0x400ff9) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem fall_state : All.allEntries.all (fallOk 0x400ff9 0x401000) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem lists_checked :
    (loadTail.all fun n => ReleasePC.reached n) = true ∧
    (syscallPCs.all fun pc => !loadTail.contains (BitVec.add pc 2).toNat) = true ∧
    loadTail.contains 0x400000 = false ∧
    gateCallLength 0x400fdc = some 5 ∧
    relativeBranchAt 0x400fdc = some 0x4003b0 := by
  decide +kernel

private theorem tail_reached {n : Nat} (mem : n ∈ loadTail) : ReleasePC.reached n = true :=
  List.all_eq_true.mp lists_checked.1 n mem

/-! ### One edge -/

/-- PID 1's own instruction. -/
theorem load_run {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u v)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (skel : Skel openOnce h s) (held : LoadInv h s) :
    LoadInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have m := inv.endpoint.refined.machine
  have here := selected_visible active
  -- a selected successor inside the wrapper, before the RET
  have inside (selU : Control.selected u) (notRet : u.RIP.toNat ≠ 0x4003c8)
      (creating : Creating (h ++ [⟨s, .run i, u, es⟩]))
      (args : OpenArgs (Machine.ThreadContext.capture u)) :
      Under (h ++ [⟨s, .run i, u, es⟩]) u := by
    refine ⟨fun ctx vis => ?_, fun task entry found carries =>
      (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim⟩
    cases visible_selected selU vis
    exact ⟨fun _ => ⟨creating, args⟩, fun eq => (notRet eq).elim⟩
  refine ⟨fun c => ?_, ?_⟩
  · rcases caller_snoc skel.below c with ⟨keep, old⟩ | ⟨f, _, pc⟩
    · -- inside the wrapper
      obtain ⟨vis0, _⟩ := held.1 old
      obtain ⟨pre0, _⟩ := vis0 _ here
      have inW : s.RIP.toNat ∈ openOnce.pcs := skel.inside old _ here
      simp only [Wrapper.pcs, openOnce, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at inW
      rcases inW with (a | a | a | a) | a | a
      · have at_ : s.RIP = 0x4003b0 := BitVec.toNat_inj.mp a
        obtain ⟨creating, _⟩ := pre0 (by change s.RIP.toNat ≠ _; rw [a]; decide)
        obtain ⟨selU, nsm, uRIP, rdi⟩ := mov_rdi m active at_ step
        refine inside selU (by rw [uRIP]; decide) (creating_nsm invU nsm creating) ?_
        refine ⟨fun _ => rdi, ?_, ?_, ?_⟩ <;>
          (intro mem
           first
           | (change u.RIP.toNat ∈ (_ : List Nat) at mem; rw [uRIP] at mem
              exact absurd mem (by decide))
           | (change u.RIP.toNat = _ at mem; rw [uRIP] at mem; exact absurd mem (by decide)))
      · have at_ : s.RIP = 0x4003b7 := BitVec.toNat_inj.mp a
        obtain ⟨creating, args⟩ := pre0 (by change s.RIP.toNat ≠ _; rw [a]; decide)
        have rdi0 := args.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        obtain ⟨selU, nsm, uRIP, rsi, rdi⟩ := mov_rsi m active at_ step
        refine inside selU (by rw [uRIP]; decide) (creating_nsm invU nsm creating) ?_
        refine ⟨fun _ => rdi.trans rdi0, fun _ => rsi, ?_, ?_⟩ <;>
          (intro mem
           first
           | (change u.RIP.toNat ∈ (_ : List Nat) at mem; rw [uRIP] at mem
              exact absurd mem (by decide))
           | (change u.RIP.toNat = _ at mem; rw [uRIP] at mem; exact absurd mem (by decide)))
      · have at_ : s.RIP = 0x4003bc := BitVec.toNat_inj.mp a
        obtain ⟨creating, args⟩ := pre0 (by change s.RIP.toNat ≠ _; rw [a]; decide)
        have rdi0 := args.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        have rsi0 := args.2.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        obtain ⟨selU, nsm, uRIP, rdx, rdi, rsi⟩ := mov_rdx m active at_ step
        refine inside selU (by rw [uRIP]; decide) (creating_nsm invU nsm creating) ?_
        refine ⟨fun _ => rdi.trans rdi0, fun _ => rsi.trans rsi0, fun _ => rdx, ?_⟩
        intro eq
        change u.RIP.toNat = _ at eq
        rw [uRIP] at eq
        exact absurd eq (by decide)
      · have at_ : s.RIP = 0x4003c1 := BitVec.toNat_inj.mp a
        obtain ⟨creating, args⟩ := pre0 (by change s.RIP.toNat ≠ _; rw [a]; decide)
        have rdi0 := args.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        have rsi0 := args.2.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        have rdx0 := args.2.2.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        obtain ⟨selU, nsm, uRIP, rax, rdi, rsi, rdx⟩ := mov_rax m active at_ step
        exact inside selU (by rw [uRIP]; decide) (creating_nsm invU nsm creating)
          ⟨fun _ => rdi.trans rdi0, fun _ => rsi.trans rsi0, fun _ => rdx.trans rdx0,
            fun _ => rax⟩
      · -- the SYSCALL
        have at_ : s.RIP = 0x4003c6 := BitVec.toNat_inj.mp a
        obtain ⟨creating, args⟩ := pre0 (by change s.RIP.toNat ≠ _; rw [a]; decide)
        have rdi0 : s.regValue .rdi = 0x4070ef :=
          args.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        have rsi0 : s.regValue .rsi = 0x800c1 :=
          args.2.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        have rdx0 : s.regValue .rdx = 0o444 :=
          args.2.2.1 (by change s.RIP.toNat ∈ _; rw [a]; decide)
        have rax0 : s.regValue .rax = 2 := args.2.2.2 a
        obtain ⟨task, entry, _, ext, _, found, phase, _, nr, argsEq, _, _⟩ :=
          Receive.create_open_syscall_issue m active at_ step
        have nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [ext]; rfl
        refine ⟨fun ctx vis => ?_, fun task' entry' found' carries => ?_⟩
        · rw [hidden_of_carries found (.inl phase)] at vis
          cases vis
        · cases Option.some.inj (found.symm.trans found')
          rw [phase] at carries
          cases carries_syscall carries
          refine ⟨phase, ⟨?_, ?_, ?_, ?_⟩, creating_nsm invU nsm creating⟩
          · rw [nr]
            change (((s.regValue .rax).setWidth 32).setWidth 64) = 2
            rw [rax0]
            decide
          · rw [argsEq]; exact rdi0
          · rw [argsEq]; exact rsi0
          · rw [argsEq]; exact rdx0
      · -- the RET pops the call
        obtain ⟨_, pop, _⟩ := openOnce_ok.ret_run inv active step a
        rw [pop] at keep
        cases keep
    · -- the call
      have at_ : s.RIP.toNat = 0x400fdc := pc
      obtain ⟨_, selU, uRIP, _⟩ := Receive.direct_call_with_slot (dest := 0x4003b0) m active
        (by rw [at_]; exact lists_checked.2.2.2.1) (by rw [at_]; exact lists_checked.2.2.2.2)
        step
      exact inside selU (by rw [uRIP]; decide) (invU.endpoint.memory.createOpen selU uRIP)
        (openArgs_entry uRIP)
  · intro ctx vis zone
    rcases pid1_run_row_or_syscall inv active step with row | ⟨task, entry, found, phase, _⟩
    · have selU := selected_of_row row active
      cases visible_selected selU vis
      change u.RIP.toNat ∈ loadTail at zone
      rcases List.mem_cons.mp zone with first | rest
      · -- the continuation of the call: the wrapper's RET
        rcases into_call [] [0x400fe1] 0x400fdc sweep_ret cont_ret
            (fun n mem => tail_reached (by rw [List.mem_singleton.mp mem]; decide))
            inv src active step selU (by rw [first]; exact List.mem_singleton_self _) with from_ | c
        · cases from_
        · have inW : s.RIP.toNat ∈ openOnce.pcs := skel.inside c _ here
          rcases List.mem_append.mp inW with plain | last
          · obtain ⟨_, _, next⟩ := openOnce_ok.plain_run inv active step plain
            rw [first] at next
            exact absurd next (by decide)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
            rcases last with a | a
            · obtain ⟨task, entry, found, phase, _⟩ := openOnce_ok.sys_run inv active step a
              exact (Sub.Pid1Stack.noCarries_of_selected selU found (.inl phase)).elim
            · have at_ : s.RIP = 0x4003c8 := BitVec.toNat_inj.mp a
              obtain ⟨ext, regs⟩ := open_ret m active at_ step
              have opened := ((held.1 c).1 _ here).2 a
              exact .inl ⟨by change u.RIP.toNat ∈ _; rw [first]; decide,
                opened_run invU ext selU (regs 0 (by decide)) opened⟩
      · have from_ := into_plain_src loadSrcs loadTail.tail sweep_tail cont_tail
          (fun n mem => tail_reached (List.mem_cons_of_mem _ mem)) inv src active step selU rest
        have srcTail : s.RIP.toNat ∈ loadTail := by
          simp only [loadSrcs, List.mem_cons, List.not_mem_nil, or_false] at from_
          rcases from_ with a | a | a | a | a | a <;> (rw [a]; decide)
        rcases held.2 _ here srcTail with
          ⟨pc, opened⟩ | ⟨pc, opened, flag⟩ | ⟨pc, opened, small⟩ | ⟨pc, done⟩
        · change s.RIP.toNat ∈ _ at pc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
          rcases pc with a | a | a
          · obtain ⟨ext, uRIP, regs⟩ := cmp_eintr m active (BitVec.toNat_inj.mp a) step
            exact .inl ⟨by change u.RIP.toNat ∈ _; rw [uRIP]; decide,
              opened_run invU ext selU (regs 0) opened⟩
          · obtain ⟨ext, regs, uRIP⟩ := jump_eintr m active (BitVec.toNat_inj.mp a) step
            rcases uRIP with back | on
            · rw [back] at rest
              exact absurd rest (by decide)
            · exact .inl ⟨by change u.RIP.toNat ∈ _; rw [on]; decide,
                opened_run invU ext selU (regs 0) opened⟩
          · obtain ⟨ext, uRIP, regs, flag⟩ := cmp_limit m active (BitVec.toNat_inj.mp a) step
            refine .inr (.inl ⟨by change u.RIP.toNat = _; rw [uRIP]; decide,
              opened_run invU ext selU (regs 0) opened, fun cond => ?_⟩)
            have same : u.regValue .rax = s.regValue .rax := regs 0
            change (u.regValue .rax).toNat ≤ _
            rw [same]
            exact flag cond
        · change s.RIP.toNat = _ at pc
          obtain ⟨ext, regs, out⟩ := jump_limit m active (BitVec.toNat_inj.mp pc) step
          rcases out with away | ⟨cond, uRIP⟩
          · rw [away] at rest
            exact absurd rest (by decide)
          · have same : u.regValue .rax = s.regValue .rax := regs 0
            refine .inr (.inr (.inl ⟨by change u.RIP.toNat = _; rw [uRIP]; decide,
              opened_run invU ext selU (regs 0) opened, ?_⟩))
            change (u.regValue .rax).toNat ≤ _
            rw [same]
            exact flag cond
        · -- the descriptor is stored
          change s.RIP.toNat = _ at pc
          have at_ : s.RIP = 0x400ff3 := BitVec.toNat_inj.mp pc
          have stores := backSpec_gate Census.F400980P2.row400ff3 m active at_ step
          have uRIP := fall_run 0x400ff3 0x400ff9 fall_store (tail_reached (by decide)) inv
            active step pc
          refine .inr (.inr (.inr ⟨by change u.RIP.toNat ∈ _; rw [uRIP]; decide,
            (child_run h s i u es).trans opened.1, fun kw keys j phase => ?_⟩))
          rw [session_run invU stores] at phase
          obtain ⟨z, file⟩ := opened.2 kw keys j phase
          exact ⟨z, ready_created small (fd_stored inv invU active selU at_ step rfl small)
            (created_stores stores (file small).2)⟩
        · change s.RIP.toNat ∈ _ at pc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
          rcases pc with a | a
          · -- the state byte is stored
            have at_ : s.RIP = 0x400ff9 := BitVec.toNat_inj.mp a
            have stores := backSpec_gate Census.F400980P2.row400ff9 m active at_ step
            have uRIP := fall_run 0x400ff9 0x401000 fall_state (tail_reached (by decide)) inv
              active step a
            have fd : ∀ k < 4,
                Control.gateByte u (0x5510dc + k) = Control.gateByte s (0x5510dc + k) :=
              fun k lt => (W400980P2.write400ff9 inv active at_ step).1 _
                (kind_misses (lo := 0x5510dc) (hi := 0x5510e0) (by decide) (by omega)
                  (by omega))
            refine .inr (.inr (.inr ⟨by change u.RIP.toNat ∈ _; rw [uRIP]; decide,
              (child_run h s i u es).trans done.1, fun kw keys j phase => ?_⟩))
            rw [session_run invU stores] at phase
            obtain ⟨z, ready⟩ := done.2 kw keys j phase
            exact ⟨z, ready_stores stores fd ready⟩
          · rw [a] at from_
            exact absurd from_ (by decide)
    · rw [hidden_of_carries found (.inl phase)] at vis
      cases vis

/-- Every other edge. -/
theorem load_other (frame : CreateOpenFrameSrc) {h s w d u es v}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (invU : Invariant installed (h ++ [⟨s, d, u, es⟩]) u v)
    (srcU : SourceFacts (h ++ [⟨s, d, u, es⟩]) u) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s) (skel : Skel openOnce h s)
    (held : LoadInv h s) : LoadInv (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := src.machine
  obtain ⟨nonPid1, keep⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  refine ⟨fun c => ?_, ?_⟩
  · have old : Caller h 0x400fdc := (caller_keep keep _).mp c
    obtain ⟨vis0, saved0⟩ := held.1 old
    -- the edge while the open is pending
    have pending {task : Task} {entry : SyscallEntry}
        (found : s.external.task? pid1 = some task)
        (carries : Coverage.Carries task.phase entry) :
        (u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧ OpenEntry entry ∧
          Creating (h ++ [⟨s, d, u, es⟩])) ∨
        (Control.selected u ∧ u.RIP = 0x4003c8 ∧
          Opened (h ++ [⟨s, d, u, es⟩]) u (u.regValue .rax)) := by
      obtain ⟨phase, entryOk, creating⟩ := saved0 task entry found carries
      have ret : entry.returnPoint.rip = 0x4003c8 :=
        BitVec.toNat_inj.mp (skel.saved old task entry found carries)
      rcases frame inv src invU srcU step found phase ret entryOk creating with
        ⟨same, still⟩ | returned
      · exact .inl ⟨same, phase, entryOk, still⟩
      · exact .inr returned
    refine ⟨fun ctx vis => ?_, fun task entry found carries => ?_⟩
    · rcases nonPid1.visible ctx vis with seen | ⟨task, entry, value, found, carries, rfl⟩
      · obtain ⟨pre0, ret0⟩ := vis0 ctx seen
        refine ⟨fun notRet => ?_, fun atRet => opened_other inv mi step notOwn seen (ret0 atRet)⟩
        obtain ⟨creating, args⟩ := pre0 notRet
        have idle := idle_visible inv mi (noChild_creating inv creating) step notOwn seen
        obtain ⟨kw, keys, phase⟩ := creating
        exact ⟨⟨kw, keys, by rw [idle.session]; exact phase⟩, args⟩
      · rcases pending found carries with ⟨same, phase, _⟩ | ⟨selU, uRIP, opened⟩
        · rw [hidden_of_carries same (.inl phase)] at vis
          cases vis
        · have eq := visible_selected selU vis
          rw [eq]
          refine ⟨fun notRet => (notRet ?_).elim, fun _ => opened⟩
          change u.RIP.toNat = _
          rw [uRIP]
          decide
    · obtain ⟨prev, was, held'⟩ := nonPid1.carries task entry found carries
      rcases pending was held' with ⟨same, phase, entryOk, creating⟩ | ⟨selU, _, _⟩
      · cases Option.some.inj (same.symm.trans found)
        exact ⟨phase, entryOk, creating⟩
      · exact (Sub.Pid1Stack.noCarries_of_selected selU found carries).elim
  · intro ctx vis zone
    rcases nonPid1.visible ctx vis with seen | ⟨task, entry, value, found, carries, rfl⟩
    · rcases held.2 ctx seen zone with
        ⟨pc, opened⟩ | ⟨pc, opened, flag⟩ | ⟨pc, opened, small⟩ | ⟨pc, done⟩
      · exact .inl ⟨pc, opened_other inv mi step notOwn seen opened⟩
      · exact .inr (.inl ⟨pc, opened_other inv mi step notOwn seen opened, flag⟩)
      · exact .inr (.inr (.inl ⟨pc, opened_other inv mi step notOwn seen opened, small⟩))
      · have idle := idle_visible inv mi done.1 step notOwn seen
        refine .inr (.inr (.inr ⟨pc, idle.child, fun kw keys j phase => ?_⟩))
        rw [idle.session] at phase
        obtain ⟨z, ready⟩ := done.2 kw keys j phase
        exact ⟨z, idle.files _ ready⟩
    · obtain ⟨pc, site, rip⟩ := completed_rip mi found carries value
      have ok := List.all_eq_true.mp lists_checked.2.1 pc site
      rw [rip] at zone
      rw [List.contains_iff_mem.mpr zone] at ok
      cases ok

/-! ### The arm -/

/-- The arm's invariant at every reached state with source facts. -/
theorem load_inv (frame : CreateOpenFrameSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : LoadInv h s := by
  refine srcAlong (A := LoadInv) ?_ ?_ inv src
  · intro b s _ loaded
    refine ⟨?_, ?_⟩
    · rintro ⟨f, head, _⟩
      simp [callStack] at head
    · intro ctx vis zone
      obtain ⟨_, t, found, user⟩ := boot_pid1_process loaded
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      rw [Control.bootContext entry ⟨t, found, user⟩ ctx vis] at zone
      have out := lists_checked.2.2.1
      have mem : loadTail.contains 0x400000 = true := List.contains_iff_mem.mpr zone
      rw [mem] at out
      cases out
  · intro h s w d u es v invS srcS invU srcU step ih
    have held : LoadInv h s := ih invS srcS (Nat.le_refl _)
    by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i, rfl, active⟩ := own
      exact load_run invS srcS invU active step (skel openOnce_ok invS srcS) held
    · exact load_other frame invS srcS invU srcU step (fun i eq sel => own ⟨i, eq, sel⟩)
        (skel openOnce_ok invS srcS) held

/-- The LOAD arm at its jump into the record scrub: no child is outstanding, and in a WEIGHTS
phase the chunk index is 0 and the model file is ready at offset 0. The record claim below the
level is not used. -/
theorem load_arm (frame : CreateOpenFrameSrc) :
    ∀ n, RecBelow n → ArmBelow 0x401000 n := by
  intro n _ h s w inv src _ sel pc
  rcases (load_inv frame inv src).2 _ (selected_visible sel)
      (by change s.RIP.toNat ∈ loadTail; rw [pc]; decide) with
    ⟨at_, _⟩ | ⟨at_, _⟩ | ⟨at_, _⟩ | ⟨_, noChild, ready⟩
  · change s.RIP.toNat ∈ _ at at_
    rw [pc] at at_
    exact absurd at_ (by decide)
  · change s.RIP.toNat = _ at at_
    rw [pc] at at_
    exact absurd at_ (by decide)
  · change s.RIP.toNat = _ at at_
    rw [pc] at at_
    exact absurd at_ (by decide)
  · refine .inr ⟨noChild, .inr fun kw keys j phase => ?_⟩
    obtain ⟨z, file⟩ := ready kw keys j phase
    rw [z, Nat.zero_mul]
    exact file

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
