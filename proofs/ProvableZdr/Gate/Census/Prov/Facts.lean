import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Proof.Machine.Defs

/-! Register, spill and footprint assertions for a PID-1 gate instruction.
A caller reference names an outstanding call edge. Memory is always read
through PID 1's mapping, even when interpreting a parked register context. -/

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup

inductive Base where
  | constant (address : Nat)
  | phase
  | argument (depth callPC : Nat) (register : Reg)
  deriving DecidableEq, Repr

def Base.Denotes (h : List Edge) : Base → Nat → Prop
  | .constant address, v => v = address
  | .phase, v => v = Control.phaseSP
  | .argument depth callPC reg, v => ∃ f, (callStack h)[depth]? = some f ∧
      f.edge.before.RIP.toNat = callPC ∧ v = (f.edge.before.regValue reg).toNat

/-- A signed byte offset from the base, computed without modular wraparound. -/
structure Slot where
  base : Base
  offset : Int
  deriving DecidableEq, Repr

def Slot.At (slot : Slot) (h : List Edge) (address : Nat) : Prop :=
  ∃ b, slot.base.Denotes h b ∧ (address : Int) = (b : Int) + slot.offset

/-- Byte observations of one little-endian 64-bit word. The range bound
also rules out asserting that two different integers denote the same word. -/
def WordAt (s : KernelState) (a v : Nat) : Prop :=
  v < 2^64 ∧ a + 8 ≤ 2^64 ∧
    ∀ j < 8, Control.gateByte s (a+j) = some (UInt8.ofNat (v >>> (8*j)))

inductive Origin where
  | base (b : Base)
  | loaded (fromSlot : Slot)
  deriving DecidableEq, Repr

def Origin.Denotes (h : List Edge) (s : KernelState) : Origin → Nat → Prop
  | .base b, v => b.Denotes h v
  | .loaded slot, v => ∃ a, slot.At h a ∧ WordAt s a v

structure Range where
  origin : Origin
  lower : Int
  upper : Int
  deriving DecidableEq, Repr

def Range.Contains (r : Range) (h : List Edge) (s : KernelState) (v : Nat) : Prop :=
  ∃ b, r.origin.Denotes h s b ∧ (b : Int) + r.lower ≤ v ∧ (v : Int) ≤ (b : Int) + r.upper

inductive Location where
  | reg (register : Reg)
  | spill (slot : Slot)
  deriving DecidableEq, Repr

def Location.HasValue (h : List Edge) (s : KernelState) (ctx : ThreadContext) :
    Location → Nat → Prop
  | .reg r, v => v = (ctx.get r).toNat
  | .spill slot, v => ∃ a, slot.At h a ∧ WordAt s a v

structure ValueFact where
  destination : Location
  alternatives : List Range
  deriving DecidableEq, Repr

def ValueFact.Holds (f : ValueFact) (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  ∃ v, f.destination.HasValue h s ctx v ∧ ∃ r ∈ f.alternatives, r.Contains h s v

inductive Count where
  | fixed (bytes : Nat)
  | reg (register : Reg)
  deriving DecidableEq, Repr

def Count.bytes (ctx : ThreadContext) : Count → Nat
  | .fixed n => n
  | .reg r => (ctx.get r).toNat

/-- A half-open object and a pointer/count pair. A zero-width access may
point exactly at the end. The object itself may not wrap the address space. -/
structure Buffer where
  object : Slot
  capacity : Nat
  pointer : Location
  count : Count
  deriving DecidableEq, Repr

def Buffer.Holds (b : Buffer) (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  ∃ obj ptr, b.object.At h obj ∧ b.pointer.HasValue h s ctx ptr ∧
    obj ≤ ptr ∧ ptr + b.count.bytes ctx ≤ obj + b.capacity ∧ obj + b.capacity ≤ 2^64

inductive Access where
  | kernelReads | kernelWrites | kernelReadsWrites
  deriving DecidableEq, Repr

structure ObjectBound where
  start : Slot
  capacity : Nat
  deriving DecidableEq, Repr

/-- `WriteKind.MayWrite` is the actual WRITE census footprint, including
indexed stores, stack pushes and the zero-count REP case. -/
def ObjectBound.Covers (obj : ObjectBound) (wk : WriteCensus.WriteKind)
    (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  ∃ a, obj.start.At h a ∧ a + obj.capacity ≤ 2^64 ∧
    ∀ byte, wk.MayWrite (ctx.install s) byte → a ≤ byte ∧ byte < a + obj.capacity

/-- Alternative cases keep correlated facts together at a control-flow join. -/
structure Case where
  values : List ValueFact := []
  stores : List (WriteCensus.WriteKind × ObjectBound) := []
  buffers : List (Access × Buffer) := []

def Case.Holds (c : Case) (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  (∀ f ∈ c.values, f.Holds h s ctx) ∧
  (∀ p ∈ c.stores, p.2.Covers p.1 h s ctx) ∧
  (∀ p ∈ c.buffers, p.2.Holds h s ctx)

abbrev Table := Nat → Option (List Case)

def HoldsAt (table : Table) (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  ∃ cases, table ctx.RIP.toNat = some cases ∧ ∃ c ∈ cases, c.Holds h s ctx

/-- At a selected gate RET, the active RSP points at the most recent live call slot. -/
def RetAlignedAt (h : List Edge) (s : KernelState) : Prop :=
  0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
    Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
    ∃ f tail, callStack h = f :: tail ∧ s.regValue .rsp = f.slot

/-- The table at each earlier selected edge source, as carried by the history induction. -/
def TableArchive (table : Table) (h : List Edge) : Prop :=
  ∀ {pre e tail}, h = pre ++ e :: tail → Control.selected e.before →
    ReleasePC.reached e.before.RIP.toNat = true → HoldsAt table pre e.before (ThreadContext.capture e.before)

def phaseReadCallers : List Nat := [0x4038d7, 0x403954, 0x405781]

/-- The two phase-frame words needed after the read wrapper returns. -/
def ReadReturnByte (a : Nat) : Prop :=
  (0x447b98 ≤ a ∧ a < 0x447ba0) ∨ (0x447fb0 ≤ a ∧ a < 0x447fb8)

/-- A live phase read preserves these bytes from its caller's pre-instruction state. -/
def ReadReturnFrame (h : List Edge) (s : KernelState) : Prop :=
  ∀ f, (callStack h).head? = some f → f.edge.before.RIP.toNat ∈ phaseReadCallers →
    ∀ a, ReadReturnByte a → Control.gateByte s a = Control.gateByte f.edge.before a

/-- The error-path call to kill retains the phase's session base. -/
def KillReturnBase (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400297 →
    ∀ f, (callStack h).head? = some f → f.edge.before.RIP = 0x40399c →
      s.regValue .rbx = 0x44e040

def cleanupReturnCallers : List Nat := [0x403a64, 0x405d69]

/-- These cleanup invocations restore RBX. The long path also keeps the seal spill. -/
def CleanupReturnFrame (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400509 →
    ∀ f, (callStack h).head? = some f → f.edge.before.RIP.toNat ∈ cleanupReturnCallers →
      s.regValue .rbx = 0x44e040 ∧
        (f.edge.before.RIP.toNat = 0x405d69 → WordAt s (Control.phaseSP + 0x1c8) 0x5510f1)

/-- These two memset calls retain RBX. The scratch clear also keeps the seal spill. -/
def MemsetReturnFrame (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x406714 → ∀ f,
    (callStack h).head? = some f → (f.edge.before.RIP = 0x402bfc ∨ f.edge.before.RIP = 0x40390a) →
    s.regValue .rbx = 0x44e040 ∧
      (f.edge.before.RIP = 0x40390a → WordAt s (Control.phaseSP + 0x1c8) 0x5510f1)

/-- The text and byte encoders retain their cursor pointer across memcpy. -/
def EncoderReturnBase (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x40681e → ∀ f,
    (callStack h).head? = some f → (f.edge.before.RIP = 0x4063f0 ∨ f.edge.before.RIP = 0x406560) →
    s.regValue .rbx = 0x447a50

/-- The chain-independent session-base spans used for ordinary pointer transfers. -/
def sessionRbxRanges : List (Nat × Nat) := [
  (0x4011b4, 0x40122f), (0x4012ad, 0x4012e7), (0x40133a, 0x4013a2),
  (0x4013fd, 0x401dba), (0x401dc5, 0x402bd1), (0x402bdf, 0x4030d6),
  (0x403111, 0x4032bb), (0x4032c7, 0x4033f6), (0x40341a, 0x4036a3),
  (0x403afd, 0x40443f), (0x4046bb, 0x40570e), (0x4057f6, 0x405ce5)]

def sessionRbxSource (pc : Nat) : Bool :=
  sessionRbxRanges.any fun p => decide (p.1 ≤ pc ∧ pc ≤ p.2)

/-- Source-local supplier for the subset of transfers that preserve the session base. -/
def SessionRbxStep (s : KernelState) : Prop :=
  sessionRbxSource s.RIP.toNat = true → Control.selected s → s.RIP ∉ CallSetup.syscallPCs →
  ∀ {i u es}, Engine.step P s (.run i) = .next u es → u.regValue .rbx = 0x44e040

def dropPointerSource (pc : Nat) : Prop := 0x4065d0 ≤ pc ∧ pc ≤ 0x4066c2

def DropRdiStep (s : KernelState) : Prop :=
  dropPointerSource s.RIP.toNat → Control.selected s →
  ∀ {i u es}, Engine.step P s (.run i) = .next u es → u.regValue .rdi = 0x447ac8



instance (pc : Nat) : Decidable (dropPointerSource pc) := by unfold dropPointerSource; infer_instance

def childWrapperEntries : List Nat :=
  [0x400120, 0x400180, 0x4001a0, 0x400240, 0x4002a0, 0x4002c0, 0x400350]

/-- A selected PID-1 instruction cannot enter a child-only wrapper. -/
def ChildWrapperExclusion (s : KernelState) : Prop :=
  ∀ {i u es}, Control.selected s → s.RIP ∉ syscallPCs →
    Engine.step P s (.run i) = .next u es → u.RIP.toNat ∈ childWrapperEntries → False

/-- The independently checked pointer families contribute a source-local proof
for those measured transfers, with no additional history record. -/
def PointerTransferFor (table : Table) (pairs : Nat → Nat → Bool) (h : List Edge)
    (s : KernelState) : Prop :=
  ∀ {i u es}, Control.selected s → s.RIP ∉ syscallPCs → ReleasePC.reached u.RIP.toNat = true →
    pairs s.RIP.toNat u.RIP.toNat = true →
    Engine.step P s (.run i) = .next u es →
    HoldsAt table (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u)

/-- The two PCs refer to actual machine states. In particular a RET uses
the post-step RIP, and a REP may remain at its own address. The history used
to interpret caller arguments is advanced by exactly this instruction. -/
def Preserves (table : Table) (pointerPairs : Nat → Nat → Bool) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    LiveFrames h s → RetAlignedAt h s → (∀ e ∈ h, MachineInv e.before) → TableArchive table h →
    ReadReturnFrame h s → KillReturnBase h s → CleanupReturnFrame h s → MemsetReturnFrame h s → EncoderReturnBase h s → ChildWrapperExclusion s → PointerTransferFor table pointerPairs h s →
    s.RIP ∉ syscallPCs → HoldsAt table h s (ThreadContext.capture s) →
    Engine.step P s (.run i) = .next u es → ReleasePC.reached u.RIP.toNat = true →
    HoldsAt table (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u)

end ProvableZdr.Gate.Proof.Census.Prov
