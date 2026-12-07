import X86Proofs.Instructions.Call.Triple
import ProvableZdr.Gate.CryptoBridge.Entries
import ProvableZdr.Gate.CryptoBridge.KernelFrame
import ProvableZdr.Gate.CryptoBridge.Writes

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86Proofs X86.UserProcess LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- The linked writable segment of the selected primitive, in bytes. -/
def Wrapper.arena : Wrapper → Nat × Nat
  | .secretKey | .publicKey | .sec1 | .ecdh => (0x300000, 0x11000)
  | .extract | .expand => (0x22000000, 0x1000)
  | .openGcm | .sealGcm => (0x32000000, 0x1000)

def inRange (region : Nat × Nat) (address : Nat) : Prop :=
  region.1 ≤ address ∧ address < region.1 + region.2

/-- The output includes any public header or appended tag. Stack bounds refer to this
invocation's reserved stack; the upper bound excludes the caller's own frame. -/
def Wrapper.mayWrite (w : Wrapper) (output : Nat × Nat) (stackLow callerSP address : Nat) : Prop :=
  inRange output address ∨ (stackLow ≤ address ∧ address < callerSP) ∨ inRange w.arena address

/-- The bare wrapper specifications reserve this many bytes below the entry RSP. -/
def Wrapper.stackBudget : Wrapper → Nat
  | .secretKey => 560
  | .publicKey => 3832
  | .sec1 => 4048
  | .ecdh => 4104
  | .extract => 1792
  | .expand => 2648
  | .openGcm | .sealGcm => 2976

/-- Supply the register values from the measured CALL and the output region of that invocation. -/
def Wrapper.writeFootprint (w : Wrapper) (output : Nat × Nat) (entrySP callerSP : Nat) : Nat → Prop :=
  w.mayWrite output (entrySP - w.stackBudget) callerSP

/-- Frame indexed by the instruction rule’s evaluated write list. The address bound applies
even to a store that writes the original value. The byte equality accounts for backing aliases. -/
structure FootprintFrame (ws : List Write) (inside : Nat → Prop) (s u : KernelState) : Prop where
  tables : KernelTables s u
  exactMem : u.external = (applyWrites s ws).external
  addresses : ∀ w ∈ ws, ∀ a, w.component.Covers a → inside a.toNat
  bytes : ∀ a : BitVec 64, ¬inside a.toNat →
    Memory.byte (Memory.space u.external) u.external.backing a.toNat =
    Memory.byte (Memory.space s.external) s.external.backing a.toNat

/-- Instantiate the frame from the evaluated effect of the instruction at its actual PC.
Separation rules out a written address aliasing an outside byte through a different mapping. -/
theorem FootprintFrame.of_effect {inside s u} {e : Effect} (holds : e.Holds s u)
    (exactMem : u.external = (applyWrites s e.writes).external)
    (bound : ∀ c ∈ e.components, ∀ a, c.Covers a → inside a.toNat)
    (separate : ∀ a : BitVec 64, ¬inside a.toNat → ∀ c ∈ e.components, ∀ w, c.Covers w →
      NoWriteAlias (· = a) (Memory.space s.external) w) : FootprintFrame e.writes inside s u where
  tables := kernelTables_of_effect holds
  exactMem := exactMem
  addresses := fun w mem => bound w.component (Effect.mem_components.mpr (.inl ⟨w, mem, rfl⟩))
  bytes := fun a out => byte_outside holds.agrees a (fun c mem hit => out (bound c mem a hit)) (separate a out)

/-- An instruction with only register writes preserves every virtual byte. Keep the
actual register effects in the index, including any RSP write on return. -/
theorem FootprintFrame.of_noMem {inside s u} (ws : List Write)
    (noMem : ∀ w ∈ ws, w.component.isMem = false)
    (eq : u.external = s.external) : FootprintFrame ws inside s u where
  tables := by simp only [KernelTables, eq]
  exactMem := eq.trans (X86Proofs.applyWrites_external_of_noMem ws s noMem).symm
  addresses := by
    intro w mem a hit
    have off := noMem w mem
    cases h : w.component <;> simp_all [Component.Covers, Component.isMem]
  bytes := by simp only [eq, implies_true]

/-- Instructions with an empty evaluated write list. -/
theorem FootprintFrame.of_eq {inside s u} (eq : u.external = s.external) : FootprintFrame [] inside s u where
  tables := by simp only [KernelTables, eq]
  exactMem := eq
  addresses := by simp
  bytes := by simp only [eq, implies_true]

private theorem readByte_of_eq {space : AddressSpace} {x y : BackingStore} {a : Nat}
    (byte : Memory.byte space x a = Memory.byte space y a) :
    space.readByte? x .read a = space.readByte? y .read a := by
  cases h : space.resolve a with
  | none => simp [AddressSpace.readByte?, h]
  | some cell =>
    obtain ⟨m, page, off⟩ := cell
    simp [Memory.byte, Memory.location, h] at byte
    simp [AddressSpace.readByte?, h, byte]

private theorem prefix_of_eq {space : AddressSpace} {x y : BackingStore} (a n : Nat)
    (byte : ∀ j < n, Memory.byte space x (a+j) = Memory.byte space y (a+j)) :
    space.readPrefix x .read a n = space.readPrefix y .read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head := readByte_of_eq (by simpa using byte 0 (Nat.zero_lt_succ _))
    have tailEq := ih (a+1) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using byte (j+1) (Nat.succ_lt_succ hj))
    simp only [AddressSpace.readPrefix, head, tailEq]

/-- Read the caller's actual PID memory on either side of an owned instruction.
The result applies to the saved key, nonce, phase, or text when the whole range is outside. -/
theorem FootprintFrame.memory {ws inside s u tid} (h : FootprintFrame ws inside s u)
    (ref : KernelData.UserExecution s.external tid) (base n : Nat)
    (bound : base+n ≤ 2^64) (outside : ∀ j < n, ¬inside (base+j)) :
    Spec.Gate.memory u tid base n = Spec.Gate.memory s tid base n := by
  have task : s.external.task? tid = some ref.task := TaskAt.lookup ref.toTaskAt
  have space : s.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have current : Memory.space s.external = ref.space := by
    simp [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ref.selected, task, space]
  have same : Memory.space u.external = Memory.space s.external := by rw [h.tables]; rfl
  have bytes := prefix_of_eq (space := ref.space) (x := u.external.backing) (y := s.external.backing)
    base n (fun j hj => by
      have addr : (BitVec.ofNat 64 (base+j)).toNat = base+j := Nat.mod_eq_of_lt (by omega)
      have next := h.bytes (BitVec.ofNat 64 (base+j)) (by simpa only [addr] using outside j hj)
      simpa only [same, current, addr] using next)
  have task' : u.external.task? tid = some ref.task := by rw [h.tables]; exact task
  have space' : u.external.space? ref.task.space = some ref.space := by rw [h.tables]; exact space
  simp [Spec.Gate.memory, task, task', space, space', bytes]

end ProvableZdr.Gate.CryptoBridge
