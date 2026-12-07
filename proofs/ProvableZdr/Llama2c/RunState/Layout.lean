import ProvableZdr.Spec.Llama2c.Basic
import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs
open Spec.Llama2c

/-- Order of the RunState pointer fields, also the order of both allocator walks. -/
inductive Field where
  | x | xb | xb2 | hb | hb2 | xq | xs | hq | hs | q | k | v | att | logits | keyCache | valueCache
  deriving DecidableEq, Repr

namespace Field

def all : List Field := [.x,.xb,.xb2,.hb,.hb2,.xq,.xs,.hq,.hs,.q,.k,.v,.att,.logits,.keyCache,.valueCache]

def offset (f : Field) : Nat := 8 * f.ctorIdx

def elements : Field → Nat
  | .hb | .hb2 | .hq | .hs => releaseConfig.hiddenDim
  | .k | .v => releaseConfig.dim * releaseConfig.nKvHeads / releaseConfig.nHeads
  | .att => releaseConfig.nHeads * releaseConfig.seqLen
  | .logits => releaseConfig.vocabSize
  | .keyCache | .valueCache =>
    releaseConfig.nLayers * releaseConfig.seqLen * (releaseConfig.dim * releaseConfig.nKvHeads / releaseConfig.nHeads)
  | _ => releaseConfig.dim

def width : Field → Nat | .xq | .hq => 1 | _ => 4
def bytes (f : Field) : Nat := f.elements * f.width

def checked : Field → Bool | .xq | .xs | .hq | .hs => false | _ => true

theorem requestFits (f : Field) : 0 < f.bytes ∧ f.bytes ≤ 2^31 := by cases f <;> decide

theorem requests : all.map bytes =
    [16384,16384,16384,44032,44032,4096,16384,11008,44032,16384,16384,16384,524288,128000,2147483648,2147483648] := by
  decide

end Field

abbrev Pointers := Field → BitVec 64

/-- The four quantization-buffer pointers may be zero at a normal return. -/
def Checked (p : Pointers) : Prop := ∀ f, f.checked = true → p f ≠ 0

/-- All successful allocations are prepended to A's list, also when a checked
    result was already null. This order matters on the failure path. -/
def record (p : Pointers) (fields : List Field) (old : List Range) : List Range :=
  fields.foldl (fun live f => if p f = 0 then live else (p f, f.bytes)::live) old

/-- What teardown can read back from the sixteen slots of the RunState. -/
structure Installed (m : KernelData) (addr : BitVec 64) (p : Pointers) : Prop where
  readable : Readable m addr 128
  slot : ∀ f : Field, memLoad m (addr + BitVec.ofNat 64 f.offset) 64 = p f

end ProvableZdr.Llama2c.RunState
