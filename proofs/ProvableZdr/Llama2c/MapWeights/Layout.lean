import ProvableZdr.Llama2c.Compute.Forward.Weights
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Spec.Llama2c Img.Fn.memory_map_weights

abbrev Frames := List (Frame KernelData)
noncomputable abbrev π := Img.place_memory_map_weights

theorem lookup : Img.image.func "memory_map_weights"=some (ir π) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨fn,π⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="memory_map_weights")) rfl

def block (i : Nat) (b : Body KernelData) (v : Regs) (m : KernelData) (s : Frames) : Thread KernelData :=
  ⟨"memory_map_weights",i,0,⟨v,b,m⟩,s⟩

inductive Family where
  | query | key | value | attentionOut | gate | down | up
  deriving DecidableEq, Repr

def Family.weight : Family → Weight
  | .query => .query | .key => .key | .value => .value | .attentionOut => .attentionOut
  | .gate => .gate | .down => .down | .up => .up

def member : Weight → Nat
  | .tokens => 0 | .query => 32 | .key => 40 | .value => 48 | .attentionOut => 56
  | .gate => 64 | .down => 72 | .up => 80 | .classifier => 96

def qAddr (map : BitVec 64) (f : Weight) (i : Nat) := map+BitVec.ofNat 64 (f.tensor i)
def scaleAddr (map : BitVec 64) (f : Weight) (i : Nat) := qAddr map f i+BitVec.ofNat 64 f.values
def slot (desc : BitVec 64) (i : Nat) := desc+BitVec.ofNat 64 (16*i)

/-- Each descriptor is a pair of mapped pointers. Their pointees stay within
    the checkpoint even when the final descriptor ends at the mapping limit. -/
structure Descriptors (m : KernelData) (map desc : BitVec 64) (f : Weight) (n : Nat) : Prop where
  quant : ∀ i<n, memLoad m (slot desc i) 64=qAddr map f i
  scale : ∀ i<n, memLoad m (slot desc i+8) 64=scaleAddr map f i

theorem mappedPointers {m map f i} (mapping : Readable m map ckptLen) (hi : i<f.layers) :
    Readable m (qAddr map f i) f.values ∧ Readable m (scaleAddr map f i) (4*(f.values/64)) := by
  have fits := f.tensorInFile hi
  have total : f.tensorBytes=f.values+4*(f.values/64) := by cases f <;> decide
  have part : Readable m (qAddr map f i) f.tensorBytes := fits.read mapping
  have pos : 0<4*(f.values/64) := by cases f <;> decide
  have scales : Fits f.values (4*(f.values/64)) f.tensorBytes := ⟨pos,by omega⟩
  exact ⟨part.sub (Nat.le_refl _) (by omega),scales.read part⟩

/-- The unshared release classifier owns its own descriptor. The rms weights
    are f32 arrays borrowed straight from the checkpoint. -/
structure Object (m : KernelData) (weights map embedding : BitVec 64) (desc : Weight → BitVec 64) : Prop where
  read : Readable m weights 104
  tokens : memLoad m (weights+8) 64=embedding
  rmsAtt : memLoad m (weights+16) 64=map+256
  rmsFfn : memLoad m (weights+24) 64=map+524544
  rmsFinal : memLoad m (weights+88) 64=map+1048832
  table : ∀ f : Weight, memLoad m (weights+BitVec.ofNat 64 (member f)) 64=desc f
  entries : ∀ f : Weight, Descriptors m map (desc f) f f.layers

inductive Allocation where
  | descriptor (family : Weight)
  | embedding
  deriving DecidableEq

namespace Allocation

def all : List Allocation := [.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key,.descriptor .value,
  .descriptor .attentionOut,.descriptor .gate,.descriptor .down,.descriptor .up,.descriptor .classifier]

def bytes : Allocation → Nat | .embedding => 4*Weight.values .tokens | .descriptor f => 16*f.layers

/-- The actual first unchecked write for each possible failed release allocation. -/
def faultPC : Allocation → BitVec 64
  | .descriptor .tokens => 0x401b24 | .embedding => 0x401b99 | .descriptor .query => 0x401c04
  | .descriptor .key => 0x401ca4 | .descriptor .value => 0x401d24 | .descriptor .attentionOut => 0x401d84
  | .descriptor .gate => 0x401e04 | .descriptor .down => 0x401e64 | .descriptor .up => 0x401ea4
  | .descriptor .classifier => 0x401ef2

theorem sizes : all.map bytes=[16,524288000,512,512,512,512,512,512,512,16] := by decide
end Allocation

end ProvableZdr.Llama2c.MapWeights
