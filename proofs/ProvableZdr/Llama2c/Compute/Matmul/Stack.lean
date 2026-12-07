import ProvableZdr.Llama2c.Compute.Matmul.RowMemory

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Forward (Weight)

structure Activation where
  call : Call
  f : Weight
  layer : Nat
  file : BitVec 64
  inputQ : BitVec 64
  inputS : BitVec 64

def Activation.slot (c : Activation) (d : Nat) := c.call.rsp-BitVec.ofNat 64 d
def Activation.out (c : Activation) := word c.call.args 7
def Activation.buffers (c : Activation) : Buffers :=
  ⟨c.f,c.layer,c.file,c.inputQ,c.inputS,word c.call.args 6,word c.call.args 2,c.slot 48⟩
def Activation.footprint (c : Activation) : List Range := [(c.slot 120,120),(c.out,4*c.f.rows)]
noncomputable def groupSize (π : Placement) := π.pc Img.Fn.matmul.code 11 + 6 + (π.rel32 Img.Fn.matmul.code 0).signExtend 64

structure Pre (cm : CodeMap) (π : Placement) (c : Activation) : Prop where
  ret : c.call.Returnable
  masks : MxcsrMasked c.call.args
  cols : (word c.call.args 1).setWidth 32 = BitVec.ofNat 32 c.f.cols
  rows : (word c.call.args 8).setWidth 32 = BitVec.ofNat 32 c.f.rows
  layer : c.layer < c.f.layers
  bottom : 120 ≤ c.call.rsp.toNat
  stackR : Readable c.call.mem (c.slot 120) 128
  stackW : Writable cm c.call.mem (c.slot 120) 120
  file : Readable c.call.mem c.file Spec.Llama2c.ckptLen
  inputQ : Readable c.call.mem c.inputQ c.f.cols
  inputS : Readable c.call.mem c.inputS (4*(c.f.cols/64))
  dst : Writable cm c.call.mem c.out (4*c.f.rows)
  inputDesc : Readable c.call.mem c.buffers.inputDesc 16
  weightDesc : Readable c.call.mem c.buffers.weightDesc 16
  inputPtr : memLoad c.call.mem c.buffers.inputDesc 64 = c.inputQ
  inputScale : memLoad c.call.mem (c.buffers.inputDesc+8) 64 = c.inputS
  weightPtr : memLoad c.call.mem c.buffers.weightDesc 64 = c.buffers.weightQ
  weightScale : memLoad c.call.mem (c.buffers.weightDesc+8) 64 = c.buffers.weightS
  gsR : Readable c.call.mem (groupSize π) 4
  gs : memLoad c.call.mem (groupSize π) 32 = 64
  gsStack : NumDisjoint (groupSize π,4) (c.slot 120,120)
  outStack : NumDisjoint (c.slot 120,128) (c.out,4*c.f.rows)
  inputApart : ∀ w ∈ c.footprint, NumDisjoint (c.buffers.inputDesc,16) w
  weightApart : ∀ w ∈ c.footprint, NumDisjoint (c.buffers.weightDesc,16) w
  injective : AllInjective c.call.mem

namespace Pre
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)
include p

theorem slotNat {d : Nat} (bound : d ≤ 120) : (c.slot d).toNat = c.call.rsp.toNat-d :=
  rsp_sub_toNat (Nat.le_trans bound p.bottom)

theorem slotR {d k : Nat} (limit : d ≤ 120) (bound : k ≤ d+8) : Readable c.call.mem (c.slot d) k := by
  have low := p.bottom
  apply p.stackR.sub <;> rw [p.slotNat limit,p.slotNat (Nat.le_refl _)] <;> omega

theorem slotW {d k : Nat} (limit : d ≤ 120) (bound : k ≤ d) : Writable cm c.call.mem (c.slot d) k := by
  have low := p.bottom
  apply p.stackW.sub <;> rw [p.slotNat limit,p.slotNat (Nat.le_refl _)] <;> omega

theorem slotSep {a w d n : Nat} (ha : a ≤ 120) (hd : d ≤ 120) (sep : w+d ≤ a ∨ n+a ≤ d) :
    NumDisjoint (c.slot a,w) (c.slot d,n) := by
  have low := p.bottom
  change (c.slot a).toNat+w ≤ (c.slot d).toNat ∨ (c.slot d).toNat+n ≤ (c.slot a).toNat
  rw [p.slotNat ha,p.slotNat hd]; omega

end Pre

/-- Stores performed by the matmul prologue, framed within the 120-byte activation. -/
structure StackState (c : Activation) where
  mem : KernelData
  frame : KeptBytes c.call.mem mem [(c.slot 120,120)]

namespace StackState
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)

def initial (c : Activation) : StackState c := ⟨c.call.mem, KeptBytes.refl ..⟩

def put (s : StackState c) (d : Nat) {w : Nat} (x : BitVec w)
    (hd : d ≤ 120) (hn : w/8 ≤ d) : StackState c where
  mem := memStore s.mem (c.slot d) x
  frame := by
    have low := p.bottom
    have a := p.slotNat hd
    have z := p.slotNat (Nat.le_refl 120)
    apply s.frame.extend (KeptBytes.store s.mem (c.slot d) x) (a := c.slot 120) (n := 120)
      (List.mem_singleton_self _) _ _ p.stackW.1 <;> omega

theorem getOwn (s : StackState c) {d w} (x : BitVec w) (hd : d ≤ 120) (hn : w/8 ≤ d)
    (whole : HMod.hMod w 8 = 0) (small : w ≤ 128) :
    memLoad (s.put p d x hd hn).mem (c.slot d) w = x :=
  memLoad_memStore_kernel cm s.mem _ whole small x (s.frame.writable (p.slotW hd hn))

theorem getOther (s : StackState c) {d a w k} (x : BitVec w) (hd : d ≤ 120) (hn : w/8 ≤ d)
    (ha : a ≤ 120) (fits : k/8 ≤ a+8) (sep : k/8+d ≤ a ∨ w/8+a ≤ d) :
    memLoad (s.put p d x hd hn).mem (c.slot a) k = memLoad s.mem (c.slot a) k := by
  have ar := s.frame.readable (p.slotR (k := k/8) ha fits)
  have aw := s.frame.writable (p.slotW hd hn)
  exact memLoad_memStore_apart_kernel s.mem x ar.1 ((p.injective.of_space s.frame.space).apart ar.1 aw.1
    (p.slotSep ha hd sep))

end StackState

section Saved
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)
include p
def s15 := (StackState.initial c).put p 8 (word c.call.args 15) (by decide) (by decide)
def s14 := (s15 p).put p 16 (word c.call.args 14) (by decide) (by decide)
def s13 := (s14 p).put p 24 (word c.call.args 13) (by decide) (by decide)
def s12 := (s13 p).put p 32 (word c.call.args 12) (by decide) (by decide)
def sbp := (s12 p).put p 40 (word c.call.args 5) (by decide) (by decide)
def pushed := (sbp p).put p 48 (word c.call.args 3) (by decide) (by decide)

def inputSlot := (pushed p).put p 112 c.buffers.inputDesc (by decide) (by decide)
def descs := (inputSlot p).put p 104 c.buffers.weightDesc (by decide) (by decide)
def limitSlot := (descs p).put p 96 (BitVec.ofNat 32 (c.f.cols-64)) (by decide) (by decide)
def cutoffSlot := (limitSlot p).put p 92 (63 : BitVec 32) (by decide) (by decide)
def endSlot := (cutoffSlot p).put p 72 (outputAt c.out c.f.rows) (by decide) (by decide)
def strideSlot := (endSlot p).put p 64 (BitVec.ofNat 64 c.f.cols) (by decide) (by decide)
def prepared := (strideSlot p).put p 120 c.inputS (by decide) (by decide)

theorem preparedLocals :
    memLoad (prepared p).mem (c.slot 112) 64 = c.buffers.inputDesc ∧
    memLoad (prepared p).mem (c.slot 104) 64 = c.buffers.weightDesc ∧
    memLoad (prepared p).mem (c.slot 96) 32 = BitVec.ofNat 32 (c.f.cols-64) ∧
    memLoad (prepared p).mem (c.slot 92) 32 = 63 ∧
    memLoad (prepared p).mem (c.slot 72) 64 = outputAt c.out c.f.rows ∧
    memLoad (prepared p).mem (c.slot 64) 64 = BitVec.ofNat 64 c.f.cols ∧
    memLoad (prepared p).mem (c.slot 120) 64 = c.inputS := by
  simp (disch := decide) only [prepared,strideSlot,endSlot,cutoffSlot,limitSlot,descs,inputSlot,
    StackState.getOther,StackState.getOwn,true_and]

theorem savedValues :
    memLoad (prepared p).mem (c.slot 48) 64 = word c.call.args 3 ∧
    memLoad (prepared p).mem (c.slot 40) 64 = word c.call.args 5 ∧
    memLoad (prepared p).mem (c.slot 32) 64 = word c.call.args 12 ∧
    memLoad (prepared p).mem (c.slot 24) 64 = word c.call.args 13 ∧
    memLoad (prepared p).mem (c.slot 16) 64 = word c.call.args 14 ∧
    memLoad (prepared p).mem (c.slot 8) 64 = word c.call.args 15 ∧
    memLoad (prepared p).mem (c.slot 0) 64 = c.call.ret := by
  simp (disch := decide) only [prepared,strideSlot,endSlot,cutoffSlot,limitSlot,descs,inputSlot,pushed,sbp,s12,s13,s14,s15,StackState.getOther,
    StackState.getOwn,true_and]
  change memLoad c.call.mem (c.call.rsp-0) 64 = c.call.ret
  simp [Call.ret]

end Saved
end ProvableZdr.Llama2c.Compute.Matmul
