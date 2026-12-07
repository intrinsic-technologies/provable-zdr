import ProvableZdr.Llama2c.Compute.Quantize.Scale

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

structure Activation where
  call : Call
  n : Nat
  q : BitVec 64
  scales : BitVec 64

def Activation.slot (c : Activation) (d : Nat) := c.call.rsp-BitVec.ofNat 64 d
def Activation.buffers (c : Activation) : Buffers :=
  ⟨word c.call.args 6,word c.call.args 7,c.q,c.scales,c.slot 72,c.n⟩
def Activation.footprint (c : Activation) : List Range :=
  [(c.slot 84,84),(c.q,c.n),(c.scales,4*(c.n/64))]

structure Pre (cm : CodeMap) (π : Placement) (c : Activation) : Prop where
  memory : MemoryPre cm π c.call.mem c.buffers
  constants : Constants π c.call.mem
  lengthArg : BitVec.setWidth 32 (word c.call.args 2) = BitVec.ofNat 32 c.n
  masks : MxcsrMasked c.call.args
  ret : c.call.Returnable
  bottom : 84 ≤ c.call.rsp.toNat
  stackR : Readable c.call.mem (c.slot 84) 92
  stackW : Writable cm c.call.mem (c.slot 84) 84
  descStack : NumDisjoint (c.buffers.descriptor,16) (c.slot 84,84)
  gsStack : NumDisjoint (groupSize π,4) (c.slot 84,84)
  qStack : NumDisjoint (c.slot 84,92) (c.q,c.n)
  scalesStack : NumDisjoint (c.slot 84,92) (c.scales,4*(c.n/64))

namespace Pre
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)
include p

theorem slotNat {d : Nat} (bound : d ≤ 84) : (c.slot d).toNat = c.call.rsp.toNat-d :=
  rsp_sub_toNat (Nat.le_trans bound p.bottom)

theorem slotR {d k : Nat} (limit : d ≤ 84) (bound : k ≤ d+8) : Readable c.call.mem (c.slot d) k := by
  have low := p.bottom
  apply p.stackR.sub <;> rw [p.slotNat limit,p.slotNat (Nat.le_refl _)] <;> omega

theorem slotW {d k : Nat} (limit : d ≤ 84) (bound : k ≤ d) : Writable cm c.call.mem (c.slot d) k := by
  have low := p.bottom
  apply p.stackW.sub <;> rw [p.slotNat limit,p.slotNat (Nat.le_refl _)] <;> omega

theorem slotSep {a w d n : Nat} (ha : a ≤ 84) (hd : d ≤ 84) (sep : w+d ≤ a ∨ n+a ≤ d) :
    NumDisjoint (c.slot a,w) (c.slot d,n) := by
  have low := p.bottom
  change (c.slot a).toNat+w ≤ (c.slot d).toNat ∨ (c.slot d).toNat+n ≤ (c.slot a).toNat
  rw [p.slotNat ha,p.slotNat hd]; omega

end Pre

/-- The prologue writes six saved registers and two scalar locals, all within its activation. -/
structure StackState (c : Activation) where
  mem : KernelData
  frame : KeptBytes c.call.mem mem [(c.slot 84,84)]

namespace StackState
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : Pre cm π c)

def initial (c : Activation) : StackState c := ⟨c.call.mem, KeptBytes.refl ..⟩

def put (s : StackState c) (d : Nat) {w : Nat} (x : BitVec w)
    (hd : d ≤ 84) (hn : w/8 ≤ d) : StackState c where
  mem := memStore s.mem (c.slot d) x
  frame := by
    have low := p.bottom
    have a := p.slotNat hd
    have z := p.slotNat (Nat.le_refl 84)
    apply s.frame.extend (KeptBytes.store s.mem (c.slot d) x) (a := c.slot 84) (n := 84)
      (List.mem_singleton_self _) _ _ p.stackW.1 <;> omega

theorem getOwn (s : StackState c) {d w} (x : BitVec w) (hd : d ≤ 84) (hn : w/8 ≤ d)
    (whole : HMod.hMod w 8 = 0) (small : w ≤ 128) :
    memLoad (s.put p d x hd hn).mem (c.slot d) w = x :=
  memLoad_memStore_kernel cm s.mem _ whole small x (s.frame.writable (p.slotW hd hn))

theorem getOther (s : StackState c) {d a w} (x : BitVec w) (hd : d ≤ 84) (hn : w/8 ≤ d)
    (ha : a ≤ 84) (sep : 8+d ≤ a ∨ w/8+a ≤ d) :
    memLoad (s.put p d x hd hn).mem (c.slot a) 64 = memLoad s.mem (c.slot a) 64 := by
  have ar := s.frame.readable (p.slotR (k := 8) ha (by omega))
  have aw := s.frame.writable (p.slotW hd hn)
  exact memLoad_memStore_apart_kernel s.mem x ar.1 ((p.memory.injective.of_space s.frame.space).apart ar.1 aw.1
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
def countSlot := (pushed p).put p 60 (BitVec.ofNat 32 (c.n/64)) (by decide) (by decide)
def prepared := (countSlot p).put p 72 (BitVec.ofNat 64 (c.n/64-1)) (by decide) (by decide)

theorem groupCount : memLoad (prepared p).mem c.buffers.sp 64 = BitVec.ofNat 64 (c.buffers.count/64-1) :=
  (countSlot p).getOwn p _ _ _ (by decide) (by decide)

theorem savedValues :
    memLoad (prepared p).mem (c.slot 48) 64 = word c.call.args 3 ∧
    memLoad (prepared p).mem (c.slot 40) 64 = word c.call.args 5 ∧
    memLoad (prepared p).mem (c.slot 32) 64 = word c.call.args 12 ∧
    memLoad (prepared p).mem (c.slot 24) 64 = word c.call.args 13 ∧
    memLoad (prepared p).mem (c.slot 16) 64 = word c.call.args 14 ∧
    memLoad (prepared p).mem (c.slot 8) 64 = word c.call.args 15 ∧
    memLoad (prepared p).mem (c.slot 0) 64 = c.call.ret := by
  simp (disch := decide) only [prepared,countSlot,pushed,sbp,s12,s13,s14,s15,StackState.getOther,
    StackState.getOwn,true_and]
  change memLoad c.call.mem (c.call.rsp-0) 64 = c.call.ret
  simp [Call.ret]

end Saved
end ProvableZdr.Llama2c.Compute.Quantize
