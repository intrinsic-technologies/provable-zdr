import ProvableZdr.Llama2c.Musl.Libm.RemPio2f.Steps

namespace ProvableZdr.Llama2c.Musl.Libm.RemPio2f
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.__rem_pio2f

def output (c : Call) := word c.args 7
def bpSlot (c : Call) := c.rsp - 8
def bxSlot (c : Call) := c.rsp - 16

def savedBP (c : Call) := memStore c.mem (bpSlot c) (word c.args 5)
def saved (c : Call) := memStore (savedBP c) (bxSlot c) (word c.args 3)
def wrote (c : Call) (x : BitVec 64) := memStore (saved c) (output c) x

def footprint (c : Call) : List Range := [(bpSlot c, 8), (bxSlot c, 8), (output c, 8)]

structure MemoryPre (code : CodeMap) (c : Call) : Prop where
  ret : c.Returnable
  bpWrite : Writable code c.mem (bpSlot c) 8
  bxWrite : Writable code c.mem (bxSlot c) 8
  outWrite : Writable code c.mem (output c) 8
  bpRead : Readable c.mem (bpSlot c) 8
  bxRead : Readable c.mem (bxSlot c) 8
  bpBx : Apart c.mem (bpSlot c) 8 (bxSlot c) 8
  bpOut : Apart c.mem (bpSlot c) 8 (output c) 8
  bxOut : Apart c.mem (bxSlot c) 8 (output c) 8
  retBP : Apart c.mem c.rsp 8 (bpSlot c) 8
  retBX : Apart c.mem c.rsp 8 (bxSlot c) 8
  retOut : Apart c.mem c.rsp 8 (output c) 8

theorem savedFrame (c : Call) : KeptBytes c.mem (saved c) [(bpSlot c, 8), (bxSlot c, 8)] :=
  (KeptBytes.store c.mem (bpSlot c) (word c.args 5)).trans
    (KeptBytes.store (savedBP c) (bxSlot c) (word c.args 3))

theorem wroteFrame (c : Call) (x : BitVec 64) : KeptBytes c.mem (wrote c x) (footprint c) :=
  (savedFrame c).trans (KeptBytes.store (saved c) (output c) x)

theorem MemoryPre.bpValue {code c} (h : MemoryPre code c) (x : BitVec 64) :
    memLoad (wrote c x) (bpSlot c) 64 = word c.args 5 := by
  unfold wrote
  rw [memLoad_memStore_apart_kernel (n := 64) (saved c) x h.bpRead.1 (Apart.of_space' (savedFrame c).space h.bpOut)]
  unfold saved
  rw [memLoad_memStore_apart_kernel (n := 64) (savedBP c) (word c.args 3) h.bpRead.1
    (Apart.of_space' (space_memStore ..) h.bpBx)]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.bpWrite

theorem MemoryPre.bxValue {code c} (h : MemoryPre code c) (x : BitVec 64) :
    memLoad (wrote c x) (bxSlot c) 64 = word c.args 3 := by
  unfold wrote
  rw [memLoad_memStore_apart_kernel _ _ h.bxRead.1 (Apart.of_space' (savedFrame c).space h.bxOut)]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((KeptBytes.store ..).writable h.bxWrite)

theorem MemoryPre.retValue {code c} (h : MemoryPre code c) (x : BitVec 64) :
    memLoad (wrote c x) c.rsp 64 = c.ret := by
  apply (wroteFrame c x).load h.ret.1.1
  intro a ha
  simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact h.retBP
  · exact h.retBX
  · exact h.retOut

/-- Absolute binary32 encoding at the exponent-reduction cutoff. -/
def small (v : Regs) : Prop :=
  (movdSpec 32 32 (Value.get 128 v[23]) &&& 0x7fffffff).toNat ≤ 0x4dc90fda

theorem small_branch {v : Regs} (h : small v) :
    let x := movdSpec 32 32 (Value.get 128 v[23]) &&& 0x7fffffff
    ((cmpSpec x 0x4dc90fda).CF || (cmpSpec x 0x4dc90fda).ZF) = true := by
  let x := movdSpec 32 32 (Value.get 128 v[23]) &&& 0x7fffffff
  change (cmpSpec x _).CF || (cmpSpec x _).ZF = true
  rw [cmpSpec_ZF]
  change (decide (x.toNat < 0x4dc90fda) || (x == 0x4dc90fda)) = true
  change x.toNat ≤ 0x4dc90fda at h
  rcases Nat.lt_or_eq_of_le h with lt | eq
  · simp [lt]
  · have same : x = 0x4dc90fda := BitVec.eq_of_toNat_eq eq
    simp [same]

end ProvableZdr.Llama2c.Musl.Libm.RemPio2f
