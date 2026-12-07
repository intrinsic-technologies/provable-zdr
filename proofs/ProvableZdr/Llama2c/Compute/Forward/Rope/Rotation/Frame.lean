import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Stores
import ProvableZdr.Llama2c.Compute.Forward.Buffer

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 16000

structure Buffers where
  sp : BitVec 64
  q : BitVec 64
  k : BitVec 64

def footprint (b : Buffers) : List Range := writes b.sp ++ [(b.q,16384),(b.k,16384)]

structure Pre (m : KernelData) (b : Buffers) (p : Nat) : Prop where
  pair : Pair.MemoryPre m b.sp p
  stack : Stack m b.sp
  kv : memLoad m (b.sp+136) 32 = 4096
  qRead : Readable m b.q 16384
  qWrite : Writable Img.image.code m b.q 16384
  kRead : Readable m b.k 16384
  kWrite : Writable Img.image.code m b.k 16384
  romApart : ∀ w ∈ footprint b, NumDisjoint (0x413000,8192) w
  inputsApart : ∀ w ∈ footprint b, NumDisjoint (b.sp,140) w

namespace Pre
variable {m n : KernelData} {b : Buffers} {p : Nat} (h : Pre m b p)
include h

theorem below (w : Range) (hw : w ∈ footprint b) : w.1.toNat+w.2 ≤ Memory.userLimit := by
  simp only [footprint,writes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with (rfl | rfl) | rfl | rfl
  · exact h.stack.below.1
  · exact h.stack.outputs.1
  · exact h.qRead.1
  · exact h.kRead.1

theorem fromCalls {o} (fr : KeptBytes m n (footprint b)) (out : KeptBytes n o (writes b.sp)) :
    KeptBytes m o (footprint b) := by
  apply fr.absorb out
  intro w hw
  have inside := List.mem_append_left [(b.q,16384),(b.k,16384)] hw
  exact ⟨w,inside,Nat.le_refl _,Nat.le_refl _,h.below w inside⟩

private theorem stable {a : BitVec 64} {bits : Nat} (fr : KeptBytes m n (footprint b))
    (lo : a.toNat + bits/8 ≤ Memory.userLimit) (r : Range) (start : r.1.toNat ≤ a.toNat)
    (stop : a.toNat+bits/8 ≤ r.1.toNat+r.2) (apart : ∀ w ∈ footprint b, NumDisjoint r w) :
    memLoad n a bits = memLoad m a bits := by
  apply fr.load_disj h.pair.injective lo
  intro w hw
  refine ⟨h.below w hw,?_⟩
  have sep := apart w hw
  unfold NumDisjoint at *
  dsimp only
  omega

theorem stackLoad (fr : KeptBytes m n (footprint b)) (d : Nat) (fits : d+4 ≤ 140) :
    memLoad n (b.sp+BitVec.ofNat 64 d) 32 = memLoad m (b.sp+BitVec.ofNat 64 d) 32 := by
  have addr := toNat_add_ofNat h.stack.body.1 (by omega : d < 304)
  apply h.stable fr _ (b.sp,140) _ _ h.inputsApart
  all_goals try dsimp only
  all_goals rw [addr]; have := h.stack.body.1; omega

theorem pairAt (fr : KeptBytes m n (footprint b)) : Pair.MemoryPre n b.sp p := by
  refine ⟨h.pair.injective.of_space fr.space,?_,fr.readable h.pair.stack,fr.readable h.pair.retRead,
    fr.writable h.pair.retWrite,h.pair.lower,h.pair.separate,
    (h.stackLoad fr 8 (by decide)).trans h.pair.head,(h.stackLoad fr 24 (by decide)).trans h.pair.position,
    (h.stackLoad fr 32 (by decide)).trans h.pair.one⟩
  intro a k lo hi
  have co := h.pair.coefficients a k lo hi
  refine ⟨fr.readable co.1,Eq.trans ?_ co.2⟩
  apply h.stable fr _ (0x413000,8192) lo _ h.romApart
  · simpa using co.1.1
  change a.toNat + 8*k/8 ≤ 0x413000+8192
  omega

theorem stackAt (fr : KeptBytes m n (footprint b)) : Stack n b.sp :=
  ⟨h.stack.low,fr.readable h.stack.below,fr.writable h.stack.scratch,fr.readable h.stack.body,fr.writable h.stack.outputs⟩

theorem fromCells {o} (fr : KeptBytes m n (footprint b)) {i : Nat} (bound : i < 2048)
    (out : KeptBytes n o [(b.q+BitVec.ofNat 64 (8*i),8),(b.k+BitVec.ofNat 64 (8*i),8)]) :
    KeptBytes m o (footprint b) := by
  apply fr.absorb out
  intro cell member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · have addr := toNat_add_ofNat h.qRead.1 (by omega : 8*i < 16384)
    refine ⟨(b.q,16384),by simp [footprint],?_,?_,h.qRead.1⟩ <;> dsimp only <;> rw [addr] <;> omega
  · have addr := toNat_add_ofNat h.kRead.1 (by omega : 8*i < 16384)
    refine ⟨(b.k,16384),by simp [footprint],?_,?_,h.kRead.1⟩ <;> dsimp only <;> rw [addr] <;> omega

end Pre
end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
