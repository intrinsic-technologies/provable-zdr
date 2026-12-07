import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFrame
import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Unbuffered (m : KernelData) (p original : Ptr) : Prop where
  buffer : field m p 88 64=original
  size : field m p 96 64=0
  base : field m p 56 64=0
  pos : field m p 40 64=0
  end_ : field m p 32 64=0

set_option maxHeartbeats 750000 in
/-- After the writer and sticky-error return, no write cursor retains a
pointer into the vfprintf stack. The permanent buffer is the saved pointer. -/
theorem unbuffered {c m} (f : FileAccess m (stream c)) :
    Unbuffered (restored c (unbuffer c m)) (stream c) (memLoad m (oldBuffer c) 64) := by
  let p := stream c
  let val := memLoad m (oldBuffer c) 64
  let a := memStore m (p+96) (0 : Ptr)
  let b := memStore a (p+56) (0 : Ptr)
  let d := memStore b (p+88) val
  let u := unbuffer c m
  have fa := KeptBytes.store m (p+96) (0 : Ptr)
  have fb := KeptBytes.store a (p+56) (0 : Ptr)
  have fd := KeptBytes.store b (p+88) val
  have frame_ := (fa.trans fb).trans fd
  have fu := KeptBytes.store d (p+32) (0 : BitVec 128)
  have last := KeptBytes.store u p (memLoad u p 32 ||| memLoad u (errSlot c) 32)
  have size : field a p 96 64=0 := memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (f.writeAt 96 8 (by decide) (by decide))
  have base : field b p 56 64=0 := memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (fa.writable (f.writeAt 56 8 (by decide) (by decide)))
  have buf : field d p 88 64=val := memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((fa.trans fb).writable (f.writeAt 88 8 (by decide) (by decide)))
  have pair := frame_.writable (f.writeAt 32 16 (by decide) (by decide))
  have we := Mallocng.load_store128 (0 : BitVec 128) pair 0 (by decide)
  have wp := Mallocng.load_store128 (0 : BitVec 128) pair 8 (by decide)
  have end_ : field u p 32 64=0 := by simpa [field,u,unbuffer,d,b,a,val,p] using we
  have pos : field u p 40 64=0 := by
    change memLoad u ((p+BitVec.ofNat 64 32)+BitVec.ofNat 64 8) 64=0 at wp
    rwa [show p+BitVec.ofNat 64 32+BitVec.ofNat 64 8=p+40 by bv_omega] at wp
  have keep {old new : KernelData} {ws : List Range} (change_ : KeptBytes old new ws) (view : Memory.space old=Memory.space m)
      (off : Nat) (bound : off+8≤232) (apart : ∀ w∈ws, Apart m (p+BitVec.ofNat 64 off) 8 w.1 w.2) :
      field new p off 64=field old p off 64 :=
    change_.load (f.readAt off 8 bound (by decide)).1 (fun w hw => Apart.of_space' view (apart w hw))
  have final (off : Nat) (lo : 4≤off) (hi : off+8≤232) : field (restored c u) p off 64=field u p off 64 := by
    apply keep last (unbufferFrame c m).space off hi; intro w hw; obtain rfl := List.mem_singleton.mp hw
    simpa using f.apartAt off 8 0 4 hi (by decide) (by decide) (by decide) (.inr lo)
  refine ⟨(final 88 (by decide) (by decide)).trans ((keep fu frame_.space 88 (by decide) ?_).trans buf),
    (final 96 (by decide) (by decide)).trans ((keep ((fb.trans fd).trans fu) fa.space 96 (by decide) ?_).trans size),
    (final 56 (by decide) (by decide)).trans ((keep (fd.trans fu) (fa.trans fb).space 56 (by decide) ?_).trans base),
    (final 40 (by decide) (by decide)).trans pos,(final 32 (by decide) (by decide)).trans end_⟩
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact f.apartAt 88 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact f.apartAt 96 8 56 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact f.apartAt 96 8 88 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact f.apartAt 96 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact f.apartAt 56 8 88 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact f.apartAt 56 8 32 16 (by decide) (by decide) (by decide) (by decide) (by decide)

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
