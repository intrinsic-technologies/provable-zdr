import ProvableZdr.Llama2c.Musl.Stdio.VfprintfCopy

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev dryWrites (c : Call) := sourceWrites c++[(copy c,16),(base c+56,8),(coreSlot c,8)]

theorem dryFrame (c : Call) : KeptBytes c.mem (dryMem c) (dryWrites c) :=
  (typeFrame c).trans (((KeptBytes.store (dryC c) (copy c) (memLoad c.mem (source c) 128)).trans
    (KeptBytes.store (dryD c) (base c+56) (memLoad c.mem (source c+16) 64))).trans (KeptBytes.store (dryE c) (coreSlot c) dryPC))

theorem dryGuard {c inner} (room : DryRoom c) (child : CoreChild c inner 0) (mem : inner.mem=dryMem c) :
    inner.ret=dryPC := by
  have wr : Writable code c.mem (coreSlot c) 8 := by
    have eq : coreSlot c=slot c (52 : Slot) := by unfold coreSlot base slot; dsimp; bv_omega
    rw [eq]; exact room.room.write 52 (by decide)
  let fr := ((typeFrame c).trans (KeptBytes.store (dryC c) (copy c) (memLoad c.mem (source c) 128))).trans
    (KeptBytes.store (dryD c) (base c+56) (memLoad c.mem (source c+16) 64))
  unfold Call.ret; rw [mem,child.sp]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (fr.writable wr)

/-- Read back both parts of the va_list at the first formatting-core entry. -/
theorem dryCopy {c} (room : DryRoom c)
    (words : Apart c.mem (copy c) 16 (base c+56) 8)
    (front : Apart c.mem (copy c) 16 (coreSlot c) 8)
    (last : Apart c.mem (base c+56) 8 (coreSlot c) 8) :
    memLoad (dryMem c) (copy c) 128=memLoad c.mem (source c) 128 ∧
    memLoad (dryMem c) (base c+56) 64=memLoad c.mem (source c+16) 64 := by
  have tail_ : base c+56=slot c (44 : Slot) := by unfold base slot; dsimp; bv_omega
  have wr : Writable code c.mem (base c+56) 8 := tail_ ▸ room.room.write 44 (by decide)
  let a := KeptBytes.store (dryC c) (copy c) (memLoad c.mem (source c) 128)
  let b := KeptBytes.store (dryD c) (base c+56) (memLoad c.mem (source c+16) 64)
  let d := KeptBytes.store (dryE c) (coreSlot c) dryPC
  have value := memLoad_memStore_kernel code (dryC c) (copy c) (by decide) (by decide) (memLoad c.mem (source c) 128) ((typeFrame c).writable room.copyWrite)
  have second := memLoad_memStore_kernel code (dryD c) (base c+56) (by decide) (by decide)
    (memLoad c.mem (source c+16) 64) (((typeFrame c).trans a).writable wr)
  constructor
  · apply Eq.trans ((b.trans d).load room.copyWrite.1 ?_) value
    intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Apart.of_space' ((typeFrame c).trans a).space words
    · exact Apart.of_space' ((typeFrame c).trans a).space front
  · apply Eq.trans (d.load wr.1 ?_) second
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' (((typeFrame c).trans a).trans b).space last

theorem dryRoute {c} (room : DryRoom c) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "vfprintf" c.args c.mem s=some t ∧ CoreChild c inner 0 ∧ inner.mem=dryMem c ∧
      ∀ u, Thread.enterFn image "printf_core" inner.args inner.mem (frame 2 dryPC::s)=some u → StepsLe image 25 t u := by
  obtain ⟨t,v,ent,front,r⟩ := enter room.room s
  obtain ⟨inner,child,mem,go⟩ := dryCall room r s
  refine ⟨t,inner,ent,child,mem,?_⟩
  intro u hit; rw [hit] at go; exact front.trans (StepsLe.blockAt lookup go (n:=12) (by decide))

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
