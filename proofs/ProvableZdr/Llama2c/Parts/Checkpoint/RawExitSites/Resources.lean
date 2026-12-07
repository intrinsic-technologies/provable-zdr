import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Prefix
import ProvableZdr.Llama2c.RunState.Machine.WriterRoom
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes

namespace ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
open Basic ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls StackWords WriteRequest PipeWrite
open Mallocng Spec Composition

private theorem nestedSlot {m c} {above : Nat} (w : Window m (Call.rsp c) 2208 above)
    {i : Fgets.Slot} (hi : i.val≤6) (top : 8≤above)
    {base : Ptr} (sp : base=c.rsp-64) (k : Nat) (depth : k≤144) :
    Apart m (slot c i) 8 (base-BitVec.ofNat 64 k) 8 := by
  have addr : base-BitVec.ofNat 64 k=c.rsp-BitVec.ofNat 64 (64+k) := by
    rw [sp,BitVec.sub_sub,BitVec.ofNat_add]; rfl
  rw [addr]
  apply w.apartAt (k:=8*i.val) (k':=64+k) <;> omega

/-- The seven outer saved words precede the nested stack writes. The only
    remaining written ranges are the stderr FILE and the selected errno word. -/
theorem LiteralWriterAt.savedFrame {p len c core writer above} (site : LiteralWriterAt p len c core writer)
    (w : Window c.mem c.rsp 2208 above) (top : 8≤above) (ret : c.Returnable)
    (errno : Outside c.rsp 2208 above (Musl.errnoSlot (prepared writer) (word writer.args 53)) 4) :
    FwriteFrame c core writer := by
  have sp : core.rsp=c.rsp-64 := site.outer.sp
  have ws : writer.rsp=c.rsp-64 := site.inner.stack.trans sp
  have cspace := site.outer.frame.space
  have wspace : Memory.space writer.mem=Memory.space c.mem := by
    rw [site.inner.memory]; exact (Fwritex.setupFrame core).space.trans cspace
  refine ⟨site.outer,site.inner,site.entry,ret,site.restore,?_,?_⟩
  · intro i hi r member
    apply Apart.of_space' cspace
    rcases List.mem_append.mp member with spills|mode_
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spills
      exact nestedSlot w hi top sp (8*pair.1.val) (by have := pair.1.isLt; omega)
    · by_cases fresh : Fwritex.limit core=0
      · rw [ite_eq_left fresh] at mode_
        simp only [Fwritex.modeWrites,List.mem_cons,List.not_mem_nil,or_false] at mode_
        have file := site.entry.file
        have a := site.entry.apart i
        have fp : Fwritex.fp core=Fwrite.fp c := site.outer.file
        rcases mode_ with eq|eq|eq|eq|eq|eq <;> subst r
        · exact nestedSlot w hi top sp 48 (by decide)
        · rw [fp]; exact file.apartFrame a 136 4 (by decide) (by decide)
        · rw [fp]; simpa using file.apartFrame a 0 4 (by decide) (by decide)
        · rw [fp]; exact file.apartFrame a 8 16 (by decide) (by decide)
        · rw [fp]; exact file.apartFrame a 56 8 (by decide) (by decide)
        · rw [fp]; exact file.apartFrame a 32 16 (by decide) (by decide)
      · rw [ite_eq_right fresh] at mode_; contradiction
  · intro i hi r member
    apply Apart.of_space' wspace
    rcases List.mem_append.mp member with prefix_|tail
    · rcases List.mem_append.mp prefix_ with spills|ranges_
      · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spills
        exact nestedSlot w hi top ws (8*pair.1.val) (by have := pair.1.isLt; omega)
      · simp only [errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at ranges_
        rcases ranges_ with eq|eq|eq|eq <;> subst r
        · simpa [linkSlot,BitVec.sub_sub] using nestedSlot w hi top ws 112 (by decide)
        · simpa [linkSlot,BitVec.sub_sub] using nestedSlot w hi top ws 128 (by decide)
        · simpa [linkSlot,BitVec.sub_sub] using nestedSlot w hi top ws 144 (by decide)
        · exact (w.apartSlot c rfl (by decide) top errno i).symm
    · obtain rfl := List.mem_singleton.mp tail
      have fp : WriteRequest.file writer=Fwrite.fp c := site.inner.file.trans site.outer.file
      exact fp ▸ site.entry.apart i

theorem LiteralWriterAt.kept {p len c core writer} (site : LiteralWriterAt p len c core writer) :
    KeptBytes c.mem writer.mem (Fwrite.publicWrites c ++ Fwritex.setupWrites core) :=
  site.inner.memory ▸ site.outer.frame.trans (Fwritex.setupFrame core)

/-- The nested stderr call preserves loads below its stack window and disjoint
    from its FILE, including the input literal, FS and stdout. -/
theorem LiteralWriterAt.loadOffFile {p len c core writer above} (site : LiteralWriterAt p len c core writer)
    (win : Window c.mem c.rsp 2208 above) (top : 8≤above) (fp : Fwrite.fp c=stderr)
    {a : Ptr} {n : Nat} (sep : a.toNat+n/8≤stderr.toNat ∨ stderr.toNat+Musl.Stdio.fileBytes≤a.toNat)
    (bound : a.toNat+n/8≤c.rsp.toNat-2208) : memLoad writer.mem a n=memLoad c.mem a n := by
  have limit : a.toNat+n/8≤Memory.userLimit := by have := win.high; omega
  have out : Outside c.rsp 2208 above a (n/8) := ⟨limit,.inl bound⟩
  apply site.kept.load limit
  intro r hr
  rcases List.mem_append.mp hr with outer|inner
  · apply win.outApart out
    rcases List.mem_append.mp outer with spills|link
    · exact slotsIn c rfl (by decide) top _ r spills
    · obtain rfl := List.mem_singleton.mp link
      exact ⟨64,by decide,by change 8≤64+above; omega,rfl⟩
  · have cf : Fwritex.fp core=stderr := site.outer.file.trans fp
    rcases messageSetupLocation cf inner with ⟨k,hk,rfl⟩|stat
    · have sp : core.rsp=c.rsp-64 := site.outer.sp
      have addr : core.rsp-BitVec.ofNat 64 k=c.rsp-BitVec.ofNat 64 (64+k) := by
        rw [sp,BitVec.sub_sub,BitVec.ofNat_add]; rfl
      apply win.outApart out
      exact ⟨64+k,by omega,by change 8≤64+k+above; omega,addr⟩
    · apply win.injective.apart limit (Nat.le_trans stat.2 (by decide))
      rcases sep with lo|hi
      · exact .inl (Nat.le_trans lo stat.1)
      · exact .inr (Nat.le_trans stat.2 hi)

/-- The FILE's only vector is a readable caller literal below the stack.
    The small request is admitted on the selected allocated address space. -/
theorem LiteralWriterAt.source {p len c core writer above sp} (site : LiteralWriterAt p len c core writer)
    (w : Window writer.mem writer.rsp 992 above) (top : 8≤above)
    (user : writer.rsp.toNat≤AddressSpace.userAddressLimit)
    (outside : Outside writer.rsp 992 above p len.toNat)
    (literal : Readable writer.mem p len.toNat) (range : p.toNat+len.toNat≤AddressSpace.userAddressLimit)
    (small : len.toNat≤LinuxUser.Syscalls.Files.maxRwCount) (selected : writer.mem.currentSpace?=some sp)
    (allocated : ∀ a bp off, Memory.location (Memory.space writer.mem) a=some (bp,off) → bp<writer.mem.backing.nextPage) :
    Source writer sp := by
  have empty : pos writer=base writer := (Llama2c.ReadCheckpoint.stderrBounds site.file).1
  refine ⟨selected,allocated,?_,?_,?_,?_,?_⟩
  · rw [site.vector]; simp only [iovAddr,ite_eq_left empty,List.length_cons,List.length_nil]
    change (writer.rsp-72).toNat+16≤_
    have addr : (writer.rsp-72).toNat=writer.rsp.toNat-72 := w.at_ (k:=72) (by decide)
    have lower := w.low; omega
  · intro v hv; rw [site.vector] at hv; obtain rfl := List.mem_singleton.mp hv; exact range
  · intro v hv; rw [site.vector] at hv; obtain rfl := List.mem_singleton.mp hv; simpa using literal
  · intro v hv r hr; rw [site.vector] at hv; obtain rfl := List.mem_singleton.mp hv
    simpa using w.outApart outside (slotsIn writer rfl (by decide) top _ r hr)
  · rw [←entries_sum,site.vector]; simpa using small

/-- A timer-independent errno frame for the native write callback. -/
theorem directScratch {writer : Call} {above} (w : Window writer.mem writer.rsp 992 above) (top : 8≤above)
    (tls : Tls writer.mem (word writer.args 53) writer.rsp 992 above) : Scratch writer := by
  have writes := frame writer
  have win := w.of_space writes.space
  have kept := tls.kept w writes (slotsIn writer rfl (by decide) top _)
  have link : linkSlot writer=writer.rsp-112 := by unfold linkSlot; bv_omega
  refine ⟨fun u sp fs => syscallRetOk win kept (k:=112) (by decide) top u (sp.trans link) fs,kept.fsRead,?_,?_⟩
  · rw [link]
    exact win.outApart (x:=(writer.rsp-112,8)) kept.fsOut ⟨112,by decide,by change 8≤112+above; omega,rfl⟩
  · intro i live r hr
    have small : i.val≤12 := by rcases live with h|rfl|rfl <;> first | omega | decide
    have apart (k : Nat) (lo : 112≤k) (hi : k≤144) :
        Apart (prepared writer) (slot writer i) 8 (writer.rsp-BitVec.ofNat 64 k) 8 := by
      apply win.apartAt (k:=8*i.val) (k':=k) <;> omega
    simp only [errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h <;> subst r
    · simpa [link] using apart 112 (by decide) (by decide)
    · simpa [link,BitVec.sub_sub] using apart 128 (by decide) (by decide)
    · simpa [link,BitVec.sub_sub] using apart 144 (by decide) (by decide)
    · exact (win.apartSlot writer rfl (by decide) top kept.errnoOut i).symm

end ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites
