import ProvableZdr.Llama2c.Musl.Stdio.FwritexFitting
import ProvableZdr.Llama2c.Musl.Stdio.FwritexSuffix
import ProvableZdr.Llama2c.Musl.Stdio.WriterCaseDirection

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev afterLine (c : Call) := src c+lineLength c
abbrev left (c : Call) := count c-lineLength c

theorem lineNat (c : Call) : (lineLength c).toNat=lineCount c := by
  have small := throughLF_le c c.mem (count c).toNat
  have cap := (count c).isLt
  rw [lineLength,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold lineCount; omega)]

theorem leftNat (c : Call) : (left c).toNat=(count c).toNat-lineCount c := by
  have small := throughLF_le c c.mem (count c).toNat
  unfold left
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [lineNat]; exact small)),lineNat]

structure RestGeometry (c : Call) (m : KernelData) : Prop where
  copy : CopyRoom c m (writePos c m) (afterLine c) (left c).toNat
  buffer : Apart m (writePos c m) (left c).toNat (fp c) fileBytes
  stack : ∀ i : Slot, Apart m (slot c i) 8 (writePos c m) (left c).toNat

structure LineRoom (c : Call) (first : Bool) extends Fitting c where
  line : (lineMode c (setup c)).msb=false
  nonempty : lineCount c≠0
  ret : c.Returnable
  direction : c.args[22].get 1=0
  target : field (setup c) (fp c) 72 64=link (writer first)
  callback : ∀ v inner, Registers c v → LineChild c (lineLength c) v (setup c) inner →
    ∃ a : WriterCase.Activation first, WriterCase.caller first a=inner ∧ WriterCase.ready first a
  saved : ∀ v (a : WriterCase.Activation first), Registers c v → LineChild c (lineLength c) v (setup c) (WriterCase.caller first a) →
    ∀ i : Slot, i.val≤5 → WriterCase.Away first a (slot c i) 8
  suffix : ∀ v (a : WriterCase.Activation first), Registers c v → LineChild c (lineLength c) v (setup c) (WriterCase.caller first a) →
    ∀ o rs, WriterCase.post first a o rs → word o.values 0=lineLength c → RestGeometry c o.store

theorem LineChild.guard {c n v m inner} (h : LineChild c n v m inner) (wr : Writable code m (childSlot c) 8) : inner.ret=linePC := by
  unfold Call.ret; rw [h.memory,h.stack]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr

theorem LineChild.resume {c v m n inner o} (h : LineChild c n v m inner) (r : Registers c v) (splitAt : word v 3=n)
    (abi : inner.Returns o) (df : o.values[22]=inner.args[22]) :
    Registers c o.values ∧ word o.values 3=n := by
  have k := h.saved.trans abi.2.2
  refine ⟨⟨?_,k.2.2.1.trans r.file,k.2.1.trans r.source,k.2.2.2.1.trans r.len,df.trans (h.df.trans r.df),
    k.2.2.2.2.2.1.trans r.high,k.2.2.2.2.2.2.trans r.ctrl⟩,k.1.trans splitAt⟩
  rw [abi.2.1,h.stack]; unfold childSlot slot; dsimp; bv_omega

theorem LineRoom.afterWriter {c first v a o rs} (h : LineRoom c first) (live : Registers c v)
    (child : LineChild c (lineLength c) v (setup c) (WriterCase.caller first a))
    (ready : WriterCase.ready first a) (post : WriterCase.post first a o rs) :
    ExitFrame c o.store ∧ Memory.space o.store=Memory.space c.mem := by
  have b := WriterCase.keeps ready post
  have push := KeptBytes.store (setup c) (childSlot c) linePC
  have link : KeptBytes (setup c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ push
  have setupView := (setupFrame c).space
  have frame := (h.entry.exitSetup h.ret).kept link (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' setupView (h.entry.room.apart i 6 (by intro eq; subst i; contradiction)))
  refine ⟨⟨?_,?_,frame.low⟩,b.1.trans (link.space.trans setupView)⟩
  · intro i hi; exact ⟨(frame.read i hi).1,Accessible.of_space' b.1 (frame.read i hi).2⟩
  · intro i hi; exact (b.2 (slot c i) 64 (frame.read i hi).1 (h.saved v a live child i hi)).trans (frame.saved i hi)

theorem RestGeometry.tail {c m} (g : RestGeometry c m) (entry : Entry c) (frame : ExitFrame c m)
    (view : Memory.space m=Memory.space c.mem) : TailRoom c m (afterLine c) (writePos c m) (left c) := by
  have file := WriteRequest.fileAccessOfSpace entry.file view
  refine ⟨file,frame,g.copy,?_,?_⟩
  · intro i hi w hw
    simp only [copyTailWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact Apart.of_space' view (entry.room.apart i 6 (by intro eq; subst i; contradiction))
    · exact g.stack i
    · exact Apart.of_space' view (entry.file.apartFrame (entry.apart i) 40 8 (by decide) (by decide))
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Apart.of_space' view (entry.file.apartFrame (entry.apart 6) 40 8 (by decide) (by decide)).symm
    · exact (file.apartFrame g.buffer 40 8 (by decide) (by decide)).symm

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
