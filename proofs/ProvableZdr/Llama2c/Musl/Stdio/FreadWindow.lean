import ProvableZdr.Llama2c.Musl.Stdio.FreadEntry
import ProvableZdr.Llama2c.Musl.Stdio.Towrite

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev first (c : Call) := field c.mem (fp c) 8 64
abbrev last (c : Call) := field c.mem (fp c) 16 64
abbrev marked (c : Call) := Towrite.markMode (prepared c) (fp c)

theorem markFrame (c : Call) : KeptBytes (prepared c) (marked c) [(fp c+136,4)] :=
  KeptBytes.store ..

structure Window (c : Call) (v : Regs) : Prop extends Registers c v where
  start : word v 6 = first c
  stop : word v 2 = last c
  remaining : word v 3 = size c

/-- Set the musl orientation field and branch on the original read window.
The empty case enters the refill loop. Otherwise RSI and RDX delimit the
existing buffered bytes passed to the copy path. -/
theorem inspect {c v} (e : Entry c) (regs : Registers c v) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.fread.b2 v (prepared c) s).blockStep image =
      .next (if first c = last c then block 10 Fn.fread.b10 w (marked c) s
            else block 3 Fn.fread.b3 w (marked c) s) ∧ Window c w := by
  have frame := prepFrame c
  have rm := frame.readable (e.file.readAt 136 4 (by decide) (by decide))
  have wm := frame.writable (e.file.writeAt 136 4 (by decide) (by decide))
  have rf := frame.readable (e.file.readAt 8 8 (by decide) (by decide))
  have rl := frame.readable (e.file.readAt 16 8 (by decide) (by decide))
  have left := prepField e 8 64 (by decide) (by decide)
  have right := prepField e 16 64 (by decide) (by decide)
  change memLoad (prepared c) (fp c+8) 64 = first c at left
  change memLoad (prepared c) (fp c+16) 64 = last c at right
  have mode (x : BitVec 32) : (x.setWidth 64-1).setWidth 32 ||| x = (x-1) ||| x := by
    congr 1; bv_omega
  have p : Value.get 64 v[5] = fp c := regs.file
  rw [Thread.blockStep_enter lookup,Fn.fread.b2_eval]
  dsimp only
  rw [p,image_code,mode]
  erw [ite_eq_left rm,ite_eq_left rf,ite_eq_left rl,ite_eq_left wm]
  rw [left,right,cmpSpec_ZF]
  by_cases empty : first c = last c
  all_goals
    simp only [beq_iff_eq,empty,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.fread.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨⟨regs.file,regs.sp,regs.dest,regs.items,regs.width,regs.total,regs.df,regs.ctrl⟩,?_,rfl,regs.total⟩⟩
  · exact empty.symm
  · rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fread
