import ProvableZdr.Llama2c.Musl.Fmt.Print.StringGeometry

/-! # One __fwritex call on the string FILE -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

/-- A formatter call of __fwritex on the string FILE. The formatter frame
starts at `B+64`, so the writer's return slot is `B+56`. -/
structure SnWriteAt (B D : BitVec 64) (L k q : Nat) (c : Call) : Prop where
  file : SnFile B D L k q c.mem
  fp : Fwritex.fp c=stringFile B
  sp : c.rsp=B+56#64
  ret : c.Returnable
  df : c.args[22].get 1=0
  total : k+q+(Fwritex.count c).toNat≤L
  source : Readable c.mem (Fwritex.src c) (Fwritex.count c).toNat
  sourceAway : Away c.mem (Fwritex.src c) (Fwritex.count c).toNat (snWriterWrites B D L)

/-- The bytes and FILE state after the call. -/
structure SnWriteDone (B D : BitVec 64) (L k q : Nat) (c : Call) (m : KernelData) : Prop where
  total : ∃ k' q', k'+q'=k+q+(Fwritex.count c).toNat ∧ SnFile B D L k' q' m
  bytes : snBytes D (stringFile B) m=snBytes D (stringFile B) c.mem++chunk c.mem (Fwritex.src c) (Fwritex.count c).toNat

structure SnWritePost (B D : BitVec 64) (L : Nat) (c : Call) (o : Output) : Prop where
  abi : c.Returns o
  df : o.values[22]=c.args[22]
  count : word o.values 0=Fwritex.count c
  frame : KeptBytes c.mem o.store (snWriterWrites B D L)
  flags : memLoad o.store (stringFile B) 32=memLoad c.mem (stringFile B) 32
  flagsByte : memLoad o.store (stringFile B) 8=memLoad c.mem (stringFile B) 8
  state : ∀ k q, SnWriteAt B D L k q c → SnWriteDone B D L k q c o.store

namespace SnWriteAt

variable {B D : BitVec 64} {L k q : Nat} {c : Call} (h : SnWriteAt B D L k q c)
include h

theorem low : B.toNat+1328≤Memory.userLimit := h.file.frame.low

theorem slotAt (i : Fin 7) : StackWords.slot c i=B+u64 (56-8*i.val) := by
  have bound := i.isLt
  unfold StackWords.slot; rw [h.sp]
  have sum : 56-8*i.val+8*i.val=56 := by omega
  rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,u64,←BitVec.ofNat_add,sum]

theorem slotNat (i : Fin 7) : (StackWords.slot c i).toNat=B.toNat+(56-8*i.val) := by
  rw [h.slotAt]; exact offNat h.low _ (by omega)

theorem room : StackWords.Room 6 c := by
  have fr := h.file.frame
  constructor
  · intro i; rw [h.slotAt]; exact fr.readAt _ 8 (by omega) (by decide)
  · intro i _; rw [h.slotAt]; exact fr.writeAt _ 8 (by omega) (by decide)
  · intro i j ne
    have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
    rw [h.slotAt,h.slotAt]
    exact fr.apartAt _ 8 _ 8 (by omega) (by omega) (by decide) (by decide) (by omega)

theorem fileNat : (stringFile B).toNat=B.toNat+848 := offLit h.low 848 (by decide)
theorem bufferNat : (snBuffer B).toNat=B.toNat+512 := offLit h.low 512 (by decide)
theorem cookieNat : (stringCookie B).toNat=B.toNat+832 := offLit h.low 832 (by decide)

theorem fileAccess : FileAccess c.mem (Fwritex.fp c) := by
  rw [h.fp]; have r := h.file.frame.sub 848 232 (by decide) (by decide); exact ⟨r.read,r.write,r.injective⟩

theorem entry : Fwritex.Entry c := by
  refine ⟨h.fileAccess,h.room,fun i => ?_⟩
  have n := h.slotNat i; have f := h.fileNat; have bound := i.isLt; have fb : Stdio.fileBytes=232 := rfl
  rw [h.fp]; apply h.file.frame.apartNat <;> omega

theorem limitNonzero : Fwritex.limit c≠0 := by
  intro zero
  have w := h.file.wend
  unfold Fwritex.limit at zero; rw [h.fp,w] at zero
  have n : (snBuffer B+80#64).toNat=B.toNat+592 := by
    rw [show snBuffer B+80#64=B+BitVec.ofNat 64 592 by unfold snBuffer; bv_omega]; exact offLit h.low 592 (by decide)
  have := congrArg BitVec.toNat zero; rw [n] at this; simp at this

theorem setupEq : Fwritex.setup c=Fwritex.pushed c := by
  simp only [Fwritex.setup,h.limitNonzero,↓reduceIte]

theorem setupField (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤Stdio.fileBytes) :
    field (Fwritex.setup c) (stringFile B) off bits=field c.mem (stringFile B) off bits := by
  rw [h.setupEq,←h.fp]; exact Fwritex.pushedField h.entry off bits lo hi

end SnWriteAt

end ProvableZdr.Llama2c.Musl.Fmt.Print
