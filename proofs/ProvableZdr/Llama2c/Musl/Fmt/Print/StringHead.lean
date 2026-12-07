import ProvableZdr.Llama2c.Musl.Fmt.Print.StringUse
import ProvableZdr.Llama2c.Musl.Fmt.Print.Emit

/-! # The emitting loop head on the string FILE

`B` is the sprintf scratch base. The formatter frame is `B+64`, its va
pointer `B+440` and the register-save area `B+1136`. Between the core entry
and its return, every store lies in `snWall`. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

/-- Formatter frame, scan scratch and writer stack; gp_offset; buffer;
cookie and FILE; destination. -/
abbrev snWall (B D : BitVec 64) (L : Nat) : List Range :=
  [(B,392),(B+440#64,4),(snBuffer B,80),(stringCookie B,248),(D,L+1)]

/-- The remaining string operands, consumed from register-save slot `i`. -/
def OpsAt (m : KernelData) (B : BitVec 64) (D : BitVec 64) (L : Nat) : Nat → List Operand → Prop
  | _, [] => True
  | i, .str p bs::ops => i<6 ∧ memLoad m (B+1136#64+u64 (8*i)) 64=p ∧ p≠0 ∧ ProvableZdr.Llama2c.CString m p bs ∧
      Away m p (bs.length+1) [(B,1320),(D,L+1)] ∧ OpsAt m B D L (i+1) ops
  | _, .int _::_ => False

/-- Output still to be sent by the remaining items. -/
def itemsOutput (items : List Item) : Nat := ((items.flatMap Item.chunks).flatten).length

structure SnHead (B D : BitVec 64) (L : Nat) (core : Call) (items : List Item) (p : BitVec 64) (sent i : Nat)
    (m : KernelData) : Prop where
  kept : KeptBytes core.mem m (snWall B D L)
  file : ∃ k q, k+q=sent ∧ SnFile B D L k q m
  flags : memLoad m (stringFile B) 32=0
  flagsByte : memLoad m (stringFile B) 8=0
  slotFile : memLoad m (B+64#64+144#64) 64=stringFile B
  slotVa : memLoad m (B+64#64+120#64) 64=B+440#64
  saved : SavedFrame core (B+64#64) m
  gp : memLoad m (B+440#64) 32=u32 (8*i)
  remain : sent+itemsOutput items=L
  fmt : ProvableZdr.Llama2c.CString core.mem p (items.flatMap Item.bytes)
  fmtAway : Away core.mem p ((items.flatMap Item.bytes).length+1) [(B,1320),(D,L+1)]
  ops : OpsAt core.mem B D L i (items.flatMap Item.operands)
  base : memLoad core.mem (B+440#64+16#64) 64=B+1136#64
  readable : Readable core.mem (B+440#64) 24

/-- A load in the scratch frame survives stores elsewhere in the frame or in the destination. -/
theorem frameLoad {B D : BitVec 64} {L : Nat} {m m' : KernelData} {W : List Range} (fr : Region m B 1328)
    (out : Apart m D (L+1) B 1328) (lowD : D.toNat+(L+1)≤Memory.userLimit) (kept : KeptBytes m m' W)
    {x : BitVec 64} {n : Nat} (lo : B.toNat≤x.toNat) (hi : x.toNat+n/8≤B.toNat+1328)
    (away : ∀ w∈W, (B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1328 ∧ (x.toNat+n/8≤w.1.toNat ∨ w.1.toNat+w.2≤x.toNat)) ∨
      (D.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤D.toNat+(L+1))) :
    memLoad m' x n=memLoad m x n := by
  have low := fr.low
  apply kept.load (by omega)
  intro w hw
  rcases away w hw with ⟨a,b,c⟩|⟨a,b⟩
  · exact fr.apartNat (by omega) (by omega) a b c
  · exact (fr.apartIn out lo hi).sub lowD a b

/-- The saved formatter registers survive stores that avoid their slots. -/
theorem SavedFrame.keep {c : Call} {B : BitVec 64} {m m' : KernelData} {W : List Range} (h : SavedFrame c B m)
    (kept : KeptBytes m m' W) (load : ∀ off, 280≤off → off+8≤336 → memLoad m' (B+BitVec.ofNat 64 off) 64=memLoad m (B+BitVec.ofNat 64 off) 64) :
    SavedFrame c B m' :=
  ⟨h.region.ofSpace kept.space,h.sp,(load 328 (by decide) (by decide)).trans h.ret,(load 280 (by decide) (by decide)).trans h.rbx,
    (load 288 (by decide) (by decide)).trans h.r12,(load 296 (by decide) (by decide)).trans h.r13,
    (load 304 (by decide) (by decide)).trans h.r14,(load 312 (by decide) (by decide)).trans h.r15,
    (load 320 (by decide) (by decide)).trans h.rbp⟩

namespace SnHead

variable {B D : BitVec 64} {L : Nat} {core : Call} {items : List Item} {p : BitVec 64} {sent i : Nat} {m : KernelData}

/-- Static facts at the core entry are still true in `m`. -/
theorem stringAt (h : SnHead B D L core items p sent i m) {x : BitVec 64} {bs : List UInt8}
    (s : ProvableZdr.Llama2c.CString core.mem x bs) (away : Away core.mem x (bs.length+1) [(B,1320),(D,L+1)]) :
    ProvableZdr.Llama2c.CString m x bs := by
  have low := (h.file.choose_spec.choose_spec.2).frame.low
  apply stringAfterWrites s h.kept
  intro w hw
  have ab : Apart core.mem x (bs.length+1) B 1320 := away (B,1320) (by simp)
  have ad : Apart core.mem x (bs.length+1) D (L+1) := away (D,L+1) (by simp)
  have lowB : B.toNat+1320≤Memory.userLimit := by omega
  have off (o : Nat) (hi : o<1320) : (B+BitVec.ofNat 64 o).toNat=B.toNat+o := offLit lowB o hi
  simp only [snWall,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> dsimp only
  · exact ab.sub lowB (Nat.le_refl _) (by omega)
  · exact ab.sub lowB (by rw [off 440 (by decide)]; omega) (by rw [off 440 (by decide)]; omega)
  · exact ab.sub lowB (by rw [off 512 (by decide)]; omega) (by rw [off 512 (by decide)]; omega)
  · exact ab.sub lowB (by rw [off 832 (by decide)]; omega) (by rw [off 832 (by decide)]; omega)
  · exact ad

end SnHead

end ProvableZdr.Llama2c.Musl.Fmt.Print
