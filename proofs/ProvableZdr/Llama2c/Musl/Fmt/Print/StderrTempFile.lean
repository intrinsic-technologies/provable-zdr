import ProvableZdr.Llama2c.Musl.Fmt.Print.StringProgram
import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingSteps

/-! # stderr with vfprintf's temporary buffer

When vfprintf formats to the unbuffered static stderr FILE, it installs an
80-byte buffer in its own frame. With the emitting core frame at `B+64`,
that buffer is `B+512`, and the core's va_list is `B+440`. Every address
here is in one physically injective space, so separation is numeric.
The writers are the fitting, syscall-free `__fwritex` calls. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print

variable {requireQuiet : Bool}
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

abbrev errBuffer (B : BitVec 64) := B+512#64

/-- The pending bytes between FILE.wbase and FILE.wpos. -/
def tempSink : FileSink where
  Emits f bs m k := chunk k (field k f 56 64) (pending k f)=chunk m (field m f 56 64) (pending m f)++bs
  nil _ _ := (List.append_nil _).symm
  append first next := by rw [next,first,List.append_assoc]

def tempChoiceFor (requireQuiet : Bool) (n : Nat) : WriterChoice tempSink (fittingWriter requireQuiet) where
  context k d := match k with
    | .direct => d
    | .padZero => (⟨d,id,n⟩ : LabelContext (fittingWriter requireQuiet))
  limit := n

abbrev tempChoice := tempChoiceFor true

/-- Stack scratch, gp_offset, buffer, and stderr's write cursor. -/
abbrev errWall (B : BitVec 64) : List Range := [(B,392),(B+440#64,4),(errBuffer B,80),(stderr+40,8)]

/-- Everything a fitting writer may change. -/
abbrev errWriterWrites (B : BitVec 64) : List Range := [(B,56),(errBuffer B,80),(stderr+40,8)]

/-- stderr between writer calls, with `q` bytes pending in the temporary buffer. -/
structure ErrFile (B : BitVec 64) (q : Nat) (m : KernelData) (requireQuiet : Bool := true) : Prop where
  inj : AllInjective m
  frame : Region m B 592
  above : 0x417108≤B.toNat
  file : FileAccess m stderr
  small : q≤80
  wend : field m stderr 32 64=errBuffer B+80#64
  wpos : field m stderr 40 64=errBuffer B+u64 q
  wbase : field m stderr 56 64=errBuffer B
  lbf : field m stderr 144 32=0xffffffff#32
  flags : Towrite.denied (memLoad m stderr 32)=false
  clear : clearFile stderr m
  clearByte : memLoad m stderr 8 &&& 32#8=0#8
  timer : if requireQuiet then NoArmedTimer m else True

theorem timerKept {m k : KernelData} {ws} (h : NoArmedTimer m) (fr : KeptBytes m k ws) : NoArmedTimer k := by
  obtain ⟨_,rfl⟩ := fr.eq
  exact h

theorem fittingTimerKept {m k : KernelData} {ws}
    (h : if requireQuiet then NoArmedTimer m else True) (fr : KeptBytes m k ws) :
    if requireQuiet then NoArmedTimer k else True := by
  cases requireQuiet
  · trivial
  · exact timerKept h fr

theorem stderrNat : (stderr : BitVec 64).toNat=0x417020 := rfl

/-- An offset up to and including the end of a range below the user limit. -/
theorem addNat {P : BitVec 64} {N off : Nat} (low : P.toNat+N≤Memory.userLimit) (h : off≤N) :
    (P+u64 off).toNat=P.toNat+off := by
  have ul : Memory.userLimit=2^47 := rfl
  rw [ul] at low
  unfold u64; rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem stderr40 : (stderr+40 : BitVec 64).toNat=0x417048 := rfl

theorem stderrOff (off : Nat) (h : off<232) : (stderr+BitVec.ofNat 64 off).toNat=0x417020+off :=
  toNat_add_ofNat (n:=232) (by decide) h

namespace ErrFile

variable {B : BitVec 64} {q : Nat} {m : KernelData}

theorem low (h : ErrFile (requireQuiet:=requireQuiet) B q m) : B.toNat+592≤Memory.userLimit := h.frame.low

theorem bufNat (h : ErrFile (requireQuiet:=requireQuiet) B q m) : (errBuffer B).toNat=B.toNat+512 := offLit h.low 512 (by decide)

theorem posNat (h : ErrFile (requireQuiet:=requireQuiet) B q m) : (errBuffer B+u64 q).toNat=B.toNat+512+q := by
  have s := h.small
  rw [show errBuffer B+u64 q=B+u64 (512+q) by unfold errBuffer u64; rw [BitVec.add_assoc,←BitVec.ofNat_add]]
  have lo := addNat (N:=592) (off:=512+q) h.low (by omega)
  rw [lo]; omega

theorem pendingEq (h : ErrFile (requireQuiet:=requireQuiet) B q m) : pending m stderr=q := by
  have s := h.small
  unfold pending; rw [h.wpos,h.wbase,h.posNat,h.bufNat]; omega

theorem bytes (h : ErrFile (requireQuiet:=requireQuiet) B q m) :
    chunk m (field m stderr 56 64) (pending m stderr)=chunk m (errBuffer B) q := by
  rw [h.pendingEq,h.wbase]

/-- A load that is numerically apart from every changed range. -/
theorem loadKept {n W} (h : ErrFile (requireQuiet:=requireQuiet) B q m) (kept : KeptBytes m n W) {x : BitVec 64} {r : Nat}
    (lo : x.toNat+r/8≤Memory.userLimit) (away : ∀ w∈W, w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint (x,r/8) w) :
    memLoad n x r=memLoad m x r :=
  kept.load_disj h.inj lo away

/-- Stores in the stack scratch below the buffer keep the FILE state,
its pending bytes and its flags. -/
theorem keep {n W} (h : ErrFile (requireQuiet:=requireQuiet) B q m) (kept : KeptBytes m n W)
    (inside : ∀ w∈W, B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+512) :
    ErrFile (requireQuiet:=requireQuiet) B q n ∧ chunk n (field n stderr 56 64) (pending n stderr)=chunk m (field m stderr 56 64) (pending m stderr) ∧
      memLoad n stderr 32=memLoad m stderr 32 ∧ memLoad n stderr 8=memLoad m stderr 8 := by
  have low := h.low; have ab := h.above; have s := h.small
  have view := kept.space
  have far {x : BitVec 64} {r : Nat} (lo : x.toNat+r/8≤B.toNat ∨ B.toNat+512≤x.toNat) (hi : x.toNat+r/8≤Memory.userLimit) :
      memLoad n x r=memLoad m x r := by
    apply h.loadKept kept hi
    intro w hw; have i := inside w hw
    exact ⟨by omega,by unfold NumDisjoint; dsimp only; omega⟩
  have fld (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) : field n stderr off w=field m stderr off w := by
    unfold field; have a := stderrOff off (by omega); apply far <;> omega
  have f32 : memLoad n stderr 32=memLoad m stderr 32 := by apply far <;> simp [stderrNat] <;> omega
  have f8 : memLoad n stderr 8=memLoad m stderr 8 := by apply far <;> simp [stderrNat] <;> omega
  have file : ErrFile (requireQuiet:=requireQuiet) B q n :=
    ⟨h.inj.of_space view,h.frame.ofSpace view,ab,WriteRequest.fileAccessOfSpace h.file view,s,
      (fld 32 64 (by decide) (by decide)).trans h.wend,(fld 40 64 (by decide) (by decide)).trans h.wpos,(fld 56 64 (by decide) (by decide)).trans h.wbase,
      (fld 144 32 (by decide) (by decide)).trans h.lbf,by rw [f32]; exact h.flags,by unfold clearFile; rw [f32]; exact h.clear,
      by rw [f8]; exact h.clearByte,fittingTimerKept (requireQuiet:=requireQuiet) h.timer kept⟩
  have bufN := h.bufNat
  have pend : chunk n (errBuffer B) q=chunk m (errBuffer B) q := by
    apply chunkKept kept (by omega)
    intro w hw; have i := inside w hw
    exact h.inj.apart (by omega) (by omega) (by unfold NumDisjoint; dsimp only; omega)
  refine ⟨file,?_,f32,f8⟩
  rw [file.bytes,h.bytes,pend]

end ErrFile

end ProvableZdr.Llama2c.Musl.Fmt.Print
