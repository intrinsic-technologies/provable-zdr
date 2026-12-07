import ProvableZdr.Llama2c.BuildTokenizer.BuildBytes
import ProvableZdr.Llama2c.Musl.Stdio.FopenNormalize

namespace ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer

def ranges (p : BitVec 64) (i : Nat) : Nat → List Range
  | 0 => []
  | n+1 => (dest p i,16)::ranges p (i+1) n

theorem copyFrame (p : BitVec 64) (i n : Nat) (m : KernelData) :
    KeptBytes m (copy p i n m) (ranges p i n) := by
  induction n generalizing i m with
  | zero => exact .refl m []
  | succ n ih =>
    exact (KeptBytes.store m (dest p i) (memLoad m (rom i) 128)).trans (ih (i+1) _)

def initialRanges (p : BitVec 64) : List Range :=
  [(p+8,8),(dest p 0,16),(p+16,8),(dest p 1,16)]++ranges p 2 3

theorem initialFrame (v : Regs) (m : KernelData) :
    KeptBytes m (initial v m) (initialRanges (word v 5)) := by
  let p := word v 5
  let a := memStore m (p+8) (word v 0)
  let b := memStore a (dest p 0) (memLoad m (rom 0) 128)
  let c := memStore b (p+16) (0:BitVec 64)
  exact ((((KeptBytes.store m (p+8) (word v 0)).trans
    (KeptBytes.store a (dest p 0) (memLoad m (rom 0) 128))).trans
    (KeptBytes.store b (p+16) (0:BitVec 64))).trans
    (KeptBytes.store c (dest p 1) (memLoad b (rom 1) 128))).trans (copyFrame p 2 3 _)

theorem Room.kept {m m' p writes} (r : Room m p) (k : KeptBytes m m' writes) : Room m' p :=
  ⟨fun i => k.readable (r.source i),fun i => k.writable (r.dest i),k.writable r.scores,k.writable r.sorted⟩

def openedMem (v : Regs) (m : KernelData) :=
  let p := word v 5
  pushed v (copy p 26 6 (copy p 19 7 (copy p 12 7 (copy p 5 7 (initial v m))))) 0x404402

def openRanges (v : Regs) : List Range :=
  let p := word v 5
  initialRanges p++ranges p 5 7++ranges p 12 7++ranges p 19 7++ranges p 26 6++[(slot v,8)]

theorem openFrame (v : Regs) (m : KernelData) : KeptBytes m (openedMem v m) (openRanges v) := by
  let p := word v 5
  exact (((((initialFrame v m).trans (copyFrame p 5 7 _)).trans (copyFrame p 12 7 _)).trans
    (copyFrame p 19 7 _)).trans (copyFrame p 26 6 _)).trans (KeptBytes.store _ (slot v) (0x404402:BitVec 64))

private theorem savedWord {v w : Regs} {l : List Nat} (h : RegistersKeptBut l v w) (i : Nat)
    (valid : i<Reg.count) (kept : i∉l) : word w i valid=word v i valid :=
  congrArg (Value.get 64) (h.get i valid kept)

structure OpenArgs (v w : Regs) : Prop where
  path : word w 7=word v 3
  mode : word w 6=0x413010
  stack : word w 4=slot v
  saved : RegistersKeptBut [4,6,7,23] v w

/-- From the score allocation's return through the linked fopen entry. The
    footprint includes the 32 vector stores, both pointer fields and the guard. -/
theorem beforeOpen (v : Regs) (m : KernelData) (s : Frames) (room : Room m (word v 5))
    (wr : Writable Img.image.code m (slot v) 8) :
    ∃ w u, Thread.enterFn Img.image "fopen" w (openedMem v m) (frames 7 0x404402 s)=some u ∧
      StepsN Img.image 69 (block 2 b2 v m s) u ∧ OpenArgs v w := by
  let p := word v 5
  obtain ⟨v3,e2,path,mode,k2⟩ := beginCopy v m s room
  have p3 := savedWord k2 5 (by decide) (by decide)
  have fr2 := initialFrame v m
  obtain ⟨v4,e3,k3⟩ := copyGroup .first v3 _ s (p3 ▸ room.kept fr2)
  have p4 := (savedWord k3 5 (by decide) (by decide)).trans p3
  simp only [Group.start,p3] at e3
  have fr3 := fr2.trans (copyFrame p 5 7 _)
  obtain ⟨v5,e4,k4⟩ := copyGroup .second v4 _ s (p4 ▸ room.kept fr3)
  have p5 := (savedWord k4 5 (by decide) (by decide)).trans p4
  simp only [Group.start,p4] at e4
  have fr4 := fr3.trans (copyFrame p 12 7 _)
  obtain ⟨v6,e5,k5⟩ := copyGroup .third v5 _ s (p5 ▸ room.kept fr4)
  have p6 := (savedWord k5 5 (by decide) (by decide)).trans p5
  simp only [Group.start,p5] at e5
  have fr5 := fr4.trans (copyFrame p 19 7 _)
  have sp : word v6 4=word v 4 := (savedWord k5 4 (by decide) (by decide)).trans
    ((savedWord k4 4 (by decide) (by decide)).trans
    ((savedWord k3 4 (by decide) (by decide)).trans (savedWord k2 4 (by decide) (by decide))))
  have sl : slot v6=slot v := congrArg (fun a : BitVec 64 => a-8) sp
  obtain ⟨w,e6,ws,k6⟩ := openCall v6 _ s (p6 ▸ room.kept fr5) (sl ▸ fr5.writable wr)
  let u := (Thread.enterFn Img.image "fopen" w (openedMem v m) (frames 7 0x404402 s)).getD (block 2 b2 v m s)
  have enter : Thread.enterFn Img.image "fopen" w (openedMem v m) (frames 7 0x404402 s)=some u := by
    dsimp only [u]; rw [Thread.enterFn_of_func Musl.Stdio.Fopen.lookup,Thread.enter_of_func Musl.Stdio.Fopen.lookup]; rfl
  unfold pushed at e6
  rw [p6,sl] at e6
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "fopen" w (openedMem v m) (frames 7 0x404402 s)) at e6
  rw [enter] at e6
  let step {n b v m u} (h : (block n b v m s).blockStep Img.image=.next u) :=
    StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup h
  refine ⟨w,u,enter,((((step e2).trans (step e3)).trans (step e4)).trans (step e5)).trans (step e6),?_,?_,ws.trans sl,?_⟩
  · exact (savedWord k6 7 (by decide) (by decide)).trans ((savedWord k5 7 (by decide) (by decide)).trans
      ((savedWord k4 7 (by decide) (by decide)).trans ((savedWord k3 7 (by decide) (by decide)).trans path)))
  · exact (savedWord k6 6 (by decide) (by decide)).trans ((savedWord k5 6 (by decide) (by decide)).trans
      ((savedWord k4 6 (by decide) (by decide)).trans ((savedWord k3 6 (by decide) (by decide)).trans mode)))
  · intro i hi
    have h : i.val≠4 ∧ i.val≠6 ∧ i.val≠7 ∧ i.val≠23 := by simpa using hi
    exact (k6 i (by simp [h])).trans ((k5 i (by simp [h])).trans
      ((k4 i (by simp [h])).trans ((k3 i (by simp [h])).trans (k2 i (by simp [h])))))

end ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
