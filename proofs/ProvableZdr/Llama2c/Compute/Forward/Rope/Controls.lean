import ProvableZdr.Llama2c.Basic.Common
import X86Proofs.Core.Float

namespace ProvableZdr.Llama2c.Compute.Forward.Rope
open X86 X86.Machine X86.Helpers X86.Runtime X86Proofs
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- FP operations use MXCSR controls, independently of sticky exception status flags. -/
private def agree (s t : RamState) := mxcsrControlBits s.MXCSR = mxcsrControlBits t.MXCSR

private theorem field {x y : BitVec 32} (h : mxcsrControlBits x = mxcsrControlBits y)
    (start width : Nat) (lo : 6 ≤ start) (hi : start+width ≤ 16) :
    x.extractLsb' start width = y.extractLsb' start width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have eq := congrArg (fun z : BitVec 10 => z.getLsbD (start-6+i)) h
  have j : start-6+i < 10 := by omega
  simpa [mxcsrControlBits, j,bound,show 6+(start-6+i) = start+i by omega] using eq

theorem maskedControl {mx : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits 0x1f80) :
    mx.extractLsb' 7 6 = 63 := (field h 7 6 (by decide) (by decide)).trans rfl

private theorem om : ControlRuns agree X86.MXCSR.OM X86.MXCSR.OM := by
  refine ⟨fun s t eq => ⟨_,rfl,?_⟩⟩
  change (Except.ok (t.MXCSR.extractLsb' 10 1), t) = (Except.ok (s.MXCSR.extractLsb' 10 1), t)
  rw [field eq 10 1 (by decide) (by decide)]

private theorem um : ControlRuns agree X86.MXCSR.UM X86.MXCSR.UM := by
  refine ⟨fun s t eq => ⟨_,rfl,?_⟩⟩
  change (Except.ok (t.MXCSR.extractLsb' 11 1), t) = (Except.ok (s.MXCSR.extractLsb' 11 1), t)
  rw [field eq 11 1 (by decide) (by decide)]

private theorem rc : ControlRuns agree X86.MXCSR.RC X86.MXCSR.RC := by
  refine ⟨fun s t eq => ⟨_,rfl,?_⟩⟩
  change (Except.ok (t.MXCSR.extractLsb' 13 2), t) = (Except.ok (s.MXCSR.extractLsb' 13 2), t)
  rw [field eq 13 2 (by decide) (by decide)]

private theorem daz : ControlRuns agree X86.MXCSR.DAZ X86.MXCSR.DAZ := by
  refine ⟨fun s t eq => ⟨_,rfl,?_⟩⟩
  change (Except.ok (t.MXCSR.extractLsb' 6 1), t) = (Except.ok (s.MXCSR.extractLsb' 6 1), t)
  rw [field eq 6 1 (by decide) (by decide)]

private theorem ftz : ControlRuns agree X86.MXCSR.FTZ X86.MXCSR.FTZ := by
  refine ⟨fun s t eq => ⟨_,rfl,?_⟩⟩
  change (Except.ok (t.MXCSR.extractLsb' 15 1), t) = (Except.ok (s.MXCSR.extractLsb' 15 1), t)
  rw [field eq 15 1 (by decide) (by decide)]

local macro "controls" : tactic => `(tactic|
  repeat' (first | reads_mxcsr_step | exact om | exact um | exact rc | exact daz | exact ftz))

private theorem arithRuns (w : Nat) (hw : w = 32 ∨ w = 64) (op : «FP::Arithmetic_Op_Type») (x y : BitVec w)
    (daz : Bool) (rm : Rounding_Mode) (ftz mu : Bool) :
    ControlRuns agree (FP.Arithmetic (N := w) op x y daz rm ftz mu) (FP.Arithmetic (N := w) op x y daz rm ftz mu) := by
  rcases hw with rfl | rfl <;> unfold FP.Arithmetic <;> controls

private theorem intRuns (w : Nat) (hw : w = 32 ∨ w = 64) (x : BitVec 32) (rm : Rounding_Mode) :
    ControlRuns agree (FP.From_Int (source_size := 32) x true w rm) (FP.From_Int (source_size := 32) x true w rm) := by
  rcases hw with rfl | rfl <;> unfold FP.From_Int <;> controls

private theorem sameRun {a : Type} {m : SpecM X86.Exception RamState a}
    (runs : ControlRuns agree m m) {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my) :
    mxRun m mx = mxRun m my := by
  obtain ⟨_,x,y⟩ := runs.same (mxState mx) (mxState my) h
  exact (congrArg Prod.fst x).trans (congrArg Prod.fst y).symm

theorem arithWidthControl {w : Nat} (hw : w = 32 ∨ w = 64) {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my)
    (op : «FP::Arithmetic_Op_Type») (x y : BitVec w) : fpArith w op mx x y = fpArith w op my x y := by
  unfold fpArith fpArithRun mxDaz mxFtz mxRc mxUm
  rw [field h 6 1 (by decide) (by decide),field h 15 1 (by decide) (by decide),
    field h 13 2 (by decide) (by decide),field h 11 1 (by decide) (by decide)]
  exact congrArg laneVal (sameRun (arithRuns w hw ..) h)

theorem intWidthControl {w : Nat} (hw : w = 32 ∨ w = 64) {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my) (x : BitVec 32) :
    fpFromInt 32 w mx x = fpFromInt 32 w my x := by
  unfold fpFromInt fpFromIntRun mxRc
  rw [field h 13 2 (by decide) (by decide)]
  exact congrArg laneVal (sameRun (intRuns w hw ..) h)

theorem arithControl {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my)
    (op : «FP::Arithmetic_Op_Type») (x y : BitVec 32) : fpArith 32 op mx x y = fpArith 32 op my x y :=
  arithWidthControl (Or.inl rfl) h op x y

theorem intControl {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my) (x : BitVec 32) :
    fpFromInt 32 32 mx x = fpFromInt 32 32 my x := intWidthControl (Or.inl rfl) h x

private theorem convertRuns (e r : Nat) (h : e = 32 ∧ r = 64 ∨ e = 64 ∧ r = 32)
    (x : BitVec e) (daz : Bool) (rm : Rounding_Mode) (ftz : Bool) :
    ControlRuns agree (FP.Convert (N := e) x r daz rm ftz) (FP.Convert (N := e) x r daz rm ftz) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold FP.Convert <;> controls

private theorem convertControl {e r : Nat} (hw : e = 32 ∧ r = 64 ∨ e = 64 ∧ r = 32)
    {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my) (x : BitVec e) (rm : Rounding_Mode) (ftz : Bool) :
    fpConvert e r rm ftz mx x = fpConvert e r rm ftz my x := by
  unfold fpConvert fpConvertRun mxDaz
  rw [field h 6 1 (by decide) (by decide)]
  exact congrArg laneVal (sameRun (convertRuns e r hw ..) h)

theorem widenControl {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my) (a : BitVec 128) (b : BitVec 32) :
    cvtss2sdSpec mx a b = cvtss2sdSpec my a b := by
  unfold cvtss2sdSpec cvtss2sdLane
  rw [convertControl (Or.inl ⟨rfl,rfl⟩) h]

theorem narrowControl {mx my : BitVec 32} (h : mxcsrControlBits mx = mxcsrControlBits my) (a : BitVec 128) (b : BitVec 64) :
    cvtsd2ssSpec mx a b = cvtsd2ssSpec my a b := by
  unfold cvtsd2ssSpec cvtsd2ssLane mxRc mxFtz
  rw [field h 13 2 (by decide) (by decide),field h 15 1 (by decide) (by decide),convertControl (Or.inr ⟨rfl,rfl⟩) h]

end ProvableZdr.Llama2c.Compute.Forward.Rope
