import ProvableZdr.Llama2c.Musl.Fmt.Print.DecimalOutput
import ProvableZdr.Llama2c.Musl.Fmt.Print.Writes

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 Stdio.Formats

structure OutputPlan where
  sign : Bytes
  payload : Bytes
  pad : Bool

def OutputPlan.precision (a : OutputPlan) := a.payload.length+a.pad.toNat
def OutputPlan.count (a : OutputPlan) := a.precision+a.sign.length
def OutputPlan.chunks (a : OutputPlan) : List Bytes :=
  [a.sign] ++ (if a.pad then [ascii "0"] else []) ++ [a.payload]

def stringOutput (bs : Bytes) : OutputPlan := ⟨[],bs,false⟩
def intOutput (x : BitVec 32) : OutputPlan := ⟨signData x,digitSpan x,zeroMagnitude x⟩

theorem stringOutputChunks (bs : Bytes) : []::(stringOutput bs).chunks=directiveWrites (.str bs) := rfl

theorem intOutputChunks (x : BitVec 32) :
    []::(intOutput x).chunks=directiveWrites (.int x.toInt) := by
  by_cases zero : x.toInt=0
  · simp only [intOutput,OutputPlan.chunks,signData,digitSpan,digits,zeroMagnitude,magnitude,zero]
    decide +kernel
  · have nz : x.toInt.natAbs≠0 := by simpa using zero
    simp only [intOutput,OutputPlan.chunks,signData,digitSpan,digits,zeroMagnitude,magnitude,directiveWrites,
      zero,nz,decide_false,↓reduceIte,Bool.false_eq_true,List.cons_append,List.nil_append]

theorem OutputPlan.length (a : OutputPlan) : a.chunks.flatten.length=a.count := by
  obtain ⟨pre,bs,pad⟩ := a
  have zero : (ascii "0").length=1 := by decide +kernel
  cases pad <;> simp [chunks,count,precision,zero] <;> omega

theorem paddingEmpty (x : BitVec 32) (on : (intOutput x).pad=true) : (intOutput x).payload=[] := by
  change decide (magnitude x=0)=true at on
  change digits (magnitude x)=[]
  simp [digits,of_decide_eq_true on]

end ProvableZdr.Llama2c.Musl.Fmt.Print
