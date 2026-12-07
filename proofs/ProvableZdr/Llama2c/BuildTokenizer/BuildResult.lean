import ProvableZdr.Llama2c.BuildTokenizer.Data
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Mallocng Musl.Stdio

abbrev Log := List (KernelState × Decision)
abbrev Out := CFG.Output Value KernelData Reg.count

inductive Point where
  | table | scores | «open» | header | first | score | length | alloc | piece | finish | close

/-- Assertions at machine cutpoints, indexed by the record number and all
    replies seen by this activation. Main supplies its additional return frame. -/
structure Plan where
  outer : Call
  env : HeapEnv
  session : Session
  phase : InputPhase
  tid : Tid
  limit : Nat
  holds : Point → Nat → Regs → KernelData → Log → Prop
  frame : Out → Log → Prop
  faultFrame : Tid → Thread KernelData → Log → Prop

def SafeLog (rs : Log) := ∀ r∈rs, replyRule r

/-- The returned tokenizer layout, including the lookup strings used by decode. -/
structure Object (m : KernelData) (object : BitVec 64) (t : Tables) : Prop where
  read : Readable m object 544
  vocab : memLoad m object 64=t.vocab
  scores : memLoad m (object+8) 64=t.scores
  sorted : memLoad m (object+16) 64=0
  count : memLoad m (object+24) 32=32000
  maximum : memLoad m (object+28) 32=27
  byte : ∀ x : UInt8, let p := object+BitVec.ofNat 64 (2*x.toNat)+32
    memLoad m p 8=x.toBitVec ∧ memLoad m (p+1) 8=0

def Returned (p : Plan) (o : Out) (rs : Log) : Prop :=
  p.outer.Returns o ∧ o.values[22].get 1=0 ∧ SafeLog rs ∧ p.frame o rs ∧
  ∃ t H, HeapInv p.env o.store H ∧ HeapSys o.store ∧ Records t H o.store 32000 ∧
    Object o.store (word p.outer.args 7) t ∧ StdioInv p.session (FileHeap.owns H) [] p.phase o.store

end ProvableZdr.Llama2c.BuildTokenizer.Build
