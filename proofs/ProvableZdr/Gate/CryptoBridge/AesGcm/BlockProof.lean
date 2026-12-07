import ProvableZdr.Gate.CryptoBridge.AesGcm.Branch
import AesGcm.Proofs.CFG.Lift.Rules

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift

inductive CursorPhase where
  | start
  | instruction (effect : RamState → Effect) (components : List Component) (outputs : List (EffectPart × Nat))

/-- The primitive proof's instruction and remap witnesses, retained through
block splits. Its constructors follow Lift.Rules so each existing proof can
be replayed with the same operands, byte sequence, and branch targets. -/
inductive BlockProof [Bindings] (code : CodeMap) (P : Lifted) (blockCode : CodeMap) :
    {n : Nat} → RegMap → CursorPhase → Nat → BitVec 64 → List UInt8 → Block Op P.Label signature Reg.count n → Prop
  | ofInside {n : Nat} {ρ : RegMap} {e : RamState → Effect} {cs : List Component} {k : Nat}
      {p : BitVec 64} {bytes : List UInt8} {tail : Block Op P.Label signature Reg.count n}
      (h : BlockProof code P blockCode ρ (.instruction e cs []) k p bytes tail) (nonempty : bytes ≠ []) :
      BlockProof code P blockCode ρ .start (k + 1) p bytes tail
  | out {n : Nat} {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
      {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
      {outs : List (EffectPart × Nat)} {k : Nat} {bytes : List UInt8}
      (spec : InstrSpec p ib pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
      (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
      {args : Vector (Fin n) (o.reads R F).length} (hargs : operandsOk ρ (o.reads R F) args = true)
      {tail : Block Op P.Label signature Reg.count (n + 1)}
      (rest : BlockProof code P blockCode ρ (.instruction e cs (outs ++ [(o, n)])) k p bytes tail) :
      BlockProof code P blockCode ρ (.instruction e cs outs) k p bytes
        (.letOp (.out p e (o.reads R F) o) args tail)
  | fresh {n : Nat} {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
      {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
      {outs : List (EffectPart × Nat)} {k : Nat} {bytes : List UInt8}
      (spec : InstrSpec p ib pre e R F cs) (f : StatusFlag) (valid : EffectPart.Valid e cs (.flag f))
      (fresh : FlagFresh F e f)
      (hR : R.any Reg.isFlag = true) {args : Vector (Fin n) (Reg.operands R F).length}
      (hargs : operandsOk ρ (Reg.operands R F) args = true)
      {tail : Block Op P.Label signature Reg.count (n + 1)}
      (rest : BlockProof code P blockCode ρ (.instruction e cs (outs ++ [(.flag f, n)])) k p bytes tail) :
      BlockProof code P blockCode ρ (.instruction e cs outs) k p bytes
        (.letOp (.out p e (Reg.operands R F) (.flag f)) args tail)
  | exec {n : Nat} {ρ ρ' : RegMap} {p p' : BitVec 64} {ib bytes : List UInt8}
      {pre : RamState → Prop} {e : RamState → Effect} {R : List Reg} {F : List StatusFlag}
      {cs : List Component} {outs : List (EffectPart × Nat)} {k : Nat}
      (spec : InstrSpec p ib pre e R F cs)
      (hrip : ∀ s, pre s → (e s).rip = p') (next : bytes = [] ∨ p + BitVec.ofNat 64 ib.length = p')
      {args : Vector (Fin n) (Reg.operands R F).length}
      (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
      {tail : Block Op P.Label signature Reg.count (n + 1)}
      (rest : BlockProof code P blockCode ρ' .start k p' bytes tail) :
      BlockProof code P blockCode ρ (.instruction e cs outs) k p (ib ++ bytes)
        (.letOp (.exec p pre e (Reg.operands R F)) args tail)
  | ret {n : Nat} {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
      {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
      {outs : List (EffectPart × Nat)} {jt : Nat} (spec : InstrSpec p ib pre e R F cs)
      (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
      (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
      (hlive : maskLe P.retLive ρ'.mask = true) (hjt : jt < n + 1) :
      BlockProof code P blockCode ρ (.instruction e cs outs) 0 p ib
        (.letOp (.exec p pre e (Reg.operands R F)) args
          (.terminate (.ret (ρ'.args (n + 1)) (some ⟨jt, hjt⟩))))
  | br {n : Nat} {ρ : RegMap} {p : BitVec 64} {target : P.Label} [NeZero n]
      (haddr : P.address target = p) (hlive : maskLe (P.live target) ρ.mask = true) :
      BlockProof code P blockCode ρ .start 0 p [] (.terminate (.br ⟨target, ρ.args n⟩))
  | call {n : Nat} {ρ : RegMap} {p ret : BitVec 64} {callee cont : P.Label}
      (haddr : P.address callee = p) (hcont : P.address cont = ret)
      (hret : maskLe (P.live cont) P.retLive = true)
      (hlive : maskLe (P.live callee) ρ.mask = true) :
      BlockProof code P blockCode ρ .start 0 p []
        (.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨callee, ρ.args (n + 1)⟩
          { target := cont, kept := #v[], arity := rfl, guard := some (Fin.last n) })))
  | jmp {n : Nat} {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {len : Nat} {off : BitVec 64}
      [NeZero n]
      (step : StepEffect (σ := Ram) (fun s => s.RIP = p) (codeRange p ib) (fun _ => jmpEffect p len off))
      (nonempty : ib ≠ []) {target : P.Label} (haddr : P.address target = branchTarget p len off)
      (hlive : maskLe (P.live target) ρ.mask = true) (checked : CheckedBranch p ib .jump len off) :
      BlockProof code P blockCode ρ .start 1 p ib (.terminate (.br ⟨target, ρ.args n⟩))
  | jcc {n : Nat} {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {len : Nat} {cc : BitVec 4}
      {off : BitVec 64}
      (step : StepEffect (σ := Ram) (fun s => s.RIP = p ∧ (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
          (branchTarget p len off).toNat < 2^32)) (codeRange p ib) (jccEffect p len cc off))
      (nonempty : ib ≠ []) (hlow : (branchTarget p len off).toNat < 2^32)
      {cargs : Vector (Fin n) (condReads cc).length} (hc : operandsOk ρ (condReads cc) cargs = true)
      {taken fall : P.Label} (htaken : P.address taken = branchTarget p len off)
      (hfall : P.address fall = p + BitVec.ofNat 64 len)
      (htlive : maskLe (P.live taken) ρ.mask = true) (hflive : maskLe (P.live fall) ρ.mask = true)
      (checked : CheckedBranch p ib (.conditional cc) len off) :
      BlockProof code P blockCode ρ .start 1 p ib
        (.letOp (.pure (condOp cc)) cargs
          (.terminate (.condBr (Fin.last n) ⟨taken, ρ.args (n + 1)⟩ ⟨fall, ρ.args (n + 1)⟩)))
  | cut {n : Nat} {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} :
      BlockProof code P blockCode ρ .start 0 p ib (cutBlock p : Block Op P.Label signature Reg.count n)

abbrev CursorRest [Bindings] (code : CodeMap) (P : Lifted) (blockCode : CodeMap) {n : Nat}
    (ρ : RegMap) (k : Nat) (p : BitVec 64) (bytes : List UInt8) (tail : Block Op P.Label signature Reg.count n) :=
  BlockProof code P blockCode ρ .start k p bytes tail

abbrev CursorInside [Bindings] (code : CodeMap) (P : Lifted) (blockCode : CodeMap) {n : Nat}
    (ρ : RegMap) (e : RamState → Effect) (cs : List Component) (outs : List (EffectPart × Nat))
    (k : Nat) (p : BitVec 64) (bytes : List UInt8) (tail : Block Op P.Label signature Reg.count n) :=
  BlockProof code P blockCode ρ (.instruction e cs outs) k p bytes tail

section
variable [Bindings] {code : CodeMap} {P : Lifted} {blockCode : CodeMap} {n : Nat}

theorem CursorRest.ofInside {ρ : RegMap} {e : RamState → Effect} {cs : List Component} {k : Nat}
    {p : BitVec 64} {bytes : List UInt8} {tail : Block Op P.Label signature Reg.count n}
    (h : CursorInside code P blockCode ρ e cs [] k p bytes tail) (nonempty : bytes ≠ []) :
    CursorRest code P blockCode ρ (k + 1) p bytes tail :=
  BlockProof.ofInside h nonempty

theorem CursorInside.out {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} {k : Nat} {bytes : List UInt8}
    (spec : InstrSpec p ib pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    {args : Vector (Fin n) (o.reads R F).length} (hargs : operandsOk ρ (o.reads R F) args = true)
    {tail : Block Op P.Label signature Reg.count (n + 1)}
    (rest : CursorInside code P blockCode ρ e cs (outs ++ [(o, n)]) k p bytes tail) :
    CursorInside code P blockCode ρ e cs outs k p bytes
      (.letOp (.out p e (o.reads R F) o) args tail) :=
  BlockProof.out spec o valid hsets hargs rest

theorem CursorInside.fresh {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} {k : Nat} {bytes : List UInt8}
    (spec : InstrSpec p ib pre e R F cs) (f : StatusFlag) (valid : EffectPart.Valid e cs (.flag f))
    (fresh : FlagFresh F e f)
    (hR : R.any Reg.isFlag = true) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true)
    {tail : Block Op P.Label signature Reg.count (n + 1)}
    (rest : CursorInside code P blockCode ρ e cs (outs ++ [(.flag f, n)]) k p bytes tail) :
    CursorInside code P blockCode ρ e cs outs k p bytes
      (.letOp (.out p e (Reg.operands R F) (.flag f)) args tail) :=
  BlockProof.fresh spec f valid fresh hR hargs rest

theorem CursorInside.exec {ρ ρ' : RegMap} {p p' : BitVec 64} {ib bytes : List UInt8}
    {pre : RamState → Prop} {e : RamState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {k : Nat}
    (spec : InstrSpec p ib pre e R F cs)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : bytes = [] ∨ p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    {tail : Block Op P.Label signature Reg.count (n + 1)}
    (rest : CursorRest code P blockCode ρ' k p' bytes tail) :
    CursorInside code P blockCode ρ e cs outs k p (ib ++ bytes)
      (.letOp (.exec p pre e (Reg.operands R F)) args tail) :=
  BlockProof.exec spec hrip next hargs remap rest

theorem CursorInside.ret {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} {jt : Nat} (spec : InstrSpec p ib pre e R F cs)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hlive : maskLe P.retLive ρ'.mask = true) (hjt : jt < n + 1) :
    CursorInside code P blockCode ρ e cs outs 0 p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.ret (ρ'.args (n + 1)) (some ⟨jt, hjt⟩)))) :=
  BlockProof.ret spec htarget hargs remap hlive hjt

theorem CursorRest.br {ρ : RegMap} {p : BitVec 64} {target : P.Label} [NeZero n]
    (haddr : P.address target = p) (hlive : maskLe (P.live target) ρ.mask = true) :
    CursorRest code P blockCode ρ 0 p [] (.terminate (.br ⟨target, ρ.args n⟩)) :=
  BlockProof.br haddr hlive

theorem CursorRest.call {ρ : RegMap} {p ret : BitVec 64} {callee cont : P.Label}
    (haddr : P.address callee = p) (hcont : P.address cont = ret)
    (hret : maskLe (P.live cont) P.retLive = true)
    (hlive : maskLe (P.live callee) ρ.mask = true) :
    CursorRest code P blockCode ρ 0 p []
      (.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨callee, ρ.args (n + 1)⟩
        { target := cont, kept := #v[], arity := rfl, guard := some (Fin.last n) }))) :=
  BlockProof.call haddr hcont hret hlive

theorem CursorRest.jmp {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {len : Nat} {off : BitVec 64}
    [NeZero n]
    (step : StepEffect (σ := Ram) (fun s => s.RIP = p) (codeRange p ib) (fun _ => jmpEffect p len off))
    (nonempty : ib ≠ []) {target : P.Label} (haddr : P.address target = branchTarget p len off)
    (hlive : maskLe (P.live target) ρ.mask = true) (checked : CheckedBranch p ib .jump len off) :
    CursorRest code P blockCode ρ 1 p ib (.terminate (.br ⟨target, ρ.args n⟩)) :=
  BlockProof.jmp step nonempty haddr hlive checked

theorem CursorRest.jcc {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {len : Nat} {cc : BitVec 4}
    {off : BitVec 64}
    (step : StepEffect (σ := Ram) (fun s => s.RIP = p ∧ (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
        (branchTarget p len off).toNat < 2^32)) (codeRange p ib) (jccEffect p len cc off))
    (nonempty : ib ≠ []) (hlow : (branchTarget p len off).toNat < 2^32)
    {cargs : Vector (Fin n) (condReads cc).length} (hc : operandsOk ρ (condReads cc) cargs = true)
    {taken fall : P.Label} (htaken : P.address taken = branchTarget p len off)
    (hfall : P.address fall = p + BitVec.ofNat 64 len)
    (htlive : maskLe (P.live taken) ρ.mask = true) (hflive : maskLe (P.live fall) ρ.mask = true)
      (checked : CheckedBranch p ib (.conditional cc) len off) :
    CursorRest code P blockCode ρ 1 p ib
      (.letOp (.pure (condOp cc)) cargs
        (.terminate (.condBr (Fin.last n) ⟨taken, ρ.args (n + 1)⟩ ⟨fall, ρ.args (n + 1)⟩))) :=
  BlockProof.jcc step nonempty hlow hc htaken hfall htlive hflive checked

theorem CursorRest.cut {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} :
    CursorRest code P blockCode ρ 0 p ib (cutBlock p : Block Op P.Label signature Reg.count n) :=
  BlockProof.cut

end
end ProvableZdr.Gate.CryptoBridge.AesGcm
