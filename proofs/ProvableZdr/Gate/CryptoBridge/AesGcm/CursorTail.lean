import ProvableZdr.Gate.CryptoBridge.AesGcm.BlockProof
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorValues

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open LinuxUser LinuxUserProofs

/-- An evaluated prefix of a lifted block. Both the locals and the partial
store at its tail come from the preceding evaluations. -/
inductive BlockSuffix (code : CodeMap) {m : Nat} (block : Block Op Label signature Reg.count m)
    (args : Values Value m) (store : Ram) :
    {n : Nat} → Block Op Label signature Reg.count n → Values Value n → Ram → Prop where
  | start : BlockSuffix code block args store block args store
  | next {n a} {head : Op a} {ix : Vector (Fin n) a} {tail : Block Op Label signature Reg.count (n+1)}
      {vs mem v nextMem} (prefixRun : BlockSuffix code block args store (.letOp head ix tail) vs mem)
      (eval : head.eval code (vs.select ix) mem = some (v,nextMem)) :
      BlockSuffix code block args store tail (vs.push v) nextMem

theorem BlockSuffix.eval {code m n} {block : Block Op Label signature Reg.count m} {args store}
    {tail : Block Op Label signature Reg.count n} {vs mem} (suffix : BlockSuffix code block args store tail vs mem) :
    block.eval (dialect code) args store = tail.eval (dialect code) vs mem := by
  induction suffix with
  | start => rfl
  | next _ val ih => simpa only [Block.eval, dialect_eval, val] using ih

theorem BlockSuffix.atOperation {code m n a} {block : Block Op Label signature Reg.count m} {args store}
    {tail : Block Op Label signature Reg.count n} {vs mem} (suffix : BlockSuffix code block args store tail vs mem)
    {op : Op a} {xs localMem} (atOp : AtOperation code op xs localMem tail vs mem) :
    AtOperation code op xs localMem block args store := by
  induction suffix with
  | start => exact atOp
  | next _ val ih => exact ih (.next val atOp)

def CursorOutputs (phase : CursorPhase) {n} (vs : Values Value n) (r : RamState) (k : KernelState) : Prop :=
  match phase with
  | .start => True
  | .instruction e cs outs => CommonOutputs e cs outs vs r k

/-- After interpreting a block's SSA outputs, the next operation either
executes a physical instruction or transfers to a lifted block or caller. -/
inductive CursorHead {n : Nat} : CursorPhase → Block Op Label signature Reg.count n → Prop
  | exec {e cs outs p pre eff reads ix tail} :
      CursorHead (.instruction e cs outs) (.letOp (.exec p pre eff reads) ix tail)
  | constant {v ix tail} : CursorHead .start (.letOp (.const v) ix tail)
  | condition {a} (f : Values Value a → Value) {ix tail} : CursorHead .start (.letOp (.pure f) ix tail)
  | terminate {term} : CursorHead .start (.terminate term)

/-- Normalize only the SSA operations preceding a hardware instruction.
The resulting indexed proof still records the machine PC, frozen bytes,
original block, partial store and selected machine register observations. -/
theorem BlockProof.normalize [Bindings] {code blockCode} {m} {block : Block Op Label signature Reg.count m}
    {args store n} {tail : Block Op Label signature Reg.count n} {ρ phase k pc bytes}
    (proof : BlockProof code lifted blockCode ρ phase k pc bytes tail) {vs mem r s}
    (suffix : BlockSuffix code block args store tail vs mem) (ok : block.eval (dialect code) args store ≠ .stuck)
    (regs : At ρ vs r) (flags : SameFlags (mappedFlag ρ) r s) (outs : CursorOutputs phase vs {r with external := mem} s) :
    ∃ (n' : Nat) (vs' : Values Value n') (tail' : Block Op Label signature Reg.count n') (phase' : CursorPhase) (k' : Nat),
      BlockSuffix code block args store tail' vs' mem ∧ At ρ vs' r ∧ CursorOutputs phase' vs' {r with external := mem} s ∧
      BlockProof code lifted blockCode ρ phase' k' pc bytes tail' ∧ CursorHead phase' tail' := by
  match proof with
  | .ofInside inner _ =>
    exact inner.normalize suffix ok regs flags (fun _ h => False.elim (List.not_mem_nil h))
  | .out spec o valid sets hargs rest =>
    obtain ⟨v, eval, more⟩ := cursor_out spec o valid sets hargs (at_external regs mem) flags outs code
    exact rest.normalize (suffix.next eval) ok (regs.push _) flags more
  | .fresh spec f valid newValue flagsRead hargs rest =>
    obtain ⟨v, eval, more⟩ := cursor_fresh spec f valid newValue flagsRead hargs (at_external regs mem) flags outs code
    exact rest.normalize (suffix.next eval) ok (regs.push _) flags more
  | .cut => exact False.elim (ok (suffix.eval.trans rfl))
  | .exec spec rip next ix remap rest =>
    exact ⟨_,_,_,_,_,suffix,regs,outs,.exec spec rip next ix remap rest,.exec⟩
  | .ret spec target args remap live hj =>
    exact ⟨_,_,_,_,_,suffix,regs,outs,.ret spec target args remap live hj,.exec⟩
  | @BlockProof.br _ _ _ _ _ _ _ _ nz addr live =>
    letI := nz
    exact ⟨_,_,_,_,_,suffix,regs,outs,.br addr live,.terminate⟩
  | .call addr cont retMask live => exact ⟨_,_,_,_,_,suffix,regs,outs,.call addr cont retMask live,.constant⟩
  | @BlockProof.jmp _ _ _ _ _ _ _ _ _ _ nz step bytes _ addr live checked =>
    letI := nz
    exact ⟨_,_,_,_,_,suffix,regs,outs,.jmp step bytes addr live checked,.terminate⟩
  | .jcc step bytes low hc tk fl tlive flive checked =>
    exact ⟨_,_,_,_,_,suffix,regs,outs,.jcc step bytes low hc tk fl tlive flive checked,.condition _⟩
termination_by structural proof

end ProvableZdr.Gate.CryptoBridge.AesGcm
