import Crypto.Compat.Lift.Lockstep
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple

/-!
# The lockstep rules

One rule per operation or end of a block (`Lift/Lockstep.lean` for the relations):

- `Rest.ofInside`: an instruction, from its first operation;
- `RestInside.out`: an `out` operation in front of the rest of an instruction; `RestInside.fresh`:
  one of a flag the instruction sets without reading the flags but its parameter's `F`, though its
  effect reads them;
- `RestInside.exec`: the instruction's `exec` operation, its run (one machine step, or a `rep`
  string instruction's loop), and `Rest` of the next boundary with the register map after the
  instruction, at the instruction's next RIP, which its precondition fixes for an indirect call or
  jump (`GoesTo`);
- `RestInside.ret`: an instruction (`ret`) ending the block with the IR's `ret`;
- `Rest.br`, `Rest.call`: a fall-through or a call ending the block;
- `Rest.jmp`, `Rest.jcc`: a jump or a conditional jump ending the block;
- `Rest.cut`: an instruction the generator does not lift ending the block (`legacyCutBlock`), stuck.

An edge passes `RegMap.args53` of the register map. The side conditions on registers are Boolean
checks on literals (`operandsOk`, `remapOk`, `maskLe`), closed by `rfl` where a rule is used; the
others (addresses, bounds) by `decide`.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

section Rules

variable [Bindings] {code : CodeMap} {P : Lifted} {blockCode : CodeMap} {n : Nat}

/-- An instruction, from its first operation: `RestInside` with no output computed yet. -/
theorem Rest.ofInside {ρ : RegMap} {e : RamState → Effect} {cs : List Component} {k : Nat}
    {p : BitVec 64} {bytes : List UInt8} {tail : Block Op P.Label signature legacyRegCount n}
    (h : RestInside code P blockCode ρ e cs [] k p bytes tail) (nonempty : bytes ≠ []) :
    Rest code P blockCode ρ (k + 1) p bytes tail where
  nonempty _ := nonempty
  run regs mem t start hns := h.run regs mem t start (fun _ h => absurd h List.not_mem_nil) hns

/-- An `out` operation in front of the rest of an instruction: output `o` of the instruction's
effect, from operands holding the registers it depends on. A flag output of an effect that reads no
flag asks that the effect set the flags. -/
theorem RestInside.out {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} {k : Nat} {bytes : List UInt8}
    (spec : InstrSpec p ib pre e R F cs) (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (hsets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    {args : Vector (Fin n) (o.reads R F).length} (hargs : operandsOk ρ (o.reads R F) args = true)
    {tail : Block Op P.Label signature legacyRegCount (n + 1)}
    (rest : RestInside code P blockCode ρ e cs (outs ++ [(o, n)]) k p bytes tail) :
    RestInside code P blockCode ρ e cs outs k p bytes
      (.letOp (.out p e (o.reads R F) o) args tail) :=
  RestInside.push valid (fun regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [Op.eval, state_operands hargs start.related p,
      EffectPart.value_congr spec.isLocal spec.reads spec.closed spec.params o hsets t]) rest

/-- An `out` operation of a flag that an instruction reading the flags sets without reading them
but its parameter's `F` (`FlagFresh`: a shift's or rotate's by a nonzero count, `inc`'s ZF, ADC's
from its carry-in), from operands holding the registers it reads but the flags, and `F`, so that
the other flags before it need not be known. -/
theorem RestInside.fresh {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} {k : Nat} {bytes : List UInt8}
    (spec : InstrSpec p ib pre e R F cs) (f : StatusFlag) (valid : EffectPart.Valid e cs (.flag f))
    (fresh : FlagFresh F e f)
    (hR : R.any Reg.isFlag = true) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true)
    {tail : Block Op P.Label signature legacyRegCount (n + 1)}
    (rest : RestInside code P blockCode ρ e cs (outs ++ [(.flag f, n)]) k p bytes tail) :
    RestInside code P blockCode ρ e cs outs k p bytes
      (.letOp (.out p e (Reg.operands R F) (.flag f)) args tail) :=
  RestInside.push valid (fun regs mem t start => by
    rw [dialect_eval, start.store]
    simp only [Op.eval, state_operands hargs start.related p,
      EffectPart.value_fresh spec.reads spec.closed spec.params hR fresh t]) rest

/-- An instruction's `exec` operation, its run, and the rest of the block from the next boundary,
with the register map after the instruction. The next boundary is the instruction's next RIP `p'`
(its end, or a call's or a jump's target, which an indirect one's precondition fixes, `GoesTo`), or
the block ends there (a `call` goes on to its target). -/
theorem RestInside.exec {ρ ρ' : RegMap} {p p' : BitVec 64} {ib bytes : List UInt8}
    {pre : RamState → Prop} {e : RamState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {outs : List (EffectPart × Nat)} {k : Nat}
    (spec : InstrSpec p ib pre e R F cs)
    (hrip : ∀ s, pre s → (e s).rip = p') (next : bytes = [] ∨ p + BitVec.ofNat 64 ib.length = p')
    {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    {tail : Block Op P.Label signature legacyRegCount (n + 1)}
    (rest : Rest code P blockCode ρ' k p' bytes tail) :
    RestInside code P blockCode ρ e cs outs k p (ib ++ bytes)
      (.letOp (.exec p pre e (Reg.operands R F)) args tail) where
  run regs mem t start houts hns := by
    have hcodes := start.bytesIn
    rw [codeRange_append] at hcodes
    have hib : ∀ x ∈ codeRange p ib, x ∈ blockCode :=
      fun x hx => hcodes x (List.mem_append_left _ hx)
    have hbytes : ∀ x ∈ codeRange p' bytes, x ∈ blockCode := by
      rcases next with rfl | next
      · intro x hx; simp [codeRange_nil] at hx
      · rw [next] at hcodes
        exact fun x hx => hcodes x (List.mem_append_right _ hx)
    cases hex : (Op.exec p pre e (Reg.operands R F)).eval code (regs.select args) mem with
    | none =>
      exact absurd (by simp only [Block.eval, dialect_eval, hex]) hns
    | some vm =>
      obtain ⟨v, mem'⟩ := vm
      have heval : (Block.letOp (.exec p pre e (Reg.operands R F)) args tail :
          Block Op P.Label signature legacyRegCount n).eval (dialect code) regs mem =
          tail.eval (dialect code) (regs.push v) mem' := by
        simp only [Block.eval, dialect_eval, hex]
      rw [heval] at hns ⊢
      rw [start.store] at hex
      obtain ⟨hpre, m, t', hrun, hready', hholds, hmem, hsse', hcode', hat'⟩ :=
        exec_run spec hargs (remapOk_spec remap) start.rip start.related start.ready start.sse
          start.codeIn (fun x hx => start.blockIn x (hib x hx)) houts hex
      have hrip' : t'.RIP = p' := hholds.rip.trans (hrip t hpre)
      obtain ⟨u, fin⟩ := rest.run _ mem' t' ⟨hrip', hat', hmem, hready', hsse', hcode', hbytes,
        start.blockIn⟩ hns
      obtain ⟨m', hrun', hk⟩ := fin.run
      refine ⟨u, ⟨(m + 1) + m', (hrun.mono fun x hx => hib x (onlyAt_sub x hx)).trans (fun _ hm' => ?_) hrun',
        fun h => absurd h (Nat.succ_ne_zero k)⟩, fin.ready, fin.sse, fin.codeIn,
        fin.fixed.trans hholds.agrees.rest, fin.reached⟩
      have hk' : 0 < k := Nat.pos_of_ne_zero fun h => hm' (hk h)
      rw [hrip']
      exact (codeAt_codeRange (List.length_pos_iff.mpr (rest.nonempty hk'))).mono hbytes

/-- An instruction ending the block with a return (`ret`): its `exec` operation, its step, and the
block's `ret`, tagged with the instruction's next RIP (an output) and returning the registers, every
register live at a return known. -/
theorem RestInside.ret {ρ ρ' : RegMap} {p : BitVec 64} {ib : List UInt8} {pre : RamState → Prop}
    {e : RamState → Effect} {R : List Reg} {F : List StatusFlag} {cs : List Component}
    {outs : List (EffectPart × Nat)} {jt : Nat} (spec : InstrSpec p ib pre e R F cs)
    (htarget : (EffectPart.target, jt) ∈ outs) {args : Vector (Fin n) (Reg.operands R F).length}
    (hargs : operandsOk ρ (Reg.operands R F) args = true) (remap : remapOk ρ outs cs ρ' = true)
    (hlive : maskLe P.retLive ρ'.mask = true) (hjt : jt < n + 1) :
    RestInside code P blockCode ρ e cs outs 0 p ib
      (.letOp (.exec p pre e (Reg.operands R F)) args
        (.terminate (.ret (ρ'.args53 (n + 1)) (some ⟨jt, hjt⟩)))) where
  run regs mem t start houts hns := by
    have hib : ∀ x ∈ codeRange p ib, x ∈ code := fun x hx => start.blockIn x (start.bytesIn x hx)
    cases hex : (Op.exec p pre e (Reg.operands R F)).eval code (regs.select args) mem with
    | none =>
      exact absurd (by simp only [Block.eval, dialect_eval, hex]) hns
    | some vm =>
      obtain ⟨v, mem'⟩ := vm
      have heval : (Block.letOp (.exec p pre e (Reg.operands R F)) args
          (.terminate (.ret (ρ'.args53 (n + 1)) (some ⟨jt, hjt⟩))) :
            Block Op P.Label signature legacyRegCount n).eval (dialect code) regs mem =
          .returned ⟨Values.select (regs.push v) (ρ'.args53 (n + 1)), some (regs.push v)[jt],
            mem'⟩ := by
        simp only [Block.eval, dialect_eval, hex]
        rfl
      rw [heval]
      rw [start.store] at hex
      obtain ⟨-, m, t', hrun, hready', hholds, hmem, hsse', hcode', hat'⟩ :=
        exec_run spec hargs (remapOk_spec remap) start.rip start.related start.ready start.sse
          start.codeIn hib houts hex
      obtain ⟨-, hjn, hj⟩ := houts _ htarget
      refine ⟨t', ⟨m + 1, hrun.mono (fun x hx => start.bytesIn x (onlyAt_sub x hx)), fun h => absurd h (Nat.succ_ne_zero 0)⟩, hready',
        hsse', hcode', hholds.agrees.rest, ?_, hat'.args53 hlive, hmem⟩
      simp only [Vector.getElem_push_lt hjn, hj, EffectPart.value, hholds.rip]

/-- A fall-through into the next label ends the block: its arguments are the registers, every
register live there known. -/
theorem Rest.br {ρ : RegMap} {p : BitVec 64} {target : P.Label} [NeZero n]
    (haddr : P.address target = p) (hlive : maskLe (P.live target) ρ.mask = true) :
    Rest code P blockCode ρ 0 p [] (.terminate (.br ⟨target, ρ.args53 n⟩)) where
  nonempty h := absurd h (Nat.lt_irrefl 0)
  run _ _ t start _ :=
    ⟨t, ⟨0, .refl t, fun _ => rfl⟩, start.ready, start.sse, start.codeIn, rfl,
      start.rip.trans haddr.symm, start.related.args53 hlive, start.store⟩

/-- A call ends the block (after the call instruction, at the callee's entry): the return address
as a constant, and the IR's `call`, guarded by it, of the callee with the registers, resuming at the
continuation at that address, whose live registers a return fixes. -/
theorem Rest.call {ρ : RegMap} {p ret : BitVec 64} {callee cont : P.Label}
    (haddr : P.address callee = p) (hcont : P.address cont = ret)
    (hret : maskLe (P.live cont) P.retLive = true)
    (hlive : maskLe (P.live callee) ρ.mask = true) :
    Rest code P blockCode ρ 0 p []
      (.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨callee, ρ.args53 (n + 1)⟩
        { target := cont, kept := #v[], arity := rfl, guard := some (Fin.last n) }))) where
  nonempty h := absurd h (Nat.lt_irrefl 0)
  run regs mem t start _ := by
    have heval : (Block.letOp (.const ⟨64, ret⟩) #v[] (.terminate (.call ⟨callee, ρ.args53 (n + 1)⟩
        { target := cont, kept := #v[], arity := rfl, guard := some (Fin.last n) }) :
          Block Op P.Label signature legacyRegCount (n + 1))).eval (dialect code) regs mem =
        .call ⟨callee, Values.select (regs.push ⟨64, ret⟩) (ρ.args53 (n + 1)), mem⟩
          ⟨cont, Values.select (regs.push ⟨64, ret⟩) #v[], rfl,
            some (regs.push ⟨64, ret⟩)[n]⟩ := rfl
    rw [heval]
    refine ⟨t, ⟨0, .refl t, fun _ => rfl⟩, start.ready, start.sse, start.codeIn, rfl,
      start.rip.trans haddr.symm, (start.related.push _).args53 hlive, start.store, rfl, ?_,
      fun i _ => maskLe_spec hret i⟩
    simp only [Vector.getElem_push_eq, hcont]

/-- A `jmp` ends the block: its step, and the target label with the registers. -/
theorem Rest.jmp {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {len : Nat} {off : BitVec 64}
    [NeZero n]
    (step : StepEffect (σ := Ram) (fun s => s.RIP = p) (codeRange p ib) (fun _ => jmpEffect p len off))
    (nonempty : ib ≠ []) {target : P.Label} (haddr : P.address target = branchTarget p len off)
    (hlive : maskLe (P.live target) ρ.mask = true) :
    Rest code P blockCode ρ 1 p ib (.terminate (.br ⟨target, ρ.args53 n⟩)) where
  nonempty _ := nonempty
  run regs mem t start _ := by
    have hib : ∀ x ∈ codeRange p ib, x ∈ code := fun x hx => start.blockIn x (start.bytesIn x hx)
    obtain ⟨t', hstep, hready', hholds⟩ := step t start.ready (start.codeIn.mono hib) start.rip
    have hnomem : ∀ c ∈ (jmpEffect p len off).components, ∀ x, ¬ c.Covers x := by
      simp [Component.Covers]
    refine ⟨t', ⟨1, Runs.single hstep, id⟩, hready',
      SupportedSSE.of_agreesExcept hholds.agrees start.sse, hholds.agrees.codeIn hnomem start.codeIn,
      hholds.agrees.rest, hholds.rip.trans haddr.symm, fun i hi hl => ?_, ?_⟩
    · exact (start.related.args53 hlive i hi hl).trans
        (Reg.read_of_agreesExcept hholds.agrees (by simp [Reg.component_ne_rip])).symm
    · show mem = _
      rw [start.store, hholds.agrees.external hnomem]

/-- A `jcc` ends the block: the condition of the flags it reads, its step, and the taken or the
fall-through label with the registers. -/
theorem Rest.jcc {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} {len : Nat} {cc : BitVec 4}
    {off : BitVec 64}
    (step : StepEffect (σ := Ram) (fun s => s.RIP = p ∧ (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true →
        (branchTarget p len off).toNat < 2^32)) (codeRange p ib) (jccEffect p len cc off))
    (nonempty : ib ≠ []) (hlow : (branchTarget p len off).toNat < 2^32)
    {cargs : Vector (Fin n) (condReads cc).length} (hc : operandsOk ρ (condReads cc) cargs = true)
    {taken fall : P.Label} (htaken : P.address taken = branchTarget p len off)
    (hfall : P.address fall = p + BitVec.ofNat 64 len)
    (htlive : maskLe (P.live taken) ρ.mask = true) (hflive : maskLe (P.live fall) ρ.mask = true) :
    Rest code P blockCode ρ 1 p ib
      (.letOp (.pure (condOp cc)) cargs
        (.terminate (.condBr (Fin.last n) ⟨taken, ρ.args53 (n + 1)⟩ ⟨fall, ρ.args53 (n + 1)⟩))) where
  nonempty _ := nonempty
  run regs mem t start _ := by
    have hib : ∀ x ∈ codeRange p ib, x ∈ code := fun x hx => start.blockIn x (start.bytesIn x hx)
    obtain ⟨t', hstep, hready', hholds⟩ :=
      step t start.ready (start.codeIn.mono hib) ⟨start.rip, fun _ => hlow⟩
    have hcond := condOp_operands hc start.related
    have hnomem : ∀ c ∈ (jccEffect p len cc off t).components, ∀ x, ¬ c.Covers x := by
      simp [jccEffect, Component.Covers]
    have hat := start.related.push (condOp cc (regs.select cargs))
    have hkeep : ∀ i, (Reg.ofIndex i).read t = (Reg.ofIndex i).read t' := fun i =>
      (Reg.read_of_agreesExcept hholds.agrees (by simp [jccEffect, Reg.component_ne_rip])).symm
    have htruth : (dialect (σ := Ram) code).truth (regs.push (condOp cc (regs.select cargs)))[Fin.last n] =
        condHolds cc (StatusFlags.ofRFLAGS t.RFLAGS) := by
      show Value.truth _ = _
      rw [show (regs.push (condOp cc (regs.select cargs)))[Fin.last n] =
        condOp cc (regs.select cargs) from Vector.getElem_push_eq]
      exact hcond
    have heval : (Block.letOp (.pure (condOp cc)) cargs
        (.terminate (.condBr (Fin.last n) ⟨taken, ρ.args53 (n + 1)⟩ ⟨fall, ρ.args53 (n + 1)⟩)) :
          Block Op P.Label signature legacyRegCount n).eval (dialect code) regs mem =
        if (dialect (σ := Ram) code).truth (regs.push (condOp cc (regs.select cargs)))[Fin.last n] then
          .jump ⟨taken, Values.select (regs.push (condOp cc (regs.select cargs)))
            (ρ.args53 (n + 1)), mem⟩
        else
          .jump ⟨fall, Values.select (regs.push (condOp cc (regs.select cargs)))
            (ρ.args53 (n + 1)), mem⟩ :=
      rfl
    rw [htruth] at heval
    rw [heval]
    have hmem : mem = t'.external := by rw [start.store, hholds.agrees.external hnomem]
    have hrip := hholds.rip
    simp only [jccEffect, branchEffect] at hrip
    refine ⟨t', ⟨1, Runs.single hstep, id⟩, hready',
      SupportedSSE.of_agreesExcept hholds.agrees start.sse, hholds.agrees.codeIn hnomem start.codeIn,
      hholds.agrees.rest, ?_⟩
    split
    · rename_i hc'
      simp only [hc', ↓reduceIte] at hrip
      exact ⟨hrip.trans htaken.symm, fun i hi hl => (hat.args53 htlive i hi hl).trans (hkeep i),
        hmem⟩
    · rename_i hc'
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at hrip
      exact ⟨hrip.trans hfall.symm, fun i hi hl => (hat.args53 hflive i hi hl).trans (hkeep i),
        hmem⟩

/-- An instruction the generator does not lift ends the block: stuck, so it asks nothing. Its
bytes `ib` count as the block's, so that every block has code at its label's address. -/
theorem Rest.cut {ρ : RegMap} {p : BitVec 64} {ib : List UInt8} :
    Rest code P blockCode ρ 0 p ib (legacyCutBlock p : Block Op P.Label signature legacyRegCount n) where
  nonempty h := absurd h (Nat.lt_irrefl 0)
  run _ _ _ _ hns := absurd rfl hns

end Rules

end X86Proofs.Lift
