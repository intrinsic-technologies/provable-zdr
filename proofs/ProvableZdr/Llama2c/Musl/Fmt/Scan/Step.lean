import ProvableZdr.Llama2c.Musl.Fmt.Scan.Mem
import X86Proofs.Refine.Lemma.Norm

/-! # Running lifted blocks by `simp`

A block step is `rw [Thread.blockStep_enter lookup, Fn.f.bK_eval]` followed by
`scan_simp [facts]`: the register reads of a literal argument vector reduce,
guards and loads past stores are decided by the region lemmas of `Mem`, and the
transfer becomes the next thread. Runs are built goal-first: `ExecWithin.stepK`
and `ExecWithin.callK` leave the successor thread and the remaining bound as
ordinary metavariables that the step goal assigns. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

theorem value_get_mk (n : Nat) (x : BitVec n) : Value.get n ⟨n, x⟩ = x := by
  simp only [Value.get, BitVec.setWidth_eq]

macro "scan_simp " "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    value_get_mk]
  simp (config := { maxSteps := 4000000 }) (disch := scan_disch) only [$ts,*, add_sub_lit, add_add_lit, BitVec.reduceSub, BitVec.reduceAdd, BitVec.add_zero,
    image_code, ↓reduceIte, ↓reduceDIte, Refine.cmpSpec_CF, Refine.testFlags_ZF, Refine.testFlags_SF,
    cmpSpec_ZF, BitVec.reduceToNat, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, beq_iff_eq, BitVec.and_self,
    Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
    Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true,
    true_or, or_true, true_and, and_true, false_or, or_false, false_and, and_false, and_self, eq_self_iff_true,
    value_get_mk, BitVec.ofNat_eq_ofNat, BitVec.reduceHShiftRight, BitVec.reduceHShiftLeft,
    BitVec.reduceUShiftRight, BitVec.reduceAnd, BitVec.reduceOr,
    BitVec.reduceSetWidth, BitVec.reduceNeg, BitVec.reduceNot, BitVec.reduceXOr, BitVec.reduceMul,
    BitVec.reduceEq, BitVec.reduceBNe, BitVec.reduceBEq,
    Thread.transfer_jump_local, Thread.transfer_jump_fn, Thread.transfer_call_fn, Thread.transfer_returned,
    Thread.ret_nil, Option.map_some, Thread.Outcome.ofOption_some, Table.reduceGet?]))

theorem regCount : Reg.count = 55 := rfl

theorem select_getElem {n arity : Nat} (sc : CFG.Values Value n) (ops : Vector (Fin n) arity) (i : Nat)
    (h : i < arity) : (sc.select ops)[i] = sc[ops[i]] := by
  simp [CFG.Values.select]

theorem regmapArgs_getElem (ρ : RegMap) (n : Nat) [NeZero n] (i : Nat) (h : i < Reg.count) :
    (RegMap.args ρ n)[i] = Fin.ofNat n ((ρ.lookup i).getD i) := by
  simp [RegMap.args]

/-- Normalize a callee's precondition or postcondition: unfold the call's fields
and reduce reads of the literal argument vector. -/
macro "call_norm" : tactic => `(tactic| (
  try simp only [Call.Returnable, Call.Returns, Call.rsp, Call.ret, CalleeSavedKept, word]
  try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  try simp only [select_getElem, regmapArgs_getElem, List.lookup_cons, List.lookup_nil, Nat.reduceBEq,
    Bool.cond_true, Bool.cond_false, Option.getD_some, Option.getD_none, Fin.getElem_fin, Fin.val_ofNat,
    Nat.reduceMod, Vector.getElem_push, regCount, Nat.reduceAdd, Nat.reduceLT, Nat.lt_irrefl, ↓reduceDIte]
  try simp only [value_get_mk, add_add_lit, add_sub_lit, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceToNat,
    BitVec.add_zero, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, ↓reduceIte, decide_true,
    decide_false, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true]))

macro "call_norm" " at " h:Lean.Parser.Tactic.locationHyp : tactic => `(tactic| (
  try simp only [Call.Returnable, Call.Returns, Call.rsp, Call.ret, CalleeSavedKept, word] at $h
  try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at $h
  try simp only [select_getElem, regmapArgs_getElem, List.lookup_cons, List.lookup_nil, Nat.reduceBEq,
    Bool.cond_true, Bool.cond_false, Option.getD_some, Option.getD_none, Fin.getElem_fin, Fin.val_ofNat,
    Nat.reduceMod, Vector.getElem_push, regCount, Nat.reduceAdd, Nat.reduceLT, Nat.lt_irrefl, ↓reduceDIte] at $h
  try simp only [value_get_mk, add_add_lit, add_sub_lit, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceToNat,
    BitVec.add_zero, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, ↓reduceIte, decide_true,
    decide_false, Nat.reduceLT, BitVec.reduceBEq, Bool.false_eq_true] at $h))

/-- One block of a run. -/
theorem ExecWithin.stepK {F : Func KernelData} {f : Sym} {b : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {stack : List (Frame KernelData)} {u : Thread KernelData}
    {B : Nat} {o : CFG.Output Value KernelData Reg.count} (hF : image.func f = some F) (N : Nat)
    (h : (⟨f, b, 0, cur, stack⟩ : Thread KernelData).blockStep image = .next u)
    (hu : ExecWithin image B u o) (hN : (F.counts b).length ≤ N ∧ 1 ≤ N) :
    ExecWithin image (N + B) ⟨f, b, 0, cur, stack⟩ o :=
  ExecWithin.step hF hN.1 hN.2 h hu

/-- The last block of a run. -/
theorem ExecWithin.doneK {F : Func KernelData} {f : Sym} {b : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {o : CFG.Output Value KernelData Reg.count} (hF : image.func f = some F) (N : Nat)
    (h : (⟨f, b, 0, cur, []⟩ : Thread KernelData).blockStep image = .done o)
    (hN : (F.counts b).length ≤ N) : ExecWithin image N ⟨f, b, 0, cur, []⟩ o := by
  exact (ExecWithin.done hF h).mono (by show (F.counts b).length - 0 ≤ N; omega)

/-- A block ending in a call of `g`, whose contract gives `rest` its return. -/
theorem ExecWithin.callK {g : Sym} {S : FnSpec KernelData} {Bg : S.Ctx → Nat}
    (hg : SatisfiesWithin image g S Bg) {F : Func KernelData} {f : Sym} {b k : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {stack : List (Frame KernelData)} {guard : Option Value} (c : S.Ctx)
    {args : Regs} {m : KernelData} {B : Nat} {o : CFG.Output Value KernelData Reg.count}
    (hF : image.func f = some F) (N : Nat)
    (hstep : (⟨f, b, 0, cur, stack⟩ : Thread KernelData).blockStep image =
      .ofOption (Thread.enterFn image g args m (.call f k guard :: stack)))
    (hpre : S.pre c args m)
    (rest : ∀ o', S.post c o' → Frame.accepts guard o'.tag = true ∧
      ∃ t', Thread.enter image f k o'.values o'.store stack = some t' ∧ ExecWithin image B t' o)
    (hN : (F.counts b).length ≤ N ∧ 1 ≤ N) :
    ExecWithin image (N + (Bg c + 1) + B) ⟨f, b, 0, cur, stack⟩ o := by
  obtain ⟨o', post, resume⟩ := StepsLe.call hg hF hstep hpre
  obtain ⟨acc, t', ent, run⟩ := rest o' post
  have := (resume t' acc ent).exec run
  exact this.mono (by dsimp only; omega)

/-- A contract with a stronger postcondition. -/
theorem _root_.ProvableZdr.Llama2c.SatisfiesWithin.post_and {f : Sym} {S : FnSpec KernelData} {B : S.Ctx → Nat}
    (h : SatisfiesWithin image f S B) {P : S.Ctx → CFG.Output Value KernelData Reg.count → Prop}
    (extra : ∀ c args m t o, S.pre c args m → Thread.enterFn image f args m [] = some t →
      ExecWithin image (B c) t o → S.post c o → P c o) :
    SatisfiesWithin image f { S with post := fun c o => S.post c o ∧ P c o } B := by
  intro c args m pre
  obtain ⟨t, o, ent, run, post⟩ := h c args m pre
  exact ⟨t, o, ent, run, post, extra c args m t o pre ent run post⟩

end ProvableZdr.Llama2c.Musl.Fmt.Scan

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-! ## Runs that carry their postcondition

With calls, the final output depends on the callees' outputs, so the goal is
`∃ o, ExecWithin image B t o ∧ Q o` throughout. -/

abbrev Runs (B : Nat) (t : Thread KernelData) (Q : CFG.Output Value KernelData Reg.count → Prop) : Prop :=
  ∃ o, ExecWithin image B t o ∧ Q o

theorem Runs.mono {B B' : Nat} {t : Thread KernelData} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (h : Runs B t Q) (hB : B ≤ B') : Runs B' t Q := by
  obtain ⟨o, r, q⟩ := h; exact ⟨o, r.mono hB, q⟩

theorem Runs.stepK {F : Func KernelData} {f : Sym} {b : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {stack : List (Frame KernelData)} {u : Thread KernelData} {B : Nat}
    {Q : CFG.Output Value KernelData Reg.count → Prop} (hF : image.func f = some F) (N : Nat)
    (h : (⟨f, b, 0, cur, stack⟩ : Thread KernelData).blockStep image = .next u)
    (hu : Runs B u Q) (hN : (F.counts b).length ≤ N ∧ 1 ≤ N) : Runs (N + B) ⟨f, b, 0, cur, stack⟩ Q := by
  obtain ⟨o, r, q⟩ := hu; exact ⟨o, ExecWithin.stepK hF N h r hN, q⟩

theorem Runs.doneK {F : Func KernelData} {f : Sym} {b : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {o : CFG.Output Value KernelData Reg.count} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (hF : image.func f = some F) (N : Nat)
    (h : (⟨f, b, 0, cur, []⟩ : Thread KernelData).blockStep image = .done o) (q : Q o)
    (hN : (F.counts b).length ≤ N) : Runs N ⟨f, b, 0, cur, []⟩ Q :=
  ⟨o, ExecWithin.doneK hF N h hN, q⟩

theorem Runs.callK {g : Sym} {S : FnSpec KernelData} {Bg : S.Ctx → Nat}
    (hg : SatisfiesWithin image g S Bg) {F : Func KernelData} {f : Sym} {b k : Nat}
    {cur : CFG.Cursor (OpOn KernelData) Value KernelData Target Target.sig Reg.count}
    {stack : List (Frame KernelData)} {guard : Option Value} (c : S.Ctx)
    {args : Regs} {m : KernelData} {B : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (hF : image.func f = some F) (N : Nat)
    (hstep : (⟨f, b, 0, cur, stack⟩ : Thread KernelData).blockStep image =
      .ofOption (Thread.enterFn image g args m (.call f k guard :: stack)))
    (hpre : S.pre c args m)
    (rest : ∀ o', S.post c o' → Frame.accepts guard o'.tag = true ∧
      ∃ t', Thread.enter image f k o'.values o'.store stack = some t' ∧ Runs B t' Q)
    (hN : (F.counts b).length ≤ N ∧ 1 ≤ N) :
    Runs (N + (Bg c + 1) + B) ⟨f, b, 0, cur, stack⟩ Q := by
  obtain ⟨o', post, resume⟩ := StepsLe.call hg hF hstep hpre
  obtain ⟨acc, t', ent, o, run, q⟩ := rest o' post
  have := (resume t' acc ent).exec run
  exact ⟨o, this.mono (by dsimp only; omega), q⟩

/-- Close a contract from a run that carries the postcondition. -/
theorem within_of_runs {f : Sym} {B : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    {args : Regs} {m : KernelData} {t : Thread KernelData}
    (ent : Thread.enterFn image f args m [] = some t) (h : Runs B t Q) :
    ∃ t o, Thread.enterFn image f args m [] = some t ∧ ExecWithin image B t o ∧ Q o := by
  obtain ⟨o, r, q⟩ := h; exact ⟨t, o, ent, r, q⟩

theorem readOfSpace {m m' : KernelData} (hs : Memory.space m' = Memory.space m)
    {a : BitVec 64} {n : Nat} (r : Readable m a n) : Readable m' a n := ⟨r.1, Accessible.of_space' hs r.2⟩

theorem writeOfSpace {m m' : KernelData} (hs : Memory.space m' = Memory.space m)
    {a : BitVec 64} {n : Nat} (w : Writable code m a n) : Writable code m' a n :=
  ⟨w.1, Accessible.of_space' hs w.2.1, fun x hx => Apart.of_space' hs (w.2.2 x hx)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Scan
