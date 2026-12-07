import Crypto.Compat.Lift.Program
import X86Proofs.Lift.Lemma.Lockstep

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-- Arguments on an edge of a 53-register block. -/
def RegMap.args53 (ρ : RegMap) (n : Nat) [NeZero n] : Vector (Fin n) legacyRegCount :=
  ⟨((List.range legacyRegCount).map fun i => Fin.ofNat n ((ρ.lookup i).getD i)).toArray, by simp⟩

/-- The live registers initially occupy their own argument slots. -/
def entryMap53 (m : Nat) : RegMap :=
  (List.range legacyRegCount).filterMap fun i => if m.testBit i then some (i, i) else none

theorem RegMap.getElem_args53 (ρ : RegMap) (n : Nat) [NeZero n] (i : Nat) (hi : i < legacyRegCount) :
    (ρ.args53 n)[i] = Fin.ofNat n ((ρ.lookup i).getD i) := by
  simp [RegMap.args53]

/-- An edge's arguments (`RegMap.args53`) pass, at each position live in `m` that `ρ` knows, the
machine's register. -/
theorem At.args53 {ρ : RegMap} {n : Nat} [NeZero n] {regs : Values Value n} {t : RamState}
    (hat : At ρ regs t) {m : Nat} (h : maskLe m ρ.mask = true) :
    ∀ i (hi : i < legacyRegCount), Live m i → (regs.select (ρ.args53 n))[i] = (Reg.ofIndex i).read t := by
  intro i hi hlive
  obtain ⟨j, hj⟩ := RegMap.testBit_mask (maskLe_spec h i hlive)
  obtain ⟨j', hl⟩ := Option.isSome_iff_exists.mp
    (List.lookup_isSome_iff.mpr ⟨_, hj, BEq.rfl⟩ : (ρ.lookup i).isSome)
  obtain ⟨l₁, l₂, hρ, -⟩ := List.lookup_eq_some_iff.mp hl
  obtain ⟨hjn, hval⟩ := hat i j' (by rw [hρ]; exact List.mem_append_right _ List.mem_cons_self)
  simp only [Values.getElem_select, RegMap.getElem_args53 _ _ _ hi, hl, Option.getD_some]
  rw [← hval]
  exact congrArg (regs[·]) (Fin.ext (Nat.mod_eq_of_lt hjn) : Fin.ofNat n j' = ⟨j', hjn⟩)

theorem mem_entryMap53 {m i j : Nat} (h : (i, j) ∈ entryMap53 m) :
    j = i ∧ i < legacyRegCount ∧ Live m i := by
  simp only [entryMap53, List.mem_filterMap, List.mem_range] at h
  obtain ⟨k, hk, he⟩ := h
  split at he
  · cases he
    exact ⟨rfl, hk, by assumption⟩
  · cases he

/-- Agreement of a machine state with the destination or output of a lifted block. -/
def Reached (P : Lifted) (u : RamState) :
    Transfer Value Ram P.Label signature legacyRegCount → Prop
  | .jump next => u.RIP = P.address next.label ∧
      (∀ i (h : i < legacyRegCount), Live (P.live next.label) i →
        next.arguments[i] = (Reg.ofIndex i).read u) ∧ next.store = u.external
  | .call next fr => u.RIP = P.address next.label ∧
      (∀ i (h : i < legacyRegCount), Live (P.live next.label) i →
        next.arguments[i] = (Reg.ofIndex i).read u) ∧ next.store = u.external ∧ P.FrameOk fr
  | .returned o => o.tag = some ⟨64, u.RIP⟩ ∧
      (∀ i (h : i < legacyRegCount), Live P.retLive i → o.values[i] = (Reg.ofIndex i).read u) ∧
      o.store = u.external
  | .stuck => True

section Defs

variable [Bindings] (code : CodeMap) (P : Lifted) (blockCode : CodeMap) {n : Nat}

/-- A machine state `t` at the boundary `p` of a block whose code `blockCode` lies in the program's
`code`, with the values `regs` in scope related by `ρ`, the store `mem` its memory, and the code
left, `bytes` at `p`, part of the block's. -/
structure Start (ρ : RegMap) (p : BitVec 64) (bytes : List UInt8) (regs : Values Value n)
    (mem : Ram) (t : RamState) : Prop where
  rip : t.RIP = p
  related : At ρ regs t
  store : mem = t.external
  ready : ReadyToStep t
  sse : Prelude.SupportedSSE Bindings.processor t
  codeIn : CodeIn code t
  bytesIn : ∀ x ∈ codeRange p bytes, x ∈ blockCode
  blockIn : ∀ x ∈ blockCode, x ∈ code

/-- Where a run of `k` instructions from `t` ends: at `u`, in machine steps inside the block's
code (none if `k` is 0; a `rep` string instruction takes as many as it iterates), ready to step
with SSE supported and the code in memory, with what no instruction's effect writes as in `t`
(`fixedPart`: the segment registers, the control registers, …; every effect keeps it,
`AgreesExcept.rest`), where the rest of the block's transfer `tr` goes. -/
structure Finish (k : Nat) (tr : Transfer Value Ram P.Label signature legacyRegCount) (t u : RamState) :
    Prop where
  run : ∃ m, Runs blockCode m t u ∧ (k = 0 → m = 0)
  ready : ReadyToStep u
  sse : Prelude.SupportedSSE Bindings.processor u
  codeIn : CodeIn code u
  fixed : fixedPart u = fixedPart t
  reached : Reached P u tr

/-- The rest of a block from the boundary `p`: `k` instructions, their code `bytes` at `p`, and the
rest of the block `tail`, related at `p` by the register map `ρ`. -/
structure Rest (ρ : RegMap) (k : Nat) (p : BitVec 64) (bytes : List UInt8)
    (tail : Block Op P.Label signature legacyRegCount n) : Prop where
  nonempty : 0 < k → bytes ≠ []
  run : ∀ regs mem t, Start code blockCode ρ p bytes regs mem t →
    tail.eval (dialect code) regs mem ≠ .stuck →
      ∃ u, Finish code P blockCode k (tail.eval (dialect code) regs mem) t u

/-- The rest of a block inside the instruction at `p` with effect `e`, after the operations that
computed its outputs `outs`: the instruction and `k` more, their code `bytes` at `p`, and the rest
of the block `tail`. -/
structure RestInside (ρ : RegMap) (e : RamState → Effect) (cs : List Component)
    (outs : List (EffectPart × Nat)) (k : Nat) (p : BitVec 64) (bytes : List UInt8)
    (tail : Block Op P.Label signature legacyRegCount n) : Prop where
  run : ∀ regs mem t, Start code blockCode ρ p bytes regs mem t →
    (∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t) →
    tail.eval (dialect code) regs mem ≠ .stuck →
      ∃ u, Finish code P blockCode (k + 1) (tail.eval (dialect code) regs mem) t u

end Defs

section

variable [Bindings] {code : CodeMap} {n : Nat} {P : Lifted} {blockCode : CodeMap}

theorem RestInside.push {ρ : RegMap} {e : RamState → Effect} {cs : List Component}
    {outs : List (EffectPart × Nat)} {k : Nat} {p : BitVec 64} {bytes : List UInt8} {m : Nat}
    {op : Op m}
    {args : Vector (Fin n) m} {o : EffectPart} (valid : EffectPart.Valid e cs o)
    (hval : ∀ regs mem t, Start code blockCode ρ p bytes regs mem t →
      (dialect code).eval op (regs.select args) mem = some (o.value (e t) t, mem))
    {tail : Block Op P.Label signature legacyRegCount (n + 1)}
    (rest : RestInside code P blockCode ρ e cs (outs ++ [(o, n)]) k p bytes tail) :
    RestInside code P blockCode ρ e cs outs k p bytes (.letOp op args tail) where
  run regs mem t start houts hns := by
    have heval : (Block.letOp op args tail : Block Op P.Label signature legacyRegCount n).eval
        (dialect code) regs mem = tail.eval (dialect code) (regs.push (o.value (e t) t)) mem := by
      simp only [Block.eval, hval regs mem t start]
    rw [heval] at hns ⊢
    refine rest.run _ mem t ⟨start.rip, start.related.push _, start.store, start.ready,
      start.sse, start.codeIn, start.bytesIn, start.blockIn⟩ ?_ hns
    intro oj hoj
    rcases List.mem_append.mp hoj with hoj | hoj
    · obtain ⟨hv, hjn, hj⟩ := houts oj hoj
      exact ⟨hv, Nat.lt_succ_of_lt hjn, by rw [Vector.getElem_push_lt hjn]; exact hj⟩
    · obtain rfl := List.mem_singleton.mp hoj
      exact ⟨valid, Nat.lt_succ_self n, by simp⟩


end

end X86Proofs.Lift
