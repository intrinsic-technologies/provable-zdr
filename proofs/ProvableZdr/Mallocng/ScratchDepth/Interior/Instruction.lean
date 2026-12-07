import ProvableZdr.Mallocng.ScratchDepth.Interior.Boundary
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- SSA preserves every value in the incoming scope when an instruction
    appends its operations. This covers instructions with arbitrary memory effects. -/
theorem eval_prefix {Op : Nat → Type} {V M : Type} (dialect : Dialect Op V M) {n m : Nat}
    (ops : Ops Op n m) {vs : Values V n} {ws : Values V m} {k u : M}
    (ran : ops.eval dialect vs k = some (ws,u)) (i : Nat) (hi : i < n) :
    ∃ hm : i < m, ws[i] = vs[i] := by
  induction ops generalizing k with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    exact ⟨hi,rfl⟩
  | letOp op operands more ih =>
    simp only [Ops.eval] at ran
    split at ran
    · obtain ⟨hm, kept⟩ := ih ran (by omega)
      exact ⟨hm,kept.trans (Vector.getElem_push_lt hi)⟩
    · contradiction

/-- The SSA value computed by the instruction's first operation survives all
    its remaining operations, including the guarded write of a push. -/
theorem first_output {Op : Nat → Type} {V M : Type} (dialect : Dialect Op V M)
    {n m arity : Nat} {op : Op arity} {args : Vector (Fin n) arity}
    {tail : Ops Op (n+1) m} {v : Values V n} {w : Values V m} {k u : M}
    {val : V} {mid : M} (first : dialect.eval op (v.select args) k = some (val,mid))
    (ran : (Ops.letOp op args tail).eval dialect v k = some (w,u)) :
    ∃ hm : n < m, w[n] = val := by
  simp only [Ops.eval,first] at ran
  obtain ⟨hm,keep⟩ := eval_prefix dialect tail ran n (by omega)
  exact ⟨hm,keep.trans Vector.getElem_push_last⟩

/-- A pop can publish its loaded destination first and RSP second. Both
    are evaluated before the instruction's guarded execution. -/
theorem second_output {Op : Nat → Type} {V M : Type} (dialect : Dialect Op V M)
    {n m a b : Nat} {op : Op a} {args : Vector (Fin n) a}
    {next : Op b} {args' : Vector (Fin (n+1)) b} {tail : Ops Op (n+2) m}
    {v : Values V n} {w : Values V m} {k u : M}
    {val val' : V} {mid mid' : M}
    (first : dialect.eval op (v.select args) k = some (val,mid))
    (second : dialect.eval next (Values.select (v.push val) args') mid = some (val',mid'))
    (ran : (Ops.letOp op args (.letOp next args' tail)).eval dialect v k = some (w,u)) :
    ∃ hm : n + 1 < m, w[n+1] = val' := by
  simp only [Ops.eval,first,second] at ran
  obtain ⟨hm,keep⟩ := eval_prefix dialect tail ran (n+1) (by omega)
  exact ⟨hm,keep.trans Vector.getElem_push_last⟩

/-- When the allocator's source and successor maps both identify the same
    SSA slot as RSP, the actual machine register is preserved. -/
theorem same_slot {n m : Nat} {start finish : KernelState}
    {before : Values Value n} {after : Values Value m} {k u : KernelData}
    {src dst : RegMap} {i : Nat}
    (left : At src before start) (right : At dst after finish)
    (uses : (4,i) ∈ src) (keeps : (4,i) ∈ dst)
    (ops : Ops (OpOn KernelData) n m) {code : X86.UserProcess.CodeMap}
    (ran : ops.eval (dialect code) before k = some (after,u)) :
    rsp finish = rsp start := by
  obtain ⟨h₀, eq₀⟩ := left 4 i uses
  obtain ⟨h₁, eq₁⟩ := right 4 i keeps
  obtain ⟨_, keep⟩ := eval_prefix (dialect code) ops ran i h₀
  exact congrArg (Value.get 64) (eq₁.symm.trans (keep.trans eq₀))

/-- A real completed CALL cannot put its saved PC inside the image's code.
    Even recursive allocator calls can use this to retain a common stack floor. -/
theorem return_slot_outside_code {code : X86.UserProcess.CodeMap} {k : KernelData}
    {a : BitVec 64} (write : Writable code k a 8) {byte : UInt8} : (a,byte) ∉ code := by
  intro mem
  obtain ⟨mapping,found,perm⟩ := write.2.1 0 (by decide)
  obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions perm
  have located := Memory.location_of_mapping _ _ _ _ found backed
  have apart := write.2.2 (a,byte) mem 0 (by decide) 0 (by decide)
  simp only [Nat.add_zero,BitVec.add_zero] at located apart
  exact apart _ located located

/-- An allocator call whose frame descends by at most the protected interval
    cannot cross its upper address. Tail jumps leave the base unchanged. -/
theorem callee_floor {code : X86.UserProcess.CodeMap} {k : KernelData} {saved : BitVec 64} {base floor width : Nat}
    (parent : floor + width ≤ base) (depth : base ≤ saved.toNat + width)
    (covered : ∀ a : BitVec 64, floor ≤ a.toNat → a.toNat < floor + width → ∃ b, (a,b) ∈ code)
    (write : Writable code k saved 8) : floor + width ≤ saved.toNat := by
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨b, inCode⟩ := covered saved (by omega) lt
  exact return_slot_outside_code write inCode

end ProvableZdr.Mallocng.ScratchDepth.Interior
