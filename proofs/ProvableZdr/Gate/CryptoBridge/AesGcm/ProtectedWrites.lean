import AesGcm.Proofs.Machine.LIR.Program
import AesGcm.Proofs.CFG.Refine.Store
import AesGcm.Proofs.CFG.CFG.Simulation

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.CFG.Refine
open _root_.AesGcm.Proofs.Machine.LIR

/-- The lifted instruction guard forbids writing any byte marked in its code map.
Its value is irrelevant to that test. -/
def protect (code : CodeMap) (a : BitVec 64) : CodeMap := (a, 0) :: code

theorem writable_protect {code mem base len a} (h : Writable code mem base len)
    (apart : ∀ i < len, a ≠ base + BitVec.ofNat 64 i) : Writable (protect code a) mem base len := by
  refine ⟨h.readable, h.tables, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | member
  · exact apart
  · exact h.notCode x member

private theorem weaker_guard {code pre e s mem a} (h : Guard (protect code a) pre e s mem) :
    Guard code pre e s mem := ⟨h.1, fun x hx => h.2.1 x (.tail _ hx), h.2.2⟩

private theorem weaker_op {code a n} (op : Op n) {vs mem v next}
    (h : op.eval (protect code a) vs mem = some (v, next)) :
    op.eval code vs mem = some (v, next) := by
  cases op <;> try exact h
  case exec p pre e reads =>
    simp only [Op.eval] at h ⊢
    split at h
    · rename_i hg
      simpa [weaker_guard hg] using h
    · contradiction

private theorem weaker_block {code a n} (b : Block Op Label signature Reg.count n) {vs mem}
    (runs : b.eval (dialect (protect code a)) vs mem ≠ .stuck) :
    b.eval (dialect code) vs mem = b.eval (dialect (protect code a)) vs mem := by
  induction b generalizing mem with
  | terminate t => cases t <;> rfl
  | letOp op inputs tail ih =>
    cases ho : op.eval (protect code a) (vs.select inputs) mem with
    | none =>
      simp only [Block.eval, dialect, ho] at runs
      contradiction
    | some out =>
      obtain ⟨v, next⟩ := out
      have yes := weaker_op op ho
      simp only [Block.eval, dialect, ho, yes] at runs ⊢
      exact ih runs

/-- An instruction is recorded when its evaluated write list covers this byte,
regardless of the byte value subsequently stored. -/
def writesHere (a : BitVec 64) {n} : (op : Op n) → Values Value n → Ram → Prop
  | .exec pc _ e reads, vs, mem =>
    ∃ w ∈ (e (Op.state pc reads vs mem)).writes, w.component.Covers a
  | _, _, _ => False

def blockWrites (code : CodeMap) (a : BitVec 64) {n} :
    Block Op Label signature Reg.count n → Values Value n → Ram → Prop
  | .terminate _, _, _ => False
  | .letOp op inputs tail, vs, mem =>
    writesHere a op (vs.select inputs) mem ∨
      ∃ v next, op.eval code (vs.select inputs) mem = some (v, next) ∧
        blockWrites code a tail (vs.push v) next

private theorem avoids_here {code a n} (op : Op n) {vs mem v next}
    (h : op.eval (protect code a) vs mem = some (v, next)) : ¬ writesHere a op vs mem := by
  cases op <;> try exact id
  case exec pc pre e reads =>
    simp only [Op.eval] at h
    split at h
    · rename_i hg
      rintro ⟨w, chosen, hit⟩
      exact hg.2.1 (a,0) (.head _) w.component (Effect.mem_components.mpr (.inl ⟨w,chosen,rfl⟩)) hit
    · contradiction

private theorem avoids_block {code a n} (b : Block Op Label signature Reg.count n) {vs mem}
    (runs : b.eval (dialect (protect code a)) vs mem ≠ .stuck) : ¬ blockWrites code a b vs mem := by
  induction b generalizing mem with
  | terminate => exact id
  | letOp op inputs tail ih =>
    cases ho : op.eval (protect code a) (vs.select inputs) mem with
    | none =>
      simp only [Block.eval, dialect, ho] at runs
      contradiction
    | some out =>
      obtain ⟨v, next⟩ := out
      simp only [Block.eval, dialect, ho] at runs
      rintro (hit | ⟨w, m, plain, hit⟩)
      · exact avoids_here op ho hit
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (plain.symm.trans (weaker_op op ho)))
        exact ih runs hit

theorem success_block {code} {s : CFG.State Value Ram Label signature Reg.count} {out}
    (run : program.Exec (dialect code) s out) : program.runBlock (dialect code) s.location ≠ .stuck := by
  intro stuck
  have stop : program.step (dialect code) s = .stuck := by simp only [Program.step, stuck, Transfer.next]
  cases run with
  | done h => rw [stop] at h; contradiction
  | next h _ => rw [stop] at h; contradiction

private theorem suffix_protect {code a} {s t : CFG.State Value Ram Label signature Reg.count} {out}
    (prefixRun : (program.sem (dialect code)).Reaches s t)
    (run : program.Exec (dialect (protect code a)) s out) :
    program.Exec (dialect (protect code a)) t out := by
  induction prefixRun with
  | refl => exact run
  | @step s u t go _ ih =>
    apply ih
    have same := weaker_block (program.blocks s.location.label) (success_block run)
    have outcome : program.step (dialect code) s = program.step (dialect (protect code a)) s := by
      simp only [Program.step, Program.runBlock, same]
      rfl
    change program.step (dialect code) s = .next u at go
    rw [outcome] at go
    cases run with
    | done finished => rw [finished] at go; contradiction
    | next next rest => obtain rfl := Outcome.next.inj (go.symm.trans next); exact rest

/-- Instantiating the existing lifted contracts with each disjoint byte marked
as protected establishes the per-instruction write bound throughout the ordinary
execution, including every byte of a same-value store. -/
theorem writes_inside_of_protected_runs {code : CodeMap} {inside : Nat → Prop}
    {entry s : CFG.State Value Ram Label signature Reg.count}
    (protectedRuns : ∀ a : BitVec 64, ¬ inside a.toNat →
      ∃ out, program.Exec (dialect (protect code a)) entry out)
    (prefixRun : (program.sem (dialect code)).Reaches entry s) {a : BitVec 64}
    (store : blockWrites code a (program.blocks s.location.label) s.location.arguments s.location.store) :
    inside a.toNat := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨out, run⟩ := protectedRuns a outside
  exact avoids_block _ (success_block (suffix_protect prefixRun run)) store

end ProvableZdr.Gate.CryptoBridge.AesGcm
