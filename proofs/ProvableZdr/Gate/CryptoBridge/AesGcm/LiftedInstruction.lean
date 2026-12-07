import ProvableZdr.Gate.CryptoBridge.AesGcm.ProtectedWrites
import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedRun
import AesGcm.Proofs.CFG.Lift.Lemma.Eval

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open _root_.AesGcm.Proofs.Machine.LIR

/-- An operation reached while evaluating a lifted block. Each preceding
operation has actually evaluated on its register arguments and RAM. -/
inductive AtOperation (code : CodeMap) : {k : Nat} → Op k → Values Value k → Ram →
    {n : Nat} → Block Op Label signature Reg.count n → Values Value n → Ram → Prop
  | head {n k} (op : Op k) (ix : Vector (Fin n) k) (tail : Block Op Label signature Reg.count (n+1))
      (vs : Values Value n) (mem : Ram) :
      AtOperation code op (vs.select ix) mem (.letOp op ix tail) vs mem
  | next {n k q} {op : Op k} {selected localMem} {hd : Op q} {ix : Vector (Fin n) q}
      {tail : Block Op Label signature Reg.count (n+1)} {vs current v nextMem}
      (step : hd.eval code (vs.select ix) current = some (v, nextMem))
      (rest : AtOperation code op selected localMem tail (vs.push v) nextMem) :
      AtOperation code op selected localMem (.letOp hd ix tail) vs current

theorem AtOperation.evaluates {code n k} {op : Op k} {vs mem} {block : Block Op Label signature Reg.count n}
    {start initial} (atOp : AtOperation code op vs mem block start initial)
    (ok : block.eval (dialect code) start initial ≠ .stuck) : ∃ v next, op.eval code vs mem = some (v, next) := by
  induction atOp with
  | head instruction ix tail regs store =>
    cases eq : instruction.eval code (regs.select ix) store with
    | none => exact False.elim (ok (by simp only [Block.eval, dialect, eq]))
    | some pair => exact ⟨pair.1, pair.2, rfl⟩
  | next step _ ih => exact ih (by simpa only [Block.eval, dialect, step] using ok)

theorem AtOperation.write_in_block {code n k} {op : Op k} {selected mem}
    {block : Block Op Label signature Reg.count n} {start initial}
    (atOp : AtOperation code op selected mem block start initial)
    {a} (hit : writesHere a op selected mem) : blockWrites code a block start initial := by
  induction atOp with
  | head => exact .inl hit
  | next step _ ih => exact .inr ⟨_, _, step, ih hit⟩

/-- The register map at a lifted instruction recovers the guard on the actual RAM
machine and the exact write list used by that machine from the executed SSA op. -/
theorem lifted_instruction [Bindings] {pc ib pre e reads flags cs} (spec : InstrSpec pc ib pre e reads flags cs)
    {ρ : RegMap} {n : Nat} {inputs : Vector (Fin n) (Reg.operands reads flags).length}
    (operands : operandsOk ρ (Reg.operands reads flags) inputs = true) {values : Values Value n} {r : RamState}
    (atPC : r.RIP = pc) (atRegs : At ρ values r) {code v mem}
    (exec : (Op.exec pc pre e (Reg.operands reads flags)).eval code (values.select inputs) r.external = some (v, mem)) :
    let liftedState := Op.state pc (Reg.operands reads flags) (values.select inputs) r.external
    pre r ∧ (e r).writes = (e liftedState).writes ∧ (e r).Avoids code ∧ WritesPresent (e r) r.external ∧
      mem = (applyWrites r (e r).writes).external := by
  intro liftedState
  have registerState := state_operands operands atRegs pc
  have observed := stateOf_obs_of_nonFlags pc (nonFlags_operands reads flags) r
  have liveFlags := flagsAgree_stateOf pc spec.params (fun _ h => mem_operands (R := reads) h) r
  have readsOnly := spec.reads r
  have writes : (e r).writes = (e liftedState).writes := by
    change _ = (e (Op.state pc _ (values.select inputs) r.external)).writes
    rw [registerState, readsOnly]
    exact spec.isLocal.writes _ _ observed liveFlags
  have flagsSet : (e r).flags.isSome = (e liftedState).flags.isSome := by
    change _ = (e (Op.state pc _ (values.select inputs) r.external)).flags.isSome
    rw [registerState, readsOnly]
    exact spec.isLocal.flagsSome _ _ observed liveFlags
  have components := Effect.components_eq writes flagsSet
  simp only [Op.eval] at exec
  split at exec
  · rename_i guard
    obtain ⟨raw, avoids, present⟩ := guard
    rw [registerState] at raw
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj exec)
    refine ⟨spec.pre r atPC raw, writes, ?_, ?_, ?_⟩
    · unfold Effect.Avoids; rw [components]; exact avoids
    · unfold WritesPresent; rw [components]; exact present
    · rw [writes]
      exact _root_.AesGcm.CFG.Lift.applyWrites_external_congr (Op.state_external _ _) _
  · contradiction

/-- At any reached operation of an actual wrapper run, the opcode guard
holds in its matching bare state. Its own write list is covered by the bound
for the enclosing lifted block. -/
theorem entry_instruction [Bindings] (w : Wrapper) {initial : RamState} (x : (Proof.Crypto.operation w).1)
    (image : (Proof.Crypto.operation w).2.image = .aesGcm) (valid : (Proof.Crypto.operation w).2.valid initial x)
    {s : lifted.State} (path : (program.sem (dialect _root_.AesGcm.Spec.Program.Extracted.programImage)).Reaches
      ⟨lifted.locationOf (entryLabel w) initial, []⟩ s)
    {pc ib pre e reads flags cs} (spec : InstrSpec pc ib pre e reads flags cs)
    {ρ : RegMap} {n : Nat} {ix : Vector (Fin n) (Reg.operands reads flags).length}
    (operands : operandsOk ρ (Reg.operands reads flags) ix = true) {values : Values Value n} {r : RamState}
    (rip : r.RIP = pc) (regs : At ρ values r)
    (cursor : AtOperation _root_.AesGcm.Spec.Program.Extracted.programImage
      (.exec pc pre e (Reg.operands reads flags)) (values.select ix) r.external
      (program.blocks s.location.label) s.location.arguments s.location.store) {inside : Nat → Prop}
    (bound : ∀ a, blockWrites _root_.AesGcm.Spec.Program.Extracted.programImage a
      (program.blocks s.location.label) s.location.arguments s.location.store → inside a.toNat) :
    pre r ∧ ∀ wr ∈ (e r).writes, ∀ a, wr.component.Covers a → inside a.toNat := by
  obtain ⟨_, run⟩ := lifted_run w x image valid
  obtain ⟨_, _, executed⟩ := cursor.evaluates (success_block (exec_suffix path run))
  obtain ⟨guard, writes, _⟩ := lifted_instruction spec operands rip regs executed
  exact ⟨guard, fun wr member a hit => bound a (cursor.write_in_block ⟨wr, writes ▸ member, hit⟩)⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
