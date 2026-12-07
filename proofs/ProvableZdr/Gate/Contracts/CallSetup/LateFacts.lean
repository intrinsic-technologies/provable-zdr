import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField

/-! # History-local facts for the late setup chains

The late setup chains (public key, ECDH) were stated with global premises
`∀ {h s w}, Invariant installed h s w → MachineInv s`, `GateTransferCoverage` and
`SwitchBounds`, which are projections of the history induction. They only read those premises
at the earlier sources of the history they walk. `PastFacts h` names what they read: the
classified edges of `h` and the machine invariant at the source of each of its edges. It
restricts to prefixes (`trunc`) and gives the switch bound and the protected-path arrivals at
the end of `h`. The induction step has it from its carried `SourceFacts`; the global forms from
`PastFacts.of_global`. -/

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census

/-- The classified edges of a history and the machine invariant at each of their sources
(`PastMachine`, under the name the late chains use). -/
abbrev PastFacts (h : List Edge) : Prop := PastMachine h

namespace PastFacts

theorem transfers {h} (q : PastFacts h) : PriorTransfers h := q.1

theorem trunc {a b : List Edge} (q : PastFacts (a ++ b)) : PastFacts a :=
  ⟨PriorTransfers.prefix q.1, fun x mem => q.2 x (List.mem_append_left b mem)⟩

theorem within {h pre rest : List Edge} (q : PastFacts h) (split : h = pre ++ rest) : PastFacts pre := by
  subst split
  exact q.trunc

/-- The machine invariant at the source of the last edge. -/
theorem last {h e} (q : PastFacts (h ++ [e])) : MachineInv e.before :=
  q.2 e (List.mem_append_right h (List.mem_singleton_self e))

theorem bound {h s w} (q : PastFacts h) (inv : Invariant installed h s w)
    (active : Control.selected s) : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count :=
  switch_bound_on q.1 q.2 inv active

theorem incoming {h s w} (q : PastFacts h) (inv : Invariant installed h s w)
    {p : InstructionPath} (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString) :
    ¬ ExceptionalIncoming h p :=
  PriorTransfers.noExceptional q.1 inv clear single

theorem caller {h s w} (q : PastFacts h) (inv : Invariant installed h s w)
    {b : BlockSpan} (member : b ∈ callBlocks) : ¬ ExceptionalIncoming h b.path :=
  q.incoming inv (crypto_caller_protected member) (crypto_caller_single member)

theorem rows {p : InstructionPath} {h s w} (q : PastFacts h)
    (bounds : ∀ j : Fin p.steps, let target := (p.pc (j.val+1)).toNat
      0x400000 ≤ target ∧ target < 0x407000 ∧ savedContinuation target = false)
    (rows : ∀ j : Fin p.steps, All.allEntries.all (pathRowCheck p j) = true)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h p :=
  noExceptional_of_rows q.1 q.2 bounds rows inv

/-- The global premises give the facts of every reached history. -/
theorem of_global (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) {h s w} (inv : Invariant installed h s w) : PastFacts h :=
  PastMachine.of_global rmi cover inv

end PastFacts

/-- A prefix-closed history predicate that carries `PastFacts`. The chain lemmas take their
site-specific premises as functions of `Q` at earlier states, so that a step of the history
induction instantiates `Q` with its archived source facts. -/
structure LateFacts (Q : List Edge → Prop) : Prop where
  trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a
  past : ∀ {h}, Q h → PastFacts h

namespace LateFacts
variable {Q : List Edge → Prop}

theorem within (L : LateFacts Q) {h pre rest : List Edge} (q : Q h) (split : h = pre ++ rest) : Q pre := by
  subst split
  exact L.trunc q

theorem cut (L : LateFacts Q) {h pre e post} (q : Q h) (split : h = pre ++ e :: post) : Q pre :=
  L.within q split

theorem bound (L : LateFacts Q) {h s w} (q : Q h) (inv : Invariant installed h s w)
    (active : Control.selected s) : ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count :=
  (L.past q).bound inv active

theorem pastFacts : LateFacts PastFacts := ⟨PastFacts.trunc, id⟩

end LateFacts

/-- `field_of_path_steps` on one history's classified edges. -/
theorem field_of_path_steps_on {b : InstructionPath} {h s w} (transfers : PriorTransfers h)
    (clear : ProtectedInterior b)
    (single : ∀ j : Fin b.steps, (b.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (start : Nat) (F : Nat → KernelState → Prop)
    (pcs : ∀ j : Fin b.steps, start ≤ j.val → ¬ ChildWindow (b.pc j.val).toNat ∧ b.pc (j.val+1) ≠ 0x400000)
    (idle : ∀ {j s u}, SameProcessView s u → F j s → F j u)
    (run : ∀ (j : Fin b.steps), start ≤ j.val → ∀ {h s w i u es}, Invariant installed h s w →
      Control.selected s → s.RIP = b.pc j.val → (start < j.val → F j.val s) →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ F (j.val+1) u)
    (inv : Invariant installed h s w) {k : Nat} (past : start < k) (bound : k ≤ b.steps)
    (atPC : parentAt s (b.pc k)) : Solo pid1 s ∧ F k s :=
  field_of_path_steps_when PriorTransfers (fun t => PriorTransfers.prefix t)
    (fun t prior => PriorTransfers.noExceptional t prior clear single) start F pcs idle
    (fun j le {_ _ _ _ _ _} _ => run j le) transfers inv past bound atPC

end ProvableZdr.Gate.Proof.CallSetup
