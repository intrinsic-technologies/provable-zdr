import ProvableZdr.Gate.Contracts.CallSetup.DirectTargets
import ProvableZdr.Gate.Contracts.CallSetup.PathInterior
import ProvableZdr.Gate.Contracts.CallSetup.ContinuationCut

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

/-- Candidate arrivals at an instruction in gate text. GateTransferCoverage
relates these path-independent cases to accepted steps and observed PID-1 PCs.
`next` is the fallthrough of the instruction before `target`: that instruction is
not a RET, whose landing is always a `continuation`. -/
inductive GateArrival (e : Edge) (target : BitVec 64) : Prop where
  | idle (quiet : parentInstruction e = none) (same : parentAt e.before target)
  | next (src : BitVec 64) (ran : parentInstruction e = some src) (before : parentAt e.before src)
      (adjacent : previousStart target.toNat = some src.toNat)
      (falls : Qemu.image.byte (0x23000 + (src.toNat - 0x400000)) ≠ 0xc3)
  | direct (low : 0x400000 ≤ e.before.RIP.toNat) (high : e.before.RIP.toNat < 0x407000)
      (encoded : relativeBranchAt e.before.RIP.toNat = some target)
  | repeated (site : target.toNat ∈ ReleasePC.repeatString)
  | indirect (linked : target.toNat ∈ indirectTargets)
  | continuation (saved : savedContinuation target.toNat = true)

/-- The path-independent step obligation for source states outside certified
crypto executions. Network and timer decisions are discharged separately. -/
def GateTransferCoverage : Prop := ∀ {h w} {e : Edge} {target : BitVec 64},
  Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
  ¬Control.LiveCrypto h e.before → (∀ id a, e.decision ≠ .network id a) →
  (∀ file answers, e.decision ≠ .trigger file answers) →
  0x400000 < target.toNat → target.toNat < 0x407000 → parentAt e.after target → GateArrival e target

/-- The control-flow obligation for one transition, once its source and
actual engine step have been identified. -/
def GateTransferAt (h : List Edge) (e : Edge) : Prop := ∀ {target : BitVec 64},
  ¬Control.LiveCrypto h e.before → (∀ id a, e.decision ≠ .network id a) →
  (∀ file answers, e.decision ≠ .trigger file answers) →
  0x400000 < target.toNat → target.toNat < 0x407000 → parentAt e.after target → GateArrival e target

/-- Every transition already executed in this history has been classified. -/
def PriorTransfers (h : List Edge) : Prop := ∀ {pre e post}, h = pre ++ e :: post → GateTransferAt pre e

/-- Classifications of the actual earlier edges suffice to recover a path.
This can be used while proving the next edge at the end of that history. -/
theorem PriorTransfers.noExceptional {h s w} (past : PriorTransfers h) (inv : Invariant installed h s w)
    {p : InstructionPath} (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    : ¬ ExceptionalIncoming h p := by
  rintro ⟨pre,⟨before,decision,after,events⟩,post,cursor,rfl,source,j,atTarget,bad⟩
  obtain ⟨lo,hi,previous,direct,indirect,saved,crypto⟩ := clear.atPC j
  have step := (last_segment inv.reached).1
  apply bad
  by_cases live : Control.LiveCrypto pre before
  · rcases live_gate_arrival live step atTarget (Nat.le_of_lt lo) hi with same | ⟨_,_,_,_,_,issued⟩
    · exact .inl same
    · exact (crypto _ issued.call rfl).elim
  by_cases network : ∃ id a, decision = .network id a
  · obtain ⟨id,a,rfl⟩ := network
    have same := congrArg Control.scrubContext
      (congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step))
    change Control.scrubContext after = Control.scrubContext before at same
    obtain ⟨ctx,found,pc⟩ := atTarget
    exact .inl ⟨rfl,ctx,same ▸ found,pc⟩
  by_cases timer : ∃ file answers, decision = .trigger file answers
  · obtain ⟨file,answers,rfl⟩ := timer
    rcases VM.engine_trigger_every P before file answers with rejected | ⟨_,_,_,_,_,_,_,actual,_⟩
    · rw [rejected] at step; contradiction
    · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans actual)
      exact .inl ⟨rfl,atTarget⟩
  have incoming := past (pre := pre) (post := post) rfl live (fun id a eq => network ⟨id,a,eq⟩)
    (fun file answers eq => timer ⟨file,answers,eq⟩) lo hi atTarget
  cases incoming with
  | idle quiet same => exact .inl ⟨quiet,same⟩
  | next src ran placed adjacent _ =>
    have eq := BitVec.toNat_inj.mp (Option.some.inj (adjacent.symm.trans previous))
    exact .inr ⟨eq ▸ ran,eq ▸ placed⟩
  | direct low high encoded =>
    exact Bool.noConfusion ((relative_branch_marked low high encoded (Nat.le_of_lt lo) hi).symm.trans direct)
  | repeated site => exact (single j site).elim
  | indirect listed => exact (indirect listed).elim
  | continuation stored => exact Bool.noConfusion (stored.symm.trans saved)

/-- A single reached transfer classification supplies the history for every
measured instruction path with the static predecessor and target exclusions. -/
theorem NoExceptionalIncoming.of_transfers {p : InstructionPath} (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val+1)).toNat ∉ ReleasePC.repeatString)
    (coverage : GateTransferCoverage) : NoExceptionalIncoming p := by
  intro h s w inv
  apply PriorTransfers.noExceptional (inv := inv) _ clear single
  intro pre e post split
  subst h
  obtain ⟨cursor,source⟩ := inv.prefix pre.length e (by simp)
  have earlier : Invariant installed pre e.before cursor := by simpa using source
  intro target
  exact coverage earlier (last_segment (e := e) inv.reached).1

/-- `PriorTransfers` of a history restricts to each of its prefixes. -/
theorem PriorTransfers.prefix {a b : List Edge} (past : PriorTransfers (a ++ b)) : PriorTransfers a :=
  fun {pre e post} cut => past (pre := pre) (e := e) (post := post ++ b) (by simp [cut])

/-- The global coverage classifies every edge of a reached history. -/
theorem GateTransferCoverage.prior (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) : PriorTransfers h := by
  intro pre e post split
  subst h
  obtain ⟨cursor,source⟩ := inv.prefix pre.length e (by simp)
  have earlier : Invariant installed pre e.before cursor := by simpa using source
  intro target
  exact coverage earlier (last_segment (e := e) inv.reached).1

end ProvableZdr.Gate.Proof.CallSetup
