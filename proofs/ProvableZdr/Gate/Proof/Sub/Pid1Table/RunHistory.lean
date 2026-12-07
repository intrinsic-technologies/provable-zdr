import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmArmFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmActivated
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunLedger
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsCloseProof
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WriteCallers
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import Lean

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser Pid1OpenSites

/-! The run proof `runFromArchive%` replays: restored from `Sub.Pid1Table.RunSource`, which prune 2b
deleted because the walk cannot see the elaborator's quoted reference to its root. -/
section
open LinuxUser.Machine Pid1FdSources

/-- The raw ioctl fd is the boot NSM descriptor, still held in the ledger. -/
theorem ioctl_issue_ledger (frame : Pid1FdsFrame) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4000f6) :
    ∃ g, pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat = some g ∧ g.target = .driver (.nsm 2) := by
  have reg := nsm_fd_at_issue_of_spill
    (nsm_spill_at_reload (NsmArm.fd_at_encoder frame Pid1Prov.outputSpill)) inv src on pc
  have bss : BssFdStepSrc := Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have slot : NsmAt0 (pid1FdLedger h) := nsm_at_ioctl frame
    ⟨fun ix sx sel ip => (sessionInit_block_slots frame ix sx sel (by rw [ip]; decide) (by rw [ip]; decide)).1,
      fun ix sx active => (activated_held frame bss ix sx active).1⟩ inv src on pc
  rw [reg]
  exact slot

/-- The ledger supplies the two descriptors when PID 1 executes a write or an ioctl. -/
theorem runIssueLedgerRowsFromSource (frame : Pid1FdsFrame) (heartbeat : HeartbeatWriteFromSource)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Pid1Cases.RunIssueLedgerRows h s where
  write := all_write_ledger_of_source frame (Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill)
    Pid1Prov.outputSpill library_state_two heartbeat inv src
  ioctl := ioctl_issue_ledger frame inv src

/-- The call-descriptor half of the machine invariant after a run edge. -/
theorem calls_step_run_of_source_facts (frame : Pid1FdsFrame) (heartbeat : HeartbeatWriteFromSource)
    {h s w u es inputs} (inv : Invariant installed h s w) (src : SourceFacts h s) (sites : SiteFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) : Pid1CallFds u :=
  Pid1Cases.calls_run_of_ledger_rows frame inv src sites (runIssueLedgerRowsFromSource frame heartbeat inv src) step

end

private theorem agreementAt (frame : ArchivedFrame) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) : Agrees (pid1FdLedger h) s :=
  frame.ledgerAgrees inv src.prefixMachine

section
open Lean Meta Elab Term

-- Several independently maintained descriptor proofs pass the frame down to agreesAt.
-- Retain their checked proof terms, substituting ledger agreement at that boundary.
private structure Slice where
  visited : NameSet := {}
  changed : NameSet := {}
  order : Array Name := #[]

-- Each call marks `n` visited before it recurses, so the walk is at most as deep as the
-- environment has constants, far below the default `fuel`. Running out of fuel is an error.
private def collect (env : Environment) (n : Name) (fuel : Nat := 100000000) :
    StateT Slice (Except String) Bool := do
  match fuel with
  | 0 => throw "collect: fuel exhausted"
  | fuel + 1 =>
    if (← get).visited.contains n then return (← get).changed.contains n
    unless `ProvableZdr.Gate.Proof |>.isPrefixOf (privateToUserName n) do return false
    modify fun s => {s with visited := s.visited.insert n}
    let some decl := env.find? n | return false
    let mut changed := false
    for dep in decl.getUsedConstantsAsSet do
      if ← collect env dep fuel then changed := true
    if changed then modify fun s => {s with changed := s.changed.insert n, order := s.order.push n}
    return changed

private def replaceUses (names : NameMap Expr) (term : Expr) : Expr :=
  term.replace fun
    | .const n _ => names.find? n
    | _ => none

-- Bind each specialized proof once, as a local let. The kernel checks the resulting
-- single proof, including the types and bodies of all these lets.
private def bindProofs (names : NameMap Expr) (root : Name) : List Name → MetaM Expr
  | [] => do
    let decl ← getConstInfo root
    let some body := decl.value? (allowOpaque := true) | throwError "no proof for {root}"
    return replaceUses names body
  | n :: rest => do
    let decl ← getConstInfo n
    unless decl.levelParams.isEmpty do throwError "unexpected universe parameters on {n}"
    let some body := decl.value? (allowOpaque := true) | throwError "no proof or definition for {n}"
    withLetDecl n (replaceUses names decl.type) (replaceUses names body) fun x => do
      let result ← bindProofs (names.insert n x) root rest
      mkLetFVars #[x] result (generalizeNondepLet := false)

local elab "runFromArchive%" : term => do
  let root := ``calls_step_run_of_source_facts
  let frame := ``Pid1FdsFrame
  let agrees := ``Pid1FdSources.agreesAt
  let seeds : NameSet := .ofList [frame, agrees]
  let (_, slice) ← match (collect (← getEnv) root).run { visited := seeds, changed := seeds } with
    | .ok result => pure result
    | .error err => throwError err
  unless slice.order.back? == some root do throwError "missing ledger agreement in run proof"
  let names : NameMap Expr := ({} : NameMap Expr).insert frame (mkConst ``ArchivedFrame)
  bindProofs (names.insert agrees (mkConst ``agreementAt)) root slice.order.pop.toList

/-- The run proof uses the archived machine states at each skipped reply or resume. -/
theorem calls_step_run_of_history_src (heartbeat : HeartbeatWriteFromSource)
    {h s w u es inputs} (inv : Invariant installed h s w) (src : SourceFacts h s) (sites : SiteFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) : Pid1CallFds u :=
  runFromArchive% archivedFrame heartbeat inv src sites step

end
end ProvableZdr.Gate.Proof.Sub.Pid1Table
