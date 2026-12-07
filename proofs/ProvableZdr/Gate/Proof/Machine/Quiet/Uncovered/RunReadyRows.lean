import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.RunReadyModels

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Ready
open Spec Spec.Gate LinuxUser LinuxUserProofs Census CallSetup

private def Each {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ Each p xs

private theorem Each.get {α} {p : α → Prop} {xs : List α} (rows : Each p xs) {x} (mem : x ∈ xs) :
    p x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact rows.1
    · exact ih rows.2 later

private def Region := Each (fun p : BitVec 64 × StepKind => At p.1)

open Lean Elab Command in
/-- Assemble one conjunction per existing census region. Ordinary entries reference
the named instruction model at that PC. Control transfers use their encoding checks.
Lean checks every proof against the PC in the original region's list. -/
elab "check_ready_regions " result:ident : command => do
  let some regions ← liftTermElabM <| do
      Meta.getListLit? (← Meta.zetaReduce (← getConstInfo ``All.allRegions).value!)
    | throwError "expected a list of census regions"
  let mut proofs : Array Term := #[]
  let env ← getEnv
  for (region, entries) in regions.toList.zip All.allRegions do
    let name := region.constName!
    let mut cells : Array Term := #[]
    for (pc, kind) in entries do
      let hex := String.ofList (Nat.toDigits 16 pc.toNat)
      let row := name.getPrefix.str ("row" ++ hex)
      let num := Syntax.mkNumLit (toString pc.toNat)
      let proof ← match kind with
        | .sys => `(syscallAt $num (by decide))
        | .ord _ (.branch ..) => `(jump $num (by decide) (by decide) (by decide +kernel))
        | .ord (.callPush len) _ =>
          `(call $num $(Syntax.mkNumLit (toString len)) (by decide +kernel))
        | .ord _ .ret => `(ret $num (by decide) (by decide) (by decide +kernel) (by decide +kernel))
        | .ord _ (.rep _) => pure (mkIdent (.mkSimple ("rep" ++ hex)) : Term)
        | .ord _ (.switch j) =>
          let ctor := match j with
            | .mainOp => ``GateJumpTable.mainOp | .mainTag => ``GateJumpTable.mainTag
            | .mainPhase => ``GateJumpTable.mainPhase | .phase => ``GateJumpTable.phase
            | .panicFormat => ``GateJumpTable.panicFormat
          `(indexed $(mkIdent ctor))
        | _ =>
          let some info := env.find? row | throwError "missing instruction model {row}"
          if info.type.isConstOf ``FastEffectSite then `(fast $(mkIdent row))
          else `(effect $(mkIdent row))
      cells := cells.push proof
    cells := cells.push (← `(True.intro))
    let part := mkIdent (.mkSimple ("progress" ++ name.getPrefix.getString!))
    elabCommand (← `(private theorem $part : Region $(mkIdent name) := ⟨$cells,*⟩))
    proofs := proofs.push part
  proofs := proofs.push (← `(True.intro))
  elabCommand (← `(private theorem $result : Each Region All.allRegions := ⟨$proofs,*⟩))

set_option maxRecDepth 8192 in
check_ready_regions regions

/-- Every measured gate instruction supplies the architectural readiness at its selected successor. -/
theorem gate {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (gate : Control.GateInstruction s) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Post i u := by
  obtain ⟨loc, found, _⟩ := gate.location
  have reached : ReleasePC.reached s.RIP.toNat = true := by
    cases ok : ReleasePC.reached s.RIP.toNat with
    | true => rfl
    | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at found
  obtain ⟨kind, member, _⟩ := All.stepSpec_of_reached reached
  obtain ⟨region, listed, inside⟩ := List.mem_flatten.mp member
  exact (Each.get (Each.get regions listed : Region region) inside) h s m active rfl i

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Ready
