import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineRegisterByte
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineControlMap1
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineSystemStep
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFarStep

namespace ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
open X86 X86.Helpers X86.Runtime X86.Machine X86Proofs
open LinuxUser LinuxUser.Machine LinuxUserProofs

theorem totalByte {s u t : KernelState} {r : Except (Error X86.Exception) Unit}
    (h : ctlView u = ctlView s) (proc : VM.ProcessorReady u) (ne : NotEnded r)
    (m : SpecM X86.Exception KernelState Unit) (kept : Keeps m) (ran : some (m.run u) = some (r, t)) :
    ctlView t = ctlView s := by
  have gd : u.DR7.GD = 0 := by rw [proc.debug.value]; decide
  have frame := kept u gd
  rw [Option.some.inj ran] at frame
  exact (frame ne).trans h

theorem partialByte {s u t : KernelState} {r : Except (Error X86.Exception) Unit}
    (h : ctlView u = ctlView s) (proc : VM.ProcessorReady u) (ne : NotEnded r)
    (m : PartialSpecM X86.Exception KernelState Unit) (kept : PKeeps m)
    (ran : m.run u = some (r, t)) : ctlView t = ctlView s := by
  have gd : u.DR7.GD = 0 := by rw [proc.debug.value]; decide
  exact (kept u r t gd ran ne).trans h

/-- A reserved map-1 opcode either raises #UD or calls the Linux profile's
unsupported-feature hook. Both return the state passed to the guard. -/
theorem reservedMap1State (tsc : BitVec 64) (invalid : Bool) {u t : KernelState}
    {r : Except (Error X86.Exception) Unit} :
    letI : Bindings := profBindings tsc
    ((if invalid then liftM (Report_Invalid_Opcode (α := Unit))
      else liftTotal (Unimplemented_Feature "unselected legacy map 1 instruction" false true)) :
      PartialSpecM X86.Exception KernelState Unit).run u = some (r, t) → u = t := by
  letI : Bindings := profBindings tsc
  cases invalid <;> intro ran <;> exact congrArg Prod.snd (Option.some.inj ran)

theorem bv8_all {P : BitVec 8 → Prop}
    (h : ∀ b : BitVec 8, 0 ≤ b.toNat → b.toNat < 0 + 256 → P b) (b : BitVec 8) : P b :=
  h b (Nat.zero_le _) b.isLt

theorem bv8_bisect {P : BitVec 8 → Prop} (lo half : Nat)
    (hl : ∀ b : BitVec 8, lo ≤ b.toNat → b.toNat < lo + half → P b)
    (hr : ∀ b : BitVec 8, lo + half ≤ b.toNat → b.toNat < lo + half + half → P b) :
    ∀ b : BitVec 8, lo ≤ b.toNat → b.toNat < lo + half + half → P b := by
  intro b hlo hhi
  by_cases h : b.toNat < lo + half
  · exact hl b hlo h
  · exact hr b (Nat.le_of_not_lt h) hhi

theorem bv8_leaf {P : BitVec 8 → Prop} (n : Nat) (h : P (BitVec.ofNat 8 n)) :
    ∀ b : BitVec 8, n ≤ b.toNat → b.toNat < n + 1 → P b := by
  intro b hlo hhi
  have heq : b = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    have hbn : b.toNat = n := by omega
    have hlt : n < 256 := by have := b.isLt; omega
    rw [hbn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [heq]
  exact h

macro "concrete_ctl_hooks " tsc:term:max ppSpace pf:term:max : tactic => `(tactic| (
  first
  | engine_hooks $tsc $pf
  | exact fun a b c d e => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_tracePhys) a b c d e
  | exact fun a b c d e => (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCtlProfile ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.hook_ssWrite) a b c d e
  | exact fun _ _ _ _ => rfl
  | (intros; rfl)
  | (intros; exact keeps_throw _)
  | (intros; exact keeps_pure _)
  | (intros; intro z gd ne; rfl)))

set_option hygiene false in
macro "enter_ctl_byte " tsc:term:max ppSpace pf:term:max ppSpace decoder:ident : tactic => `(tactic| (
  letI : Bindings := profBindings $tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := Attempt.translation $pf
  letI : Handle_Vectored_Event.Semantics KernelData := Attempt.delivery
  intro ip ctx s u t r mode rex same proc cpl ne fetch modeRun ran
  change ($decoder ip ctx).run s = some (r, t) at ran
  unfold $decoder at ran
  rw [ite_eq_right (fun h => Bool.false_ne_true (rex.symm.trans h)), partialSpecM_liftTotal_bind_run _ _ fetch,
    partialSpecM_liftTotal_bind_run _ _ modeRun] at ran
  cases mode))

open Lean Meta Elab Tactic

private def opcodeSuffix (n : Nat) : String :=
  let digits := "0123456789ABCDEF".toList.toArray
  String.ofList [digits[n / 16]!, digits[n % 16]!]

set_option hygiene false in
/-- Look up the certificate for the actual decoder arm. A blank opcode takes the
invalid-opcode or unsupported path. Both keep the state at the end of the fetch. -/
private def byteTactic (mapNo opcode : Nat) (tsc pf : TSyntax `term) : TacticM Syntax := do
  let suffix := opcodeSuffix opcode
  let decoder := mkIdent (.str `X86.Helpers s!"Decode_Legacy_{mapNo}")
  let armName := Name.str `X86.Helpers s!"Decode_Legacy_{mapNo}_Opcode_{suffix}"
  let lit := Syntax.mkNumLit (toString opcode)
  let enter ← `(tactic| enter_ctl_byte $tsc $pf $decoder)
  if mapNo == 1 && [0x21, 0x23, 0x30, 0x32].contains opcode then
    return ← `(tactic| exact registerByteFrame $tsc $pf ($lit : UInt8) (by decide))
  if mapNo == 0 && [0xcf, 0xff].contains opcode then
    let cert ← if opcode == 0xcf then `(term| (farControlArms $tsc $pf ip ctx).1)
      else `(term| (farControlArms $tsc $pf ip ctx).2)
    return ← `(tactic| ($enter:tactic <;>
      exact ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineFarStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.mode_arm)
        proc ne _ $cert ran).trans same))
  if (mapNo == 0 && opcode == 0xf4) || (mapNo == 1 && [1, 6, 0x20, 0x22].contains opcode) then
    let cert ← match mapNo, opcode with
      | 0, _ => `(term| (userControlArms $tsc $pf ip ctx).1)
      | 1, 1 => `(term| (userControlArms $tsc $pf ip ctx).2.1)
      | 1, 6 => `(term| (userControlArms $tsc $pf ip ctx).2.2.1)
      | 1, 0x20 => `(term| (userControlArms $tsc $pf ip ctx).2.2.2.1)
      | _, _ => `(term| (userControlArms $tsc $pf ip ctx).2.2.2.2)
    return ← `(tactic| ($enter:tactic <;>
      exact ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineSystemStep ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile.user_arm)
        proc cpl ne _ $cert ran).trans same))
  -- These blank map-1 opcodes report #UD only in 64-bit mode without
  -- an operand-size or repeat prefix. Both exits keep the post-fetch state.
  if mapNo == 1 && [0x7c, 0x7d, 0xb8, 0xd0, 0xf0].contains opcode then
    return ← `(tactic| ($enter:tactic <;>
      first
      | (have ht : u = t := congrArg Prod.snd (Option.some.inj ran); exact ht ▸ same)
      | (have ht : u = t :=
           reservedMap1State $tsc (strictAnd (!ctx.osz_prefix_present) (ctx.rep_prefix == 0)) ran
         exact ht ▸ same)))
  let some ci := (← getEnv).find? armName | return ← `(tactic| ($enter:tactic <;>
    (have ht : u = t := congrArg Prod.snd (Option.some.inj ran); exact ht ▸ same)))
  let (takesOpcode, partialAction) ← forallTelescope ci.type fun xs res => do
    let some monad ← Walk.monadInfo? res | throwError "unexpected decoder result: {armName}"
    let param ← xs.back!.fvarId!.getDecl
    return (param.userName == `opcode, monad.isPartial)
  let arm := mkIdent armName
  let cert := mkIdent (`ProvableZdr.Gate.Proof.Census.KeepsCtl.Thm ++ armName)
  let call ← if takesOpcode then `(term| $arm ip ctx (BitVec.ofNat 8 $lit)) else `(term| $arm ip ctx)
  let useFrame := if partialAction then mkIdent ``partialByte else mkIdent ``totalByte
  return ← `(tactic| ($enter:tactic <;>
    (refine $useFrame same proc ne $call ?_ ran
     apply $cert <;> concrete_ctl_hooks $tsc $pf)))

elab "prove_control_byte " mapId:num ppSpace op:num ppSpace tsc:term:max ppSpace pf:term:max : tactic => do
  evalTactic (← byteTactic mapId.getNat op.getNat tsc pf)

private def caseName (mapNo opcode : Nat) : Name := Name.mkSimple s!"map{mapNo}Byte{opcodeSuffix opcode}"

/-- Elaborate each opcode certificate as an ordinary theorem. -/
elab "#certify_control_bytes " mapId:num : command => do
  let tsc := mkIdent `tsc
  let pf := mkIdent `pf
  let one ← if mapId.getNat == 1 then `(term| true) else `(term| false)
  for n in [:256] do
    let name := mkIdent (caseName mapId.getNat n)
    let num := Syntax.mkNumLit (toString n)
    Elab.Command.elabCommand (← `(command|
      theorem $name ($tsc : BitVec 64) ($pf : Bool) :
          LegacyByteFrame $tsc $pf $one (BitVec.ofNat 8 $num) := by
        prove_control_byte $mapId $num $tsc $pf))
    if ← MonadLog.hasErrors then throwError "failed to certify map {mapId.getNat}, opcode {opcodeSuffix n}"

/-- Apply the 256 individual certificates using a balanced split on the opcode. -/
elab "assemble_control_bytes " mapId:num ppSpace tsc:term:max ppSpace pf:term:max : tactic => withMainContext do
  let target ← getMainTarget
  let .forallE n bytes body bi := target | throwError "expected a statement for all eight-bit opcodes"
  let p := Expr.lam n bytes body bi
  let time ← Tactic.elabTerm tsc none
  let present ← Tactic.elabTerm pf none
  let rec block (lo : Nat) : Nat → TacticM Expr
    | 0 => do
      let name := (← getCurrNamespace) ++ caseName mapId.getNat lo
      let proof := mkApp2 (mkConst name) time present
      return mkApp3 (mkConst ``bv8_leaf) p (mkNatLit lo) proof
    | depth + 1 => do
      let half := 2 ^ depth
      let left ← block lo depth
      let right ← block (lo + half) depth
      return mkApp5 (mkConst ``bv8_bisect) p (mkNatLit lo) (mkNatLit half) left right
  let all ← block 0 8
  let proof := mkApp2 (mkConst ``bv8_all) p all
  let goal ← getMainGoal
  unless ← isDefEq (← inferType proof) target do throwError "opcode cases did not prove the current goal"
  goal.assign proof
  replaceMainGoal []

open Elab.Command in
elab "#audit_control_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms name
  let extra := axioms.filter (fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a)
  unless extra.isEmpty do throwError "{name} has unexpected axioms: {extra}"

end ProvableZdr.Gate.Proof.Census.KeepsCtl.EngineProfile
