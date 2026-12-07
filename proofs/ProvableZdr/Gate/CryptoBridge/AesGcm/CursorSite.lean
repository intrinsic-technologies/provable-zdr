import ProvableZdr.Gate.CryptoBridge.AesGcm.BlockCursor
import ProvableZdr.Gate.CryptoBridge.AesGcm.Body.Lifted
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorContext

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem CheckedBranch.site {pc ib kind len off} (checked : CheckedBranch pc ib kind len off) :
    aesText.Site pc.toNat ib := by
  have bytes := congrArg Prod.fst checked.linked
  change (AesGcmBody.table.lookup pc.toNat).map (·.bytes) = some ib at bytes
  cases found : AesGcmBody.table.lookup pc.toNat with
  | none => rw [found] at bytes; cases bytes
  | some row =>
    rw [found] at bytes
    exact Option.some.inj bytes ▸ site_of_instruction (BodyTable.at_pc found).2

private theorem exec_site {s : lifted.State} {pc pre e reads ix mem}
    (atOp : AtOperation Extracted.programImage (.exec pc pre e reads) ix mem
      (program.blocks s.location.label) s.location.arguments s.location.store) :
    ∃ bytes, aesText.Site pc.toNat bytes := by
  have effect := (program_effects _).atOperation atOp
  cases rep : repeatSites.lookup pc.toNat with
  | none =>
    obtain ⟨row,hit,_⟩ := liftedEffect_ordinary effect rep
    exact ⟨_,site_of_instruction (BodyTable.at_pc hit).2⟩
  | some op =>
    obtain ⟨l₁,l₂,eq,_⟩ := List.lookup_eq_some_iff.mp rep
    exact ⟨_, repeat_sites (eq ▸ List.mem_append_right _ List.mem_cons_self)⟩

/-- A nondependent view of a normalized head lets instruction dispatch discard
other constructors without identifying the arities of unrelated SSA operations. -/
private def startOp : {arity : Nat} → Op arity → Bool
  | _, .const _ => true
  | _, .pure _ => true
  | _, _ => false

private def executionOp : {arity : Nat} → Op arity → Bool
  | _, .exec .. => true
  | _, _ => false

def CursorHead.accepts {n} (phase : CursorPhase) (tail : Block Op Label signature Reg.count n) : Bool :=
  match tail with
  | .terminate _ => match phase with | .start => true | .instruction .. => false
  | .letOp op _ _ => match phase with | .start => startOp op | .instruction .. => executionOp op

theorem CursorHead.accepted {n phase} {tail : Block Op Label signature Reg.count n}
    (h : CursorHead phase tail) : accepts phase tail = true := by cases h <;> rfl

private theorem site_from_proof {code blockCode n map phase count pc bytes}
    {tail : Block Op Label signature Reg.count n} (checked : BlockProof code lifted blockCode map phase count pc bytes tail)
    {s : lifted.State} {vs mem}
    (suffix : BlockSuffix Extracted.programImage (program.blocks s.location.label) s.location.arguments
      s.location.store tail vs mem) (head : CursorHead phase tail) (nz : bytes ≠ []) :
    ∃ ib, aesText.Site pc.toNat ib := by
  have accepted := head.accepted
  match checked with
  | .exec spec _ _ _ _ _ => exact exec_site (s := s) (suffix.atOperation (.head _ _ _ _ _))
  | .ret spec _ _ _ _ _ => exact exec_site (s := s) (suffix.atOperation (.head _ _ _ _ _))
  | @BlockProof.jmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ branch => exact ⟨_,branch.site⟩
  | .jcc _ _ _ _ _ _ _ _ branch => exact ⟨_,branch.site⟩
  | @BlockProof.br .. | .call .. => exact False.elim (nz rfl)
  | .cut | .out .. | .fresh .. => exact False.elim (Bool.noConfusion accepted)
  | .ofInside sub _ =>
    match sub with
    | .exec .. | .ret .. | .out .. | .fresh .. => exact False.elim (Bool.noConfusion accepted)

theorem BlockCursor.site {origin r k} (cur : BlockCursor origin r k) :
    ∃ bytes, aesText.Site r.RIP.toNat bytes :=
  site_from_proof cur.proof cur.suffix cur.head cur.nonempty

/-- Kernel-only events preserve the SSA outputs, including fresh flags. -/
theorem BlockCursor.peer {origin r k u} (cur : BlockCursor origin r k) (same : SameProcessView k u) :
    Nonempty (BlockCursor origin r u) := by
  have flags : u.RFLAGS = k.RFLAGS := congrArg (·.RFLAGS) same.cpu
  have outputs : CursorOutputs cur.phase cur.values {r with external := cur.store} u := by
    cases phaseEq : cur.phase with
    | start => trivial
    | instruction e cs outs =>
      have old := cur.outputs
      rw [phaseEq] at old
      simpa only [CursorOutputs, CommonOutputs, withProcessFlags,flags] using old
  have kept : SameFlags (mappedFlag cur.map) r u := fun f live => by
    simpa only [flags] using cur.flags f live
  exact ⟨{cur with outputs := outputs, flags := kept}⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
