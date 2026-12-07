import Crypto.Compat.Refine.Lemma.Frame
import X86Proofs.Refine.Lemma.Store

namespace P256.Proofs.Field.Inverse.SafeGcd.FrameCompat

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift
  X86Proofs.Refine X86Proofs.PreVMRefine Prelude

def entryRegs : List (Fin legacyRegCount × Nat) :=
  [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13),
    (14, 14), (15, 15)]

def entryFrame (m : FrameInfo) : LabelFrame := ⟨0, entryRegs, [], m.callSlots⟩

def entryAtoms (m : FrameInfo) (fr : Activation) : List Atom :=
  m.frameAtoms (entryFrame m) fr

def doneAtoms (m : FrameInfo) (fr : Activation) : List Atom :=
  .gpr 4 (fr.rsp + 8) :: .reg 22 ⟨1, 0⟩ :: (m.preserved.map fun r => .gpr r (fr.entryReg r))

structure Post (m : FrameInfo) (fr : Activation) (footprint : List MemoryRegion)
    (t : RamState) : Prop where
  rip : t.RIP = fr.ret
  rsp : (Reg.ofIndex 4).read t = ⟨64, fr.rsp + 8⟩
  preserved : ∀ r ∈ m.preserved, (Reg.ofIndex r).read t = ⟨64, fr.entryReg r⟩
  df : RFLAGS.DirectionFlagClear t.RFLAGS
  frame : RamWriteFrame fr.original t.external (fr.region :: footprint)

section Entry

variable {m : FrameInfo} {code : CodeMap} {fr : Activation} {s : RamState}

end Entry

theorem doneAtoms_retRel [Bindings] {code : CodeMap} {lifted : Lifted} {m : FrameInfo}
    {fr : Activation} {lo : Output Value Ram legacyRegCount} {t : RamState}
    (hrel : RetRel code lifted lo t)
    (h : Atom.All code lo.values lo.store (doneAtoms m fr))
    (hlive : ∀ r ∈ [4, 22] ++ m.preserved.map Fin.val, Live lifted.retLive r) :
    (Reg.ofIndex 4).read t = ⟨64, fr.rsp + 8⟩ ∧ RFLAGS.DirectionFlagClear t.RFLAGS ∧
      ∀ r ∈ m.preserved, (Reg.ofIndex r).read t = ⟨64, fr.entryReg r⟩ := by
  obtain ⟨h4, h22, hp⟩ := h
  have hread : ∀ r : Fin legacyRegCount, r.val ∈ [4, 22] ++ m.preserved.map Fin.val →
      lo.values[r] = (Reg.ofIndex r).read t := fun r hr =>
    hrel.regs r r.isLt (hlive r hr)
  refine ⟨(hread 4 (List.mem_append_left _ (by decide))).symm.trans h4,
    Reg.read_df_iff.1 ((hread 22 (List.mem_append_left _ (by decide))).symm.trans h22),
    fun r hr => ?_⟩
  have hall : ∀ rs : List (Fin legacyRegCount), (∀ r ∈ rs, r ∈ m.preserved) →
      Atom.All code lo.values lo.store (rs.map fun r => .gpr r (fr.entryReg r)) →
      ∀ r ∈ rs, (Reg.ofIndex r).read t = ⟨64, fr.entryReg r⟩ := by
    intro rs
    induction rs with
    | nil => intro _ _ _ h; exact absurd h List.not_mem_nil
    | cons r rs ih =>
      intro hsub ha x hx
      obtain ⟨hx0, hrest⟩ := ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hread x (List.mem_append_right _ (List.mem_map_of_mem
          (hsub x List.mem_cons_self)))).symm.trans hx0
      · exact ih (fun y hy => hsub y (List.mem_cons_of_mem r hy)) hrest x hx
  exact hall m.preserved (fun _ h => h) hp r hr

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {lifted : Lifted}
  {Ctx : Type}

end P256.Proofs.Field.Inverse.SafeGcd.FrameCompat
