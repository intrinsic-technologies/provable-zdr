import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Sites

/-! Decode-table predicate for the 13-function `fread` closure, adding the 4
    locked RMW PCs in `__lockfile` (`0x40ede1`, `0x40ee09`, `0x40ee14`) and
    `__unlockfile` (`0x40ee63`) so all 13 functions' decode checks can run in
    parallel across small leaf modules. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode
open X86 X86Proofs X86Proofs.VM LinuxUser ProvableZdr.Spec ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng.ScratchDepth.Interior.Observe

/-- The four locked RMW sites in `freadClosure` (`__lockfile` b1/b4/b5 and
    `__unlockfile` b0); every other instruction in `freadClosure` is ordinary. -/
def freadReq (pc : BitVec 64) : Requirement :=
  match pc.toNat with
  | 0x40ede1 => .locked 2 0x8c
  | 0x40ee09 => .locked 7 0
  | 0x40ee14 => .locked 7 0
  | 0x40ee63 => .locked 2 0x8c
  | _ => .ordinary

noncomputable def freadCheckedPC (pc : BitVec 64) : Bool :=
  decide (0x401000 ≤ pc.toNat ∧ pc.toNat + 15 ≤ 0x401000 + 69718) &&
    (freadReq pc != .ordinary || clean (X86.Decode.selectForm features64 (window pc)))

noncomputable def freadTable (e : Entry KernelData) : Bool :=
  (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all
    fun off => freadCheckedPC (e.place.base + BitVec.ofNat 64 off)

macro "check_fread_decodes" : tactic => `(tactic|
  (delta freadTable freadCheckedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
   simp only [← Array.findSome?_toList]
   decide +kernel))

/-- Reuse an already-proved allocator `Observe.table e = true` whenever every
    instruction PC of `e` is ordinary under `Observe.requirement`. -/
theorem freadTable_of_observeTable {e : Entry KernelData}
    (hobs : table e = true)
    (hord : (0 :: ProvableZdr.Linux.Decode.tableVals e.fn.code.offsets).all
      (fun off => requirement (e.place.base + BitVec.ofNat 64 off) == .ordinary) = true) :
    freadTable e = true := by
  rw [freadTable, List.all_eq_true]
  intro off hoff
  have h1 := List.all_eq_true.mp hobs off hoff
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp hord off hoff)
  simp only [checkedPC, h2, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h1
  simp only [freadCheckedPC, h1.1, h1.2, Bool.or_true, Bool.and_self]

end ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadDecode
