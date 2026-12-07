import ProvableZdr.Llama2c.ChatLoop.Decode.ScanCall
import ProvableZdr.Llama2c.ChatLoop.Decode.AlignedReads
import ProvableZdr.Llama2c.ChatLoop.Decode.ScanConstants

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs Musl.Stdio.Formats Musl.Fmt

/-- The leading-space adjustment in decode preserves nonnullness and keeps
    the trimmed string physically separate from any original caller spills. -/
theorem selected {m ptr bytes q len} (str : CString m ptr bytes) (positive : 0<ptr.toNat)
    (away : Apart m ptr (bytes.length+1) q len) (bos : Bool) :
    let src := if bos && (bytes.headD 0).toBitVec==32 then ptr+1 else ptr
    0<src.toNat ∧ Apart m src ((if bos then strip bytes else bytes).length+1) q len := by
  cases bos with
  | false => exact ⟨positive,away⟩
  | true =>
    cases bytes with
    | nil => exact ⟨positive,away⟩
    | cons head rest =>
      by_cases space : head=32
      · subst head
        have addr := toNat_add_ofNat str.2.1.1 (by simp : 1<(32::rest).length+1)
        change 0<(ptr+1).toNat ∧ Apart m (ptr+1) (rest.length+1) q len
        have eq : (ptr+1).toNat=ptr.toNat+1 := addr
        exact ⟨by omega,(away.symm.sub str.2.1.1 (by omega) (by simp; omega)).symm⟩
      · have ne : head.toBitVec≠32 := fun h => space (UInt8.toBitVec_inj.mp h)
        have eq : (head.toBitVec==32)=false := beq_eq_false_iff_ne.mpr ne
        change 0<(if true && (head.toBitVec==32) then ptr+1 else ptr).toNat ∧ _
        simp only [List.headD_cons,eq,Bool.true_and,Bool.false_eq_true,↓reduceIte]
        simpa [strip,space] using And.intro positive away

/-- All caller facts at the scanner entry, after the push. The scratch range
    includes the return slot and contains vsscanf's temporary FILE. -/
structure Checked (a : ScanCall) : Prop where
  base : sscanfSpec.pre a a.args a.mem

theorem checked {s v m p} (h : Input s v m p) (bos : Bool) (df : v[22].get 1=0)
    (nonnull : 0<(Filter.pointer s v).toNat) (table : Musl.Fmt.Scan.TableAt m) (tableApart : Apart m tableBase 477 (bottom v) 1224) :
    Checked (activation s bos v m p) :=
  ⟨prepared h bos df nonnull table tableApart⟩

theorem Checked.runs {B : ScanCall → Nat} {a : ScanCall} (h : Checked a) (scanner : SscanfObligation B) :
    Runs a (B a) :=
  scanner a a.args a.mem h.base

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
