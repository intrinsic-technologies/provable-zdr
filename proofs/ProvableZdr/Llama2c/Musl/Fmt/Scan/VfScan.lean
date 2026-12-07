import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfPrefix
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfDir
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfWidth
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfAssign

/-! Complete execution of musl's vfscanf on the three tokenizer piece classes. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio.Formats

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

private theorem encodedDigits : ∀ h l : Fin 16,
    let bs := (ScanPiece.encoded h l).bytes
    isHex bs[3]! = true ∧ isHex bs[4]! = true ∧
    (BitVec.ofNat 64 (16 * hexValue bs[3]! + hexValue bs[4]!)).setWidth 8 = (UInt8.ofNat (16*h.val+l.val)).toBitVec := by
  decide +kernel

theorem vfEncoded {c : VfCall} {B p : BitVec 64} (pre : VfPre c B p)
    (live : Live c.mem p c.src (SF.fresh c.src)) (hi lo : Fin 16) (bs : c.bs = (ScanPiece.encoded hi lo).bytes) :
    Runs 14000 ⟨"vfscanf", 0, 0, ⟨c.args, Fn.vfscanf.b0 place_vfscanf, c.mem⟩, []⟩
      (VfDone c B p 1 (UInt8.ofNat (16*hi.val+lo.val)).toBitVec) := by
  have len : c.bs.length = 6 := by rw [bs]; rfl
  obtain ⟨hex3, hex4, byte⟩ := encodedDigits hi lo
  rw [← bs] at hex3 hex4 byte
  have fmt := pre.fmt.2.2 9 (by rw [scanFormat_eq]; decide)
  have close : memLoad c.mem (fmtAddr + BitVec.ofNat 64 9) 8 = (62 : UInt8).toBitVec := by
    rw [fmt]; simp only [scanFormat_eq]; rfl
  have last : (62 : UInt8) = c.bs[5]! := by rw [bs]; rfl
  apply Runs.mono (vfEncodedPrefix pre live hi lo bs ?_) (show 9900+(1200+(240+(1800+(300+(20+40))))) ≤ _ by decide)
  intro v m s h
  apply vfDirectivePrefix pre h len hex3
  intro v m s h
  apply vfWidth pre h
  intro v m s h end5 lim cnt
  apply vfAssign pre h end5 lim cnt len hex3 hex4
  intro v m s h
  apply litInline pre h (by decide) (by decide) close (by decide)
  · intro _ v m s h
    apply vfEnd pre h
    intro _ _ out
    exact vfExitDone pre out (fun _ post => by rwa [← byte])
  · intro ne
    exact (ne last).elim

/-- The wrapper supplies its frame base and chooses the input piece. -/
structure VfScanCall extends VfCall where
  base : BitVec 64
  pieceClass : ScanPiece

def resultByte (t : ScanPiece) (old : BitVec 8) : BitVec 8 :=
  match t.result.2 with
  | some b => b.toBitVec
  | none => old

def vfscanfSpec : FnSpec KernelData where
  Ctx := VfScanCall
  pre c v m := c.Holds v m ∧ VfPre c.toVfCall c.base (word c.args 7) ∧
    Live c.mem (word c.args 7) c.src (SF.fresh c.src) ∧ c.bs = c.pieceClass.bytes
  post c := VfDone c.toVfCall c.base (word c.args 7) c.pieceClass.result.1
    (resultByte c.pieceClass (memLoad c.mem c.dst 8))

theorem vfscanf_within : SatisfiesWithin image "vfscanf" vfscanfSpec (fun _ => 14000) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, pre, live, bs⟩
  change VfScanCall at c
  have ent : Thread.enterFn image "vfscanf" c.args c.mem [] =
      some ⟨"vfscanf", 0, 0, ⟨c.args, Fn.vfscanf.b0 place_vfscanf, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupVf]; rfl
  apply within_of_runs ent
  change Runs 14000 _ (VfDone c.toVfCall c.base _ _ _)
  cases e : c.pieceClass with
  | encoded hi lo => exact vfEncoded pre live hi lo (bs.trans (congrArg ScanPiece.bytes e))
  | short n => exact (vfShort pre live n (bs.trans (congrArg ScanPiece.bytes e))).mono (by decide)
  | mismatch n b rest ne =>
    exact (vfMismatch pre live n b rest ne (bs.trans (congrArg ScanPiece.bytes e))).mono (by decide)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
