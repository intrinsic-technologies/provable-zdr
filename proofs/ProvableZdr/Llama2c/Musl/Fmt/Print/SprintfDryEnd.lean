import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio
attribute [local irreducible] X86Proofs.memStore

/-- A load in the upper part of the string frame survives all writes to a
bounded lower prefix. Both ranges share the frame's injective mapping. -/
theorem aboveStores {m k B top} (fr : Region m B 1328) (keep : KeptBytes m k [(B,top)])
    (nonempty : 0<top) (a : BitVec 64) (w : Nat) (fit : top≤a.toNat ∧ a.toNat+w/8≤1328 ∧ 0<w/8) :
    memLoad k (B+a) w=memLoad m (B+a) w := by
  apply keep.load (fr.rdL (a:=a) rfl ⟨fit.2.1,fit.2.2⟩).1
  intro q hq; obtain rfl := List.mem_singleton.mp hq
  have sep := fr.apartAt a.toNat (w/8) 0 top fit.2.1 (by omega) fit.2.2 nonempty (.inr (by omega))
  simpa only [Scan.ofNat_toNat64,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using sep

theorem vfSavedFormat {v : Call} {B} (fr : Region v.mem B 1328) (sp : v.rsp=B+808#64) :
    memLoad (Vfprintf.dryMem v) (B+416#64) 64=word v.args 6 := by
  have room := regionSlots (off:=808) (n:=52) fr sp (by decide) (by decide)
  have where_ : StackWords.slot v (49 : Vfprintf.Slot)=B+416#64 := by
    unfold StackWords.slot; rw [sp]; change B+808#64-392#64=B+416#64; bv_omega
  have value := StackWords.save_load v room 49 (Vfprintf.spills v) v.mem rfl (by
    intro z hz; simp only [Vfprintf.spills,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [Prod.fst] <;> decide)
  change memLoad (Vfprintf.pushed v) (StackWords.slot v (49 : Vfprintf.Slot)) 64=word v.args 6 at value
  rw [where_] at value
  have inside := fr.ofSpace (StackWords.save_kept v (Vfprintf.spills v) v.mem).space
  change Region (Vfprintf.pushed v) B 1328 at inside
  have base : Vfprintf.base v=B+400#64 := by unfold Vfprintf.base; rw [sp]; bv_omega
  unfold Vfprintf.dryMem Vfprintf.dryE Vfprintf.dryD Vfprintf.dryC Vfprintf.dryB Vfprintf.dryA Vfprintf.copy Vfprintf.types Vfprintf.coreSlot
  scan_simp [base,inside.skipL,value]

theorem vfDryCompleted {v inner : Call} {B out} (fr : Region v.mem B 1328) (sp : v.rsp=B+808#64)
    (core : Vfprintf.CoreChild v inner 0) (mem : inner.mem=Vfprintf.dryMem v) (result : DryResult inner (coreBase inner) out) :
    KeptBytes v.mem out.store [(B,808)] ∧ memLoad out.store (B+416#64) 64=word v.args 6 := by
  have dry := vfDryLower sp fr
  rw [←mem] at dry
  have lo : coreBase inner=B+64#64 := by unfold coreBase; rw [core.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [sp]; bv_omega
  have offset := toNat_add_ofNat fr.low (show 64<1328 by decide)
  have kept := result.2.2.2
  rw [lo] at kept
  constructor
  · apply dry.extend kept (a:=B) (n:=808) (by simp)
    · change B.toNat≤(B+64#64).toNat; rw [show (B+64#64).toNat=B.toNat+64 from offset]; omega
    · change (B+64#64).toNat+328≤B.toNat+808; rw [show (B+64#64).toNat=B.toNat+64 from offset]; omega
    · have := fr.low; omega
  · apply Eq.trans (kept.load (fr.readAt 416 8 (by decide) (by decide)).1 ?_)
    · rw [mem]; exact vfSavedFormat fr sp
    · intro q hq; obtain rfl := List.mem_singleton.mp hq
      exact Apart.of_space' dry.space (fr.apartAt 416 8 64 328 (by decide) (by decide) (by decide) (by decide) (by decide))

end ProvableZdr.Llama2c.Musl.Fmt.Print
