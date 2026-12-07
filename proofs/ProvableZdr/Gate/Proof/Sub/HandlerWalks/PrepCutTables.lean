import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepCut

/-! # The four cuts of the prepare code and their tables -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup Census Census.Prov Launch

/-- The cut of each `pipe2` call. -/
def pipeCut (which : Pipe2Which) : PrepCut := ⟨which.retPC.toNat, 0x400117⟩

/-- The cut of the input `close`. -/
def closeCut : PrepCut := ⟨0x40340e, 0x400234⟩

set_option maxRecDepth 16384 in
private theorem tables_of (r : Nat) (wrap : BitVec 64)
    (w : wrap = 0x400117 ∨ wrap = 0x400170 ∨ wrap = 0x400234)
    (cont : r ∈ Launch.prepContPCs) (small : r < 2 ^ 64)
    (out : (⟨r,wrap⟩ : PrepCut).pcs.all (· != r) = true)
    (calls : Launch.prepCallPCs.all (fun pc => ([3,5,6] : List Nat).all (fun n =>
      !((⟨r,wrap⟩ : PrepCut).conts.contains (pc + n) || pc + n == r) || gateCallLength pc != some n ||
        (⟨r,wrap⟩ : PrepCut).pcs.contains pc)) = true)
    (tracked : (⟨r,wrap⟩ : PrepCut).pcs.all (fun n => allTrackedPCs.contains n) = true)
    (control : ((⟨r,wrap⟩ : PrepCut).pcs.filter (fun n => !rbxEntryPCs.contains n)).all (fun n =>
      decide (0x400000 < n) && decide (n < 0x407000) && !ReleasePC.repeatString.contains n &&
      !indirectTargets.contains n) = true)
    (hidden : ((⟨r,wrap⟩ : PrepCut).pcs.filter (fun n => !rbxEntryPCs.contains n)).all (fun n =>
      ReleasePC.cryptoCalls.all (fun x => x.2.2 != n) &&
      (syscallPCs.map BitVec.toNat).all (fun p => p + 2 != n)) = true)
    (sources : ((⟨r,wrap⟩ : PrepCut).pcs.filter (fun n => !rbxEntryPCs.contains n)).all (fun n =>
      (gateDirectSources n).all (fun p => (⟨r,wrap⟩ : PrepCut).pcs.contains p) &&
      (previousStart n).toList.all (fun p => (⟨r,wrap⟩ : PrepCut).pcs.contains p ||
        extJumps.contains p)) = true)
    (saved : ((⟨r,wrap⟩ : PrepCut).pcs.filter (fun n => !rbxEntryPCs.contains n)).all (fun n =>
      !savedContinuation n || (⟨r,wrap⟩ : PrepCut).conts.contains n) = true) :
    (⟨r,wrap⟩ : PrepCut).Tables := by
  refine ⟨w,cont,small,fun mem => by simpa using List.all_eq_true.mp out _ mem,?_,
    fun n mem => by simpa using List.all_eq_true.mp tracked _ mem,?_⟩
  · intro pc call n hn site len
    have one := List.all_eq_true.mp (List.all_eq_true.mp calls _ call) n hn
    have hc : ((⟨r,wrap⟩ : PrepCut).conts.contains (pc + n) || pc + n == r) = true := by
      rcases site with s1 | s1
      · simp [s1]
      · simp [s1]
    have hl : (gateCallLength pc != some n) = false := by simp [len]
    rw [hc, hl] at one
    simpa using one
  · intro n mem entry
    have inF : n ∈ (⟨r,wrap⟩ : PrepCut).pcs.filter (fun n => !rbxEntryPCs.contains n) :=
      List.mem_filter.mpr ⟨mem,by simpa using entry⟩
    have c1 := List.all_eq_true.mp control _ inF
    have c2 := List.all_eq_true.mp hidden _ inF
    have c3 := List.all_eq_true.mp sources _ inF
    have c4 := List.all_eq_true.mp saved _ inF
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_iff_mem,
      List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at c1 c2 c3 c4
    refine ⟨c1.1.1.1,c1.1.1.2,by simpa using c1.1.2,by simpa using c1.2,c2.1,c2.2,c3.1,c3.2,?_⟩
    intro sv
    rcases c4 with no | yes
    · simp_all
    · exact yes

set_option maxRecDepth 16384 in
theorem pipeCut_tables (which : Pipe2Which) : (pipeCut which).Tables := by
  cases which <;>
  exact tables_of _ _ (.inl rfl) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16384 in
theorem closeCut_tables : closeCut.Tables :=
  tables_of _ _ (.inr (.inr rfl)) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
