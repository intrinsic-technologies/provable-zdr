import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.ChatLoop.Alloc.Stack

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86Proofs LinuxUser LinuxUserProofs

/-- A null fgets bypasses the caller's terminating store. A readable
    destination with one surviving terminator still represents a bounded
    string, regardless of changes to bytes before that terminator. -/
theorem stringOfTerminator {m : KernelData} (p : BitVec 64) (n : Nat)
    (read : Readable m p (n+1)) (last : memLoad m (p+BitVec.ofNat 64 n) 8 = 0) :
    ∃ bytes : List UInt8, bytes.length ≤ n ∧ CString m p bytes := by
  let raw := List.ofFn fun i : Fin (n+1) => memByte m (p+BitVec.ofNat 64 i.val)
  have size : raw.length = n+1 := by simp [raw]
  have byte (i : Nat) (hi : i < raw.length) :
      memLoad m (p+BitVec.ofNat 64 i) 8 = raw[i].toBitVec := by
    simp only [raw, List.getElem_ofFn]
    simp [memLoad]
  have inside : n < raw.length := by omega
  have lastZero : raw[n] = 0 := UInt8.toBitVec_inj.mp ((byte n inside).symm.trans last)
  have present : (0 : UInt8) ∈ raw := lastZero ▸ List.getElem_mem (l := raw) (n := n) inside
  let k := raw.idxOf 0
  have hit : k < raw.length := List.idxOf_lt_length_of_mem present
  have small : k ≤ n := by omega
  have skip (j : Nat) (hj : j < k) : raw[j]'(by omega) ≠ 0 := by
    have h := List.not_of_lt_findIdx (p := fun b : UInt8 => b == 0) hj
    simpa using h
  have len : (raw.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt hit)]
  refine ⟨raw.take k, by simpa only [len] using small, ?_, read.sub (Nat.le_refl _) (by rw [len]; omega), ?_⟩
  · intro member
    obtain ⟨i, hi, val⟩ := List.mem_iff_getElem.mp member
    exact skip i (by simpa only [len] using hi) (by simpa using val)
  · intro i hi
    by_cases before : i < k
    · rw [List.getElem_append_left (by omega)]
      simpa using byte i (by omega)
    · have eq : i = k := by simp [len] at hi; omega
      subst i
      rw [List.getElem_append_right (by omega)]
      simpa [len, k, List.getElem_idxOf hit] using byte k hit

/-- The last byte of a prompt is beyond the prefix copied by a failed fgets. -/
def Sentinel (m : KernelData) (p : BitVec 64) : Prop := memLoad m (p+511) 8 = 0

/-- Entry requirement on the two physical prompt buffers of this chat call. -/
structure PromptsTerminated (c : Call) : Prop where
  system : Sentinel c.mem (Alloc.sp c+144)
  user : Sentinel c.mem (Alloc.sp c+656)

theorem PromptsTerminated.ofMain {c : Call} {B : BitVec 64} (rsp : c.rsp = B-8)
    (system : memLoad c.mem (B-1729) 8 = 0) (user : memLoad c.mem (B-1217) 8 = 0) :
    PromptsTerminated c := by
  constructor <;> unfold Sentinel Alloc.sp Alloc.bottom <;> rw [rsp]
  · rwa [show B-8-3408+1032+144+511 = B-1729 by bv_omega]
  · rwa [show B-8-3408+1032+656+511 = B-1217 by bv_omega]

/-- The six saved registers, initialized locals and malloc return-address
    push precede the first nested call and preserve both sentinel bytes. -/
theorem PromptsTerminated.prologue {c : Call} (h : PromptsTerminated c) (room : Alloc.Room c) :
    Sentinel (Alloc.stored c) (Alloc.sp c+144) ∧ Sentinel (Alloc.stored c) (Alloc.sp c+656) := by
  let slots := Alloc.saves c ++ Alloc.fields c
  have read (off : Nat) (fit : Compute.Forward.Fits off 1 3416)
      (valid : slots.all (fun s => decide (Compute.Forward.Slot.Valid 3416 off 8 s)) = true) :=
    Compute.Forward.Slot.load room (bits:=8) fit slots
      (fun _ h => of_decide_eq_true ((List.all_eq_true.mp valid) _ h))
  have sys := h.system
  have usr := h.user
  unfold Sentinel at *
  have sa : Alloc.sp c+144+511 = Alloc.bottom c+1687 := by unfold Alloc.sp; bv_omega
  have ua : Alloc.sp c+656+511 = Alloc.bottom c+2199 := by unfold Alloc.sp; bv_omega
  rw [sa] at sys
  rw [ua] at usr
  rw [sa,ua]
  constructor
  · exact (read 1687 ⟨by decide,by decide⟩
      (by simp [slots,Alloc.saves,Alloc.fields,Compute.Forward.Slot.Valid])).trans sys
  · exact (read 2199 ⟨by decide,by decide⟩
      (by simp [slots,Alloc.saves,Alloc.fields,Compute.Forward.Slot.Valid])).trans usr

/-- Writes to any prefix ending before byte 511 preserve that byte, as do
    other writes physically disjoint from it. -/
theorem Sentinel.afterPrefix {m n p count W} (h : Sentinel m p) (room : Musl.Fmt.Region m p 512)
    (fit : count ≤ 511) (kept : KeptBytes m n ((p,count)::W))
    (away : ∀ w ∈ W, Apart m (p+511) 1 w.1 w.2) : Sentinel n p := by
  apply Eq.trans (kept.load (n:=8) (room.readAt 511 1 (by decide) (by decide)).1 ?_) h
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · by_cases empty : count = 0
    · subst count
      intro i hi j hj
      omega
    · simpa using room.apartAt 511 1 0 count (by decide) (by omega) (by decide) (by omega) (Or.inr (by omega))
  · exact away w hw

/-- A successful fgets may fill all 511 data bytes. Its following NUL
    then restores the sentinel itself. A shorter write leaves it in place. -/
theorem Sentinel.afterFgets {m n p count W} (h : Sentinel m p) (room : Musl.Fmt.Region m p 512)
    (fit : count ≤ 511) (copy : KeptBytes m n ((p,count)::W))
    (away : ∀ w ∈ W, Apart m (p+511) 1 w.1 w.2) :
    Sentinel (memStore n (p+BitVec.ofNat 64 count) (0 : BitVec 8)) p := by
  have atReturn := room.ofSpace copy.space
  by_cases full : count = 511
  · subst count
    exact atReturn.load_store_self 511 (by decide) (by decide) (by decide) (by decide) (0 : BitVec 8)
  · exact (atReturn.load_store_apart 511 count (r := 8) (0 : BitVec 8)
      (by decide) (by omega) (by decide) (by decide) (.inr (by omega))).trans (h.afterPrefix room fit copy away)

theorem Sentinel.string {m p} (h : Sentinel m p) (read : Readable m p 512) :
    ∃ bytes : List UInt8, bytes.length < 512 ∧ CString m p bytes := by
  obtain ⟨bytes, fit, text⟩ := stringOfTerminator p 511 read h
  exact ⟨bytes, by omega, text⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt
