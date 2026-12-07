import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfRefill
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfPro
import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfExit

/-! The initial literal bytes of the format. The first read buffers up to 257
bytes. Each subsequent byte of the prefix is already buffered unless the input
has ended. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

private abbrev prefixBytes : List UInt8 := [60, 48, 120]

private def buffered (c : VfCall) (i : Nat) := if i = 0 then 0 else min c.bs.length 257

private abbrev PrefixAt (c : VfCall) (B p : BitVec 64) (i : Nat) :=
  VfAt c B p i i (buffered c i) 0 16#32 (memLoad c.mem c.dst 8)

private theorem prefixFormat {c : VfCall} {B p : BitVec 64} (pre : VfPre c B p) (j : Nat) (hj : j < 3) :
    memLoad c.mem (fmtAddr + BitVec.ofNat 64 j) 8 = prefixBytes[j]!.toBitVec := by
  rw [pre.fmt.2.2 j (by rw [scanFormat_eq]; simp; omega)]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp only [scanFormat_eq] <;> rfl

private theorem prefixByte {c : VfCall} {B p : BitVec 64} {j : Nat}
    {v : Regs} {m : KernelData} {s : SF} {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : PrefixAt c B p j s v m) (hj : j < 3)
    (hit : j < c.bs.length → prefixBytes[j]! = c.bs[j]! → ∀ v' m' s', PrefixAt c B p (j+1) s' v' m' →
      Runs Bk (vfHead v' m') Q)
    (miss : j < c.bs.length → prefixBytes[j]! ≠ c.bs[j]! → ∀ v' m',
      VfOut c B p 0 16#32 (memLoad c.mem c.dst 8) v' m' → Runs Bk (vfExit v' m') Q)
    (eof : j = c.bs.length → ∀ v' m',
      VfOut c B p 4294967295#32 16#32 (memLoad c.mem c.dst 8) v' m' → Runs Bk (vfExit v' m') Q) :
    Runs (3200 + Bk) (vfHead v m) Q := by
  have fb := prefixFormat pre j hj
  have lit : isLit prefixBytes[j]! = true := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide
  have ie := h.ie
  by_cases hi : j < buffered c j
  · refine (litInline pre h hi (by omega) fb lit ?_ (miss (by have := h.elen; omega))).mono (by omega)
    intro eq v' m' s' h'
    apply hit (by have := h.elen; omega) eq v' m' s'
    have e : buffered c j = buffered c (j+1) := by
      unfold buffered at hi ⊢
      split at hi <;> simp_all
    simpa only [PrefixAt, ← e] using h'
  · have e : buffered c j = j := by omega
    change VfAt c B p j j (buffered c j) 0 16#32 _ s v m at h
    rw [e] at h
    apply litCall pre h (by omega) fb lit _ miss eof
    intro jl eq v' m' s' h'
    apply hit jl eq v' m' s'
    have : j = 0 := by unfold buffered at e; split at e <;> omega
    subst j
    simpa [PrefixAt, buffered] using h'

/-- Consume exactly the first `n` matching bytes of the fixed literal prefix. -/
private theorem prefixMatch {c : VfCall} {B p : BitVec 64} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (n j : Nat) (hn : j+n ≤ 3) (hlen : j+n ≤ c.bs.length)
    (bytes : ∀ t, j ≤ t → t < j+n → prefixBytes[t]! = c.bs[t]!)
    {v : Regs} {m : KernelData} {s : SF} (h : PrefixAt c B p j s v m) {Bk : Nat}
    (k : ∀ v' m' s', PrefixAt c B p (j+n) s' v' m' → Runs Bk (vfHead v' m') Q) :
    Runs (3200*n + Bk) (vfHead v m) Q := by
  induction n generalizing j v m s with
  | zero => simpa using k _ _ _ h
  | succ n ih =>
    apply Runs.mono (prefixByte pre h (by omega) ?_ ?_ ?_) (show 3200+(3200*n+Bk) ≤ _ by omega)
    · intro _ _ v' m' s' h'
      exact ih (j+1) (by omega) (by omega) (fun t ht ht' => bytes t (by omega) (by omega)) h'
        (fun v'' m'' s'' h'' => k v'' m'' s'' (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h''))
    · intro _ ne
      exact (ne (bytes j (Nat.le_refl _) (by omega))).elim
    · intro eof
      omega

open ProvableZdr.Llama2c.Musl.Stdio.Formats

/-- The three literal iterations before the directive of an encoded piece. -/
theorem vfEncodedPrefix {c : VfCall} {B p : BitVec 64} {Bk : Nat}
    {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (live : Live c.mem p c.src (SF.fresh c.src))
    (hi lo : Fin 16) (bs : c.bs = (ScanPiece.encoded hi lo).bytes)
    (k : ∀ v m s, VfAt c B p 3 3 6 0 16#32 (memLoad c.mem c.dst 8) s v m → Runs Bk (vfHead v m) Q) :
    Runs (9900 + Bk) ⟨"vfscanf", 0, 0, ⟨c.args, Fn.vfscanf.b0 place_vfscanf, c.mem⟩, []⟩ Q := by
  have len : c.bs.length = 6 := by rw [bs]; rfl
  apply Runs.mono (vfPrologue pre live ?_) (show 300 + (3200*3 + Bk) ≤ _ by omega)
  intro v m s h
  refine prefixMatch pre 3 0 (by decide) (by omega) ?_ h ?_
  · intro t _ ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> rw [bs] <;> rfl
  · intro v' m' s' h'
    exact k _ _ _ (by simpa [PrefixAt, buffered, len] using h')

/-- A short piece consumes its entire prefix and returns EOF before any
assignment, with the destination byte preserved. -/
theorem vfShort {c : VfCall} {B p : BitVec 64} (pre : VfPre c B p)
    (live : Live c.mem p c.src (SF.fresh c.src)) (n : Fin 3) (bs : c.bs = (ScanPiece.short n).bytes) :
    Runs 10000 ⟨"vfscanf", 0, 0, ⟨c.args, Fn.vfscanf.b0 place_vfscanf, c.mem⟩, []⟩
      (VfDone c B p 4294967295#32 (memLoad c.mem c.dst 8)) := by
  have len : c.bs.length = n.val := by simp [bs, ScanPiece.bytes, Nat.min_eq_left (Nat.le_of_lt n.isLt)]
  apply Runs.mono (vfPrologue pre live ?_) (show 300 + (3200*n.val + (3200+40)) ≤ _ by have := n.isLt; omega)
  intro v m s h
  refine prefixMatch pre n.val 0 (by have := n.isLt; omega) (by omega) ?_ h ?_
  · intro t _ ht
    have lt : t < n.val := by omega
    have pt : t < prefixBytes.length := Nat.lt_trans lt n.isLt
    simp [bs, ScanPiece.bytes, List.getElem?_eq_getElem pt, List.getElem!_eq_getElem?_getD, lt]
  · intro v' m' s' h'
    simp only [Nat.zero_add] at h'
    exact prefixByte pre h' n.isLt (fun l => by omega) (fun l => by omega)
      (fun _ _ _ out => vfExitDone pre out (fun _ post => post))

/-- A differing byte among the first three literals returns zero before
any assignment, with the destination byte preserved. -/
theorem vfMismatch {c : VfCall} {B p : BitVec 64} (pre : VfPre c B p)
    (live : Live c.mem p c.src (SF.fresh c.src)) (n : Fin 3) (b : UInt8) (suffix : List UInt8)
    (ne : b ≠ prefixBytes[n.val]) (bs : c.bs = (ScanPiece.mismatch n b suffix ne).bytes) :
    Runs 10000 ⟨"vfscanf", 0, 0, ⟨c.args, Fn.vfscanf.b0 place_vfscanf, c.mem⟩, []⟩
      (VfDone c B p 0 (memLoad c.mem c.dst 8)) := by
  have len : n.val < c.bs.length := by simp [bs, ScanPiece.bytes, Nat.min_eq_left (Nat.le_of_lt n.isLt)]
  apply Runs.mono (vfPrologue pre live ?_) (show 300 + (3200*n.val + (3200+40)) ≤ _ by have := n.isLt; omega)
  intro v m s h
  refine prefixMatch pre n.val 0 (by have := n.isLt; omega) (by omega) ?_ h ?_
  · intro t _ ht
    have lt : t < n.val := by omega
    have tl : t < (prefixBytes.take n.val).length := by simp [Nat.min_eq_left (Nat.le_of_lt n.isLt)]; omega
    have pt : t < prefixBytes.length := Nat.lt_trans lt n.isLt
    simp [bs, ScanPiece.bytes, List.getElem?_eq_getElem pt, List.getElem!_eq_getElem?_getD, List.getElem?_append_left tl, lt]
  · intro v' m' s' h'
    simp only [Nat.zero_add] at h'
    apply prefixByte pre h' n.isLt
    · intro _ eq
      have tl : (prefixBytes.take n.val).length = n.val := by simp [Nat.min_eq_left (Nat.le_of_lt n.isLt)]
      simp only [bs, ScanPiece.bytes, List.getElem!_eq_getElem?_getD, List.getElem?_append_right
        (Nat.le_of_eq tl), tl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at eq
      exact (ne (eq.symm.trans (by simp))).elim
    · exact fun _ _ _ _ out => vfExitDone pre out (fun _ post => post)
    · intro e
      omega

end ProvableZdr.Llama2c.Musl.Fmt.Scan
