import ProvableZdr.Mallocng.Malloc.SizeReads

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective KeptBytes StepsLe)

theorem SizeKeeps.trans {v w u : Regs} (a : SizeKeeps v w) (b : SizeKeeps w u) : SizeKeeps v u :=
  fun i hi i1 i2 i12 zf sf of_ => (b i hi i1 i2 i12 zf sf of_).trans (a i hi i1 i2 i12 zf sf of_)

theorem SizeKeeps.word {v w : Regs} (h : SizeKeeps v w) (i : Nat) (hi : i < Reg.count := by decide)
    (i1 : i ≠ 1 := by decide) (i2 : i ≠ 2 := by decide) (i12 : i ≠ 12 := by decide)
    (zf : i ≠ 19 := by decide) (sf : i ≠ 20 := by decide) (of_ : i ≠ 21 := by decide) :
    word w i hi = word v i hi := congrArg (Value.get 64) (h i hi i1 i2 i12 zf sf of_)

def sizeByte (idx : BitVec 8) (n : Nat) : BitVec 8 :=
  (idx &&& 31) + BitVec.ofNat 8 (32 * min n 5)

def setSizeStore (m : KernelData) (p end_ : BitVec 64) (idx : BitVec 8) (off : BitVec 16) (r : Nat) : KernelData :=
  memStore (tailStore (slotHeader m p idx off) end_ r) (p-3) (sizeByte idx r)

private theorem mergeByte (x y : BitVec 64) :
    ((x.setWidth 32 &&& 31) + y.setWidth 32).setWidth 8 = (x.setWidth 8 &&& 31) + y.setWidth 8 := by
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp

/-- The release malloc's complete in-band size stores. The zero-, short- and
extended-reserve cases converge at the epilogue with the encoded size at p−3. -/
theorem setSize_run (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (p base end_ : BitVec 64)
    (r : Nat) (idx : BitVec 8) (off : BitVec 16) (inj : AllInjective m)
    (lo : 4 ≤ p.toNat) (high : end_.toNat ≤ Memory.userLimit) (room : p.toNat+r ≤ end_.toNat) (bounded : r < 2^31)
    (ptr : word v 0 = p) (stop : word v 6 = end_) (index : (word v 12).setWidth 8 = idx)
    (backR : Readable m (word v 15+16) 8) (back : memLoad m (word v 15+16) 64 = base)
    (offset : ((p-base-16) >>> 4).setWidth 16 = off)
    (reserve : (end_-p).setWidth 32 - (word v 5).setWidth 32 = BitVec.ofNat 32 r)
    (rd : Readable m (p-3) 1) (w8 : Writable image.code m (p-3) 1) (w16 : Writable image.code m (p-2) 2)
    (nul : 0 < r → Writable image.code m (end_-BitVec.ofNat 64 r) 1)
    (ext : 5 ≤ r → Writable image.code m (end_-4) 4 ∧ Writable image.code m (end_-5) 1) :
    ∃ w, StepsLe image 64 (blk 66 Fn.__libc_malloc_impl.b66 v m st)
      (blk 70 Fn.__libc_malloc_impl.b70 w (setSizeStore m p end_ idx off r) st) ∧ SizeKeeps v w := by
  let h := slotHeader m p idx off
  let t := tailStore h end_ r
  have kh := slotHeader_kept m p idx off
  have kt := tailStore_kept h end_ r
  have injh := inj.of_space kh.space
  have old := slotHeader_index (idx := idx) (off := off) inj lo w8 w16.1
  have tag : memLoad t (p-3) 8 = idx := (tailStore_index injh lo room high).trans old
  obtain ⟨a,step66,zero,r2,idx12,ka⟩ := b66_header v m st p base end_ _ idx off ptr stop index backR back offset reserve w8 w16
  have r32 : (word a 2).setWidth 32 = BitVec.ofNat 32 r := by rw [r2]; simp
  have zeroIff : BitVec.ofNat 32 r = 0 ↔ r = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]; change r%4294967296=0 ↔ r=0; omega
  have join (u : Regs) (pU : word u 0 = p) (byte : (word u 12).setWidth 8 = idx)
      (amount : (word u 1).setWidth 8 = BitVec.ofNat 8 (32 * min r 5)) :=
    b69_packed u t st p (sizeByte idx r) pU (by rw [mergeByte, byte, amount]; rfl) (kt.writable (kh.writable w8))
  by_cases no : r = 0
  · rw [ite_eq_left (zeroIff.mpr no)] at step66
    have empty : t = h := by simp [t,tailStore,no]
    obtain ⟨w,step69,kw⟩ := join a ((ka.word 0).trans ptr) ((congrArg (BitVec.setWidth 8) idx12).trans index)
      (by rw [zero,no]; decide)
    change _ = Thread.Outcome.next (blk 69 Fn.__libc_malloc_impl.b69 a h st) at step66
    rw [← empty] at step66
    exact ⟨w, ((StepsLe.blockAt (n:=16) func_malloc step66 (by decide)).trans
      (StepsLe.blockAt (n:=8) func_malloc step69 (by decide))).mono (by decide), ka.trans kw⟩
  · rw [ite_eq_right (fun e => no (zeroIff.mp e))] at step66
    let z := memStore h (end_-BitVec.ofNat 64 r) (0 : BitVec 8)
    have kz : KeptBytes h z [(end_-BitVec.ofNat 64 r,1)] := .store _ _ _
    obtain ⟨b,step67,br,kb⟩ := b67_terminate a h st end_ r bounded ((ka.word 6).trans stop) r32 (kh.writable (nul (by omega)))
    have pp := ((ka.trans kb).word 0).trans ptr
    by_cases large : 5 ≤ r
    · rw [ite_eq_left large] at step67
      have tEq : t = extendedReserve z end_ (BitVec.ofNat 32 r) := by simp [t,tailStore,no,large,z]
      have rights := ext large
      obtain ⟨d,step71,code,load_,kd⟩ := b71_extended b z st p end_ _ pp (((ka.trans kb).word 6).trans stop) br
        (kz.writable (kh.writable rights.1)) (kz.writable (kh.writable rights.2)) (kz.readable (kh.readable rd))
      rw [← tEq] at load_ step71
      obtain ⟨w,step69,kw⟩ := join d ((kd.word 0).trans pp) (load_.trans tag) (by rw [Nat.min_eq_right large,code]; decide)
      exact ⟨w, ((((StepsLe.blockAt (n:=16) func_malloc step66 (by decide)).trans
        (StepsLe.blockAt (n:=8) func_malloc step67 (by decide))).trans
        (StepsLe.blockAt (n:=8) func_malloc step71 (by decide))).trans
        (StepsLe.blockAt (n:=8) func_malloc step69 (by decide))).mono (by decide), ((ka.trans kb).trans kd).trans kw⟩
    · rw [ite_eq_right large] at step67
      have tEq : t = z := by simp [t,tailStore,no,large,z]
      obtain ⟨d,step68,code,load_,kd⟩ := b68_short b z st p _ pp br (kz.readable (kh.readable rd))
      change _ = Thread.Outcome.next (blk 68 Fn.__libc_malloc_impl.b68 b z st) at step67
      rw [← tEq] at load_ step68 step67
      have short (j : Nat) (h : j < 5) : ((BitVec.ofNat 32 j <<< 5).setWidth 8) = BitVec.ofNat 8 (32 * j) := by revert j; decide
      have amount : (word d 1).setWidth 8 = BitVec.ofNat 8 (32 * min r 5) := by
        rw [Nat.min_eq_left (by omega)]
        have bits := congrArg (BitVec.setWidth 8) code
        simpa [short r (by omega)] using bits
      obtain ⟨w,step69,kw⟩ := join d ((kd.word 0).trans pp) (load_.trans tag) amount
      exact ⟨w, ((((StepsLe.blockAt (n:=16) func_malloc step66 (by decide)).trans
        (StepsLe.blockAt (n:=8) func_malloc step67 (by decide))).trans
        (StepsLe.blockAt (n:=8) func_malloc step68 (by decide))).trans
        (StepsLe.blockAt (n:=8) func_malloc step69 (by decide))).mono (by decide), ((ka.trans kb).trans kd).trans kw⟩

end ProvableZdr.Mallocng.Malloc
