import ProvableZdr.Mallocng.Launch
import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfDry
import ProvableZdr.Llama2c.Musl.Fmt.Print.Wrappers
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDryRoom

/-! Pure dry-pass and rodata-preservation lemmas needed by the `b25` formatter
    proofs, separated from `FailedFormat` (whose transitive imports `ReopenSite`
    and `HeaderExitKernel` are broken on base `382948767`). -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Musl.Stdio.Formats Musl.Stdio.Vfprintf Img Llama2c.Calls Mallocng

theorem imageAfterWrites {m k W} (image : RodataAtLaunch m) (fr : KeptBytes m k W)
    (above : ∀ r ∈ W, 0x415de8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit) :
    RodataAtLaunch k := by
  refine ⟨fun a n lo hi => fr.readable (image.access _ _ lo hi), ?_, image.inj.of_space fr.space⟩
  intro a lo hi
  apply Eq.trans _ (image.byte a lo hi)
  have bound : a.toNat + 1 ≤ Memory.userLimit :=
    Nat.le_trans (by omega : a.toNat + 1 ≤ 0x415de8) (by decide)
  apply fr.bytes _ (by omega)
  intro r hr
  exact image.inj.apart bound (above r hr).2
    (.inl (by change a.toNat + 1 ≤ r.1.toNat; have := (above r hr).1; omega))

theorem checkpointDryRoom {outer c : Call} {above} (child : Print.Child outer true c)
    (w : Window c.mem c.rsp 1984 above) (top : 40 ≤ above) (align : c.rsp.toNat % 16 = 8) :
    DryRoom c := by
  have first : types c = c.rsp - 344 := by unfold types base; bv_omega
  have second : base c + 80 = c.rsp - 328 := by unfold base; bv_omega
  have copyAt : copy c = c.rsp - 368 := by unfold copy base; bv_omega
  have src : Vfprintf.source c = c.rsp + 16 := by
    rw [Vfprintf.source, child.varargs, child.stack]; change outer.rsp - 208 = outer.rsp - 224 + 16; bv_omega
  have sn : (Vfprintf.source c).toNat = c.rsp.toNat + 16 := by
    rw [src]; exact toNat_add_ofNat w.high (by omega : 16 < above)
  have tail : (Vfprintf.source c + 16).toNat = c.rsp.toNat + 32 := by
    rw [src, BitVec.add_assoc]; exact toNat_add_ofNat w.high (by omega : 32 < above)
  have headRead : Readable c.mem (Vfprintf.source c) 16 := w.read.sub (by rw [w.base, sn]; omega)
    (by rw [w.base, sn]; have := w.low; omega)
  have tailRead : Readable c.mem (Vfprintf.source c + 16) 8 := w.read.sub (by rw [w.base, tail]; omega)
    (by rw [w.base, tail]; have := w.low; omega)
  have away (x : Range) (last : x.1.toNat + x.2 ≤ c.rsp.toNat) :
      Apart c.mem (Vfprintf.source c) 16 x.1 x.2 ∧ Apart c.mem (Vfprintf.source c + 16) 8 x.1 x.2 := by
    have limit : x.1.toNat + x.2 ≤ Memory.userLimit :=
      Nat.le_trans last (Nat.le_trans (Nat.le_add_right ..) w.high)
    exact ⟨w.injective.apart headRead.1 limit (.inr (by change x.1.toNat + x.2 ≤ (Vfprintf.source c).toNat; omega)),
      w.injective.apart tailRead.1 limit (.inr (by change x.1.toNat + x.2 ≤ (Vfprintf.source c + 16).toNat; omega))⟩
  have below (k n : Nat) (h : k ≤ 1984) (size : n ≤ k) : (c.rsp - BitVec.ofNat 64 k).toNat + n ≤ c.rsp.toNat := by
    rw [w.at_ h]; have := w.low; omega
  refine ⟨w.room c rfl rfl (by decide) (by omega), ?_, ?_, first ▸ w.writeAt (k := 344) (by decide) (by decide),
    second ▸ w.writeAt (k := 328) (by decide) (by decide), copyAt ▸ w.writeAt (k := 368) (by decide) (by decide),
    headRead, tailRead, ?_, ?_⟩
  · have atFirst : (types c).toNat = c.rsp.toNat - 344 :=
      (congrArg BitVec.toNat first).trans (w.at_ (k := 344) (by decide))
    rw [atFirst]; have := w.low; omega
  · have atSecond : (base c + 80).toNat = c.rsp.toNat - 328 :=
      (congrArg BitVec.toNat second).trans (w.at_ (k := 328) (by decide))
    rw [atSecond]; have := w.low; omega
  · intro x member; apply away
    rcases List.mem_append.mp member with reg | local_
    · obtain ⟨⟨i, z⟩, mem, rfl⟩ := List.mem_map.mp reg
      apply below (8 * i.val) 8 (by have := i.isLt; omega)
      simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h | h | h <;> cases h <;> decide
    · simp only [typeWrites, List.mem_cons, List.not_mem_nil, or_false] at local_
      rcases local_ with rfl | rfl | rfl
      · change (types c).toNat + 16 ≤ _; rw [first]; exact below 344 16 (by decide) (by decide)
      · change (base c + 96).toNat + 8 ≤ _; rw [show base c + 96 = c.rsp - 312 by unfold base; bv_omega]
        exact below 312 8 (by decide) (by decide)
      · change (base c + 80).toNat + 16 ≤ _; rw [second]; exact below 328 16 (by decide) (by decide)
  · apply (away (copy c, 16) _).2
    change (copy c).toNat + 16 ≤ _; rw [copyAt]; exact below 368 16 (by decide) (by decide)

private theorem literalBytes : ∀ i : Fin 23, romByte (0x413013 + i.val) =
    (PrintTemplate.checkpoint.bytes ++ [0]).getD i.val 0 := by decide +kernel

private theorem textInImage {m : KernelData} (image : RodataAtLaunch m) :
    CString m 0x413013 PrintTemplate.checkpoint.bytes := by
  refine ⟨by decide +kernel, image.access _ _ (by decide) (by decide +kernel), ?_⟩
  intro i bound
  have length : (PrintTemplate.checkpoint.bytes ++ [0]).length = 23 := by decide +kernel
  have small : i < 23 := length ▸ bound
  let p : Ptr := 0x413013
  have addr : (p + BitVec.ofNat 64 i).toNat = 0x413013 + i := toNat_add_ofNat (n := 23) (a := p) (by decide) small
  have byte := image.byte (p + BitVec.ofNat 64 i) (by omega) (by omega)
  rw [addr, literalBytes ⟨i, small⟩, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound] at byte
  simpa [p, memLoad] using congrArg UInt8.toBitVec byte

theorem checkpointDryMemory {vf core : Call} {above} (w : Window vf.mem vf.rsp 1984 above)
    (base : 0x419000 ≤ vf.rsp.toNat - 1984) (image : RodataAtLaunch vf.mem)
    (fmt : word vf.args 6 = 0x413013) (child : Vfprintf.CoreChild vf core 0)
    (mem : core.mem = Vfprintf.dryMem vf) : Musl.Fmt.Print.DryMemory .checkpoint core := by
  let b := vf.rsp - BitVec.ofNat 64 808
  have sp : vf.rsp = b + 808#64 := by dsimp [b]; bv_omega
  have bn : b.toNat = vf.rsp.toNat - 808 := w.at_ (k := 808) (by decide)
  have frame : KeptBytes vf.mem core.mem (Vfprintf.dryWrites vf) := mem ▸ Vfprintf.dryFrame vf
  have view := w.of_space frame.space
  have cap : b.toNat + 808 ≤ Memory.userLimit := Nat.le_trans
    (show b.toNat + 808 ≤ vf.rsp.toNat by rw [bn]; have := w.low; omega)
    (Nat.le_trans (Nat.le_add_right ..) w.high)
  have ro := imageAfterWrites image frame (by
    intro r member; obtain ⟨i, addr, _, top, pos⟩ := Musl.Fmt.Print.vfDryRange sp member
    have rn : r.1.toNat = b.toNat + i :=
      (congrArg BitVec.toNat addr).trans (toNat_add_ofNat cap (by omega : i < 808))
    rw [rn, bn]; have := w.low; have := w.high; omega)
  let k := Musl.Fmt.Print.coreBase core
  have addr : k = vf.rsp - BitVec.ofNat 64 744 := by
    dsimp only [k, Musl.Fmt.Print.coreBase]
    rw [child.sp]; unfold Vfprintf.coreSlot Vfprintf.base; bv_omega
  have kn : k.toNat = vf.rsp.toNat - 744 := (congrArg BitVec.toNat addr).trans (w.at_ (k := 744) (by decide))
  have region : Musl.Fmt.Region core.mem k 336 :=
    ⟨addr ▸ view.readAt (k := 744) (by decide) (by omega), addr ▸ view.writeAt (k := 744) (by decide) (by decide),
      fun a b _ _ ne cell => view.injective a b trivial trivial ne cell⟩
  have away (p : Ptr) (n : Nat) (hi : p.toNat + n ≤ 0x415de8) : Apart core.mem p n k 328 := by
    apply view.injective.apart (Nat.le_trans hi (by decide))
      (Nat.le_trans (Nat.add_le_add_left (by decide : 328 ≤ 336) _) region.low)
    left; change p.toNat + n ≤ k.toNat; omega
  have form := child.format.trans fmt
  refine ⟨region, ?_, ?_⟩
  · rw [form]; exact ⟨textInImage ro, away _ _ (by decide +kernel)⟩
  · change Musl.Fmt.Print.DryTable core k .pointer
    let t := Musl.Fmt.Print.stateWord .pointer
    refine ⟨⟨ro.access _ _ (by decide) (by decide), ?_, ?_⟩⟩
    · have value : romLoad t.addr.toNat (8 * t.size) = t.value := by dsimp only [t]; decide +kernel
      exact (ro.load t.addr (8 * t.size) (by decide) (by decide)).trans value
    · intro r member; obtain rfl := List.mem_singleton.mp member
      exact away t.addr t.size (by decide)

end ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24
