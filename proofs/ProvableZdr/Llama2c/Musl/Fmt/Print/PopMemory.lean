import ProvableZdr.Llama2c.Musl.Fmt.Print.CorePop

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Stdio.Formats

/-- The va_list, register-save slot and relative jump table survive stores
to formatter scratch before the nested pop_arg. -/
theorem PopInput.afterWrites {m m' B ap k i base W} (p : PopInput m B ap k i base)
    (h : KeptBytes m m' W) (listAway : ∀ w∈W, Apart m ap 24 w.1 w.2)
    (regAway : ∀ w∈W, Apart m (base+u64 (8*i.val)) k.width w.1 w.2)
    (tableAway : ∀ w∈W, Apart m k.entry 4 w.1 w.2) :
    PopInput m' B ap k i base ∧ k.load m' (base+u64 (8*i.val))=k.load m (base+u64 (8*i.val)) := by
  obtain ⟨a,off,area⟩ := p.arg
  have at16 := toNat_add_ofNat a.apRead.1 (by decide : 16<24)
  have parts (j n : Nat) (fit : j+n≤24) (pos : j<24) :
      ∀ w∈W, Apart m (ap+u64 j) n w.1 w.2 := by
    have addr := toNat_add_ofNat a.apRead.1 pos
    change (ap+u64 j).toNat=ap.toNat+j at addr
    intro w hw
    apply Apart.symm; apply (listAway w hw).symm.sub a.apRead.1 <;> omega
  have gp : memLoad m' ap 32=memLoad m ap 32 := by
    apply h.load (by have := a.apRead.1; change ap.toNat+4≤_; omega)
    simpa using parts 0 4 (by decide) (by decide)
  have save : memLoad m' (ap+16) 64=memLoad m (ap+16) 64 := by
    apply h.load (by change (ap+u64 16).toNat+8≤_; rw [at16]; have := a.apRead.1; omega)
    exact parts 16 8 (by decide) (by decide)
  have arg : Readable m (base+u64 (8*i.val)) k.width := by simpa only [off,area] using a.slot
  refine ⟨⟨h.readable p.tableRead,(h.load p.tableRead.1 tableAway).trans p.tableVal,
    ⟨⟨i,base,h.readable a.apRead,gp.trans (off ▸ a.gp),save.trans (a.base.trans area),h.readable arg⟩,rfl,rfl⟩,
    h.writable p.update,h.writable p.union,Apart.of_space' h.space p.slotAway,Apart.of_space' h.space p.unionAway,
    Apart.of_space' h.space p.linkUnion,Apart.of_space' h.space p.linkList,h.readable p.linkRead⟩,?_⟩
  cases k with
  | pointer => exact h.load arg.1 regAway
  | int => exact congrArg (BitVec.signExtend 64) (h.load arg.1 regAway)

end ProvableZdr.Llama2c.Musl.Fmt.Print
