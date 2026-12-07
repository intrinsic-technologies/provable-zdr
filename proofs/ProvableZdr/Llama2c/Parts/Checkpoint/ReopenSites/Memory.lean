import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Open

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Llama2c.Calls Llama2c.ReadCheckpoint Musl.Stdio
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- Static memory below errno, plus the two pieces of the caller frame
    separated by the fd field. -/
def protectedAt (base : Ptr) (addr n : Nat) : Prop :=
  addr+n ≤ 0x4180ac ∨
    (base.toNat+8 ≤ addr ∧ addr+n ≤ base.toNat+464) ∨
    (base.toNat+468 ≤ addr ∧ addr+n ≤ base.toNat+488)

structure View (base : Ptr) (k m : KernelData) : Prop where
  space : Memory.space m = Memory.space k
  load : ∀ {p : Ptr} {bits : Nat}, protectedAt base p.toNat (bits/8) →
    memLoad m p bits = memLoad k p bits

theorem View.trans {p k m u} (h : View p k m) (g : View p m u) : View p k u :=
  ⟨g.space.trans h.space,fun sep => (g.load sep).trans (h.load sep)⟩

theorem timerView {p k m} (h : TimersExpired k m) : View p k m :=
  ⟨congrArg (·.getD {}) h.memory.1,fun _ => Musl.memLoad_of_memory h.memory.1 h.memory.2.1 ..⟩

theorem storeView {p : Ptr} {k m W} (h : KeptBytes k m W) (inj : AllInjective k)
    (low : 0x4180ac ≤ p.toNat) (high : p.toNat+488 ≤ Memory.userLimit)
    (writes : ∀ r ∈ W, (r.1.toNat = p.toNat ∧ r.2 = 8) ∨
      (r.1.toNat = p.toNat+464 ∧ r.2 = 4)) : View p k m := by
  refine ⟨h.space,?_⟩
  intro a bits pr
  unfold protectedAt at pr
  apply h.load_disj inj (by omega)
  intro r hr
  have := writes r hr
  change r.1.toNat+r.2 ≤ Memory.userLimit ∧
    (a.toNat+bits/8 ≤ r.1.toNat ∨ r.1.toNat+r.2 ≤ a.toNat)
  omega

theorem returnView {l ds0 H0 c ds x o}
    (h : OpenAt l ds0 H0 c ds x) (ret : RawReopenFrame c o l.ports.model) :
    View c.rsp c.mem o.store := by
  have win := h.raw.frame.window
  have high := win.high
  have low := h.actual.frame.statics.floor
  have base : c.rsp.toNat = (readerSp l ds0).toNat-96 := by
    rw [show c.rsp = _ from h.regs.rsp]
    exact rsp_sub_toNat (k:=96) (by omega)
  have scratch : (c.rsp-128).toNat = c.rsp.toNat-128 := win.at_ (k:=128) (by decide)
  have endScratch : (c.rsp-128).toNat+128 = c.rsp.toNat := by omega
  have staticHigh : 0x4180ac ≤ (c.rsp-128).toNat := by omega
  have errno : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
    change Musl.errnoSlot c.mem (word c.args 53) = _
    rw [h.raw.fs,h.raw.frame.errno]
  refine ⟨ret.space,?_⟩
  intro a bits pr
  unfold protectedAt at pr
  apply memLoad_congr
  intro i hi
  let z := a + BitVec.ofNat 64 i
  have bound : a.toNat+bits/8 ≤ Memory.userLimit := by omega
  have pos : z.toNat = a.toNat+i := toNat_add_ofNat bound hi
  -- A word ending at errno covers each of the four bytes of the TID.
  -- Stack bytes can use an eight-byte word starting at the byte itself.
  let start := if a.toNat+bits/8 ≤ 0x4180ac then min z.toNat (0x4180ac-8) else min z.toNat (c.rsp.toNat+480)
  let lane := BitVec.ofNat 64 start
  have range : start ≤ z.toNat ∧ z.toNat < start+8 ∧ start+8 ≤ Memory.userLimit ∧
      (start+8 ≤ (c.rsp-128).toNat ∨ c.rsp.toNat ≤ start) ∧
      (start+8 ≤ 0x4180ac ∨ 0x4180ac+4 ≤ start) := by
    dsimp only [start]
    split <;> omega
  have natLane : lane.toNat = start := by
    change start % 2^64 = start
    unfold Memory.userLimit at range
    omega
  have eqWord := ret.wordAt lane (by rw [natLane]; exact range.2.2.1)
    (win.injective.apart (by rw [natLane]; exact range.2.2.1)
      (by change (c.rsp-128).toNat+128 ≤ Memory.userLimit; omega)
      (by change lane.toNat+8 ≤ (c.rsp-128).toNat ∨ (c.rsp-128).toNat+128 ≤ lane.toNat
          rw [natLane,endScratch]; exact range.2.2.2.1))
    (by rw [errno]; apply win.injective.apart (by rw [natLane]; exact range.2.2.1) (by decide)
        change lane.toNat+8 ≤ 0x4180ac ∨ 0x4180ac+4 ≤ lane.toNat
        rw [natLane]; exact range.2.2.2.2)
  let j := z.toNat-start
  have idx : j < 8 := by dsimp [j]; omega
  have eqAddr : lane+BitVec.ofNat 64 j = z := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by rw [natLane]; exact range.2.2.1) idx,natLane]
    dsimp [j]; omega
  change memByte o.store z = memByte c.mem z
  rw [←eqAddr]; exact memByte_of_memLoad_eq eqWord j idx

theorem View.shutdown {l : Launch} {base k m} (v : View base k m) (r : ExitReads k)
    (tid : memLoad k 0x4180a8 32 = BitVec.ofNat 32 l.tid.val) :
    ExitReads m ∧ memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val :=
  ⟨⟨⟨Exit.readableOfSpace v.space r.fini.1,(v.load (.inl (by decide))).trans r.fini.2⟩,
     ⟨Exit.readableOfSpace v.space r.weak.1,(v.load (.inl (by decide))).trans r.weak.2⟩,
     ⟨Exit.readableOfSpace v.space r.lock.1,(v.load (.inl (by decide))).trans r.lock.2⟩,
     Exit.readableOfSpace v.space r.tid,Exit.readableOfSpace v.space r.flag⟩,
     (v.load (.inl (by decide))).trans tid⟩

theorem View.stack {p k m} (v : View p k m) (high : p.toNat+488 ≤ Memory.userLimit)
    (i bits : Nat) (lo : 8 ≤ i) (small : i < 488) (sep : i+bits/8 ≤ 464 ∨ 468 ≤ i ∧ i+bits/8 ≤ 488) :
    memLoad m (p+BitVec.ofNat 64 i) bits = memLoad k (p+BitVec.ofNat 64 i) bits := by
  apply v.load
  unfold protectedAt
  rw [toNat_add_ofNat high small]
  omega

theorem View.header {l ds0 p s u} (v : View p s.external u.external)
    (base : p = readerSp l ds0-96) (high : p.toNat+488 ≤ Memory.userLimit)
    (old : parsedHeader l ds0 s) : parsedHeader l ds0 u := by
  obtain ⟨⟨rd,words⟩,cls,group,gval⟩ := old
  refine ⟨⟨Exit.readableOfSpace v.space rd,?_⟩,?_,Exit.readableOfSpace v.space group,
    (v.load (.inl (by decide))).trans gval⟩
  · intro off value mem
    have lim : off ≤ 24 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      omega
    have eqn : readerSp l ds0+104+BitVec.ofNat 64 off = p+BitVec.ofNat 64 (200+off) := by
      rw [base,BitVec.ofNat_add]; bv_omega
    exact (eqn ▸ v.stack high (200+off) 32 (by omega) (by omega) (.inl (by omega))).trans (words _ _ mem)
  · rw [←base] at cls ⊢
    exact (v.stack high 27 8 (by decide) (by decide) (.inl (by decide))).trans cls

end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
