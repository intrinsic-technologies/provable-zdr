import ProvableZdr.Mallocng.AllocSlot.InitHeader

/-! The common head of the publication path, from either backing source through taking index zero. -/
namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective NumDisjoint KeptBytes StepsLe)

theorem InitKeeps.trans {v w u : Regs} (a : InitKeeps v w) (b : InitKeeps w u) : InitKeeps v u :=
  fun i hi n0 n1 n2 n3 n12 n19 => (b i hi n0 n1 n2 n3 n12 n19).trans (a i hi n0 n1 n2 n3 n12 n19)

theorem InitKeeps.word {v w : Regs} (h : InitKeeps v w) (i : Nat) (hi : i < Reg.count := by decide)
    (n0 : i ≠ 0 := by decide) (n1 : i ≠ 1 := by decide) (n2 : i ≠ 2 := by decide)
    (n3 : i ≠ 3 := by decide) (n12 : i ≠ 12 := by decide) (n19 : i ≠ 19 := by decide) :
    word w i hi = word v i hi := congrArg (Value.get 64) (h i hi n0 n1 n2 n3 n12 n19)

def groupInitOutput (m : KernelData) (g : Meta) : KernelData :=
  takeNewStore (maskStore (initGroupStore m g) g) g

/-- Reads from the old metadata and group header that matter to the packed stores. -/
structure InitValues (m : KernelData) (g : Meta) : Prop where
  next : memLoad m (g.addr + 8) 64 = 0
  avail : g.avail = (2 : BitVec 32) <<< g.activeIdx - 1
  freed : g.freed = (2 : BitVec 32) <<< g.lastIdx - g.avail - 1
  active : g.activeByte = BitVec.ofNat 8 g.activeIdx ||| (memLoad m (g.group + 8) 8 &&& 224)
  packed : g.word.setWidth 16 = BitVec.ofNat 16 g.lastIdx ||| 32 ||| (BitVec.ofNat 16 g.sc <<< 6) |||
    (memLoad m (g.addr + 32) 16 &&& 61440)

private theorem init_reads {m g} (a : InitArea m g) (inj : AllInjective m)
    (usage : NumDisjoint (g.addr,40) (usageAddr g.sc,8) ∧ NumDisjoint (g.group,9) (usageAddr g.sc,8))
    (lowUsage : (usageAddr g.sc).toNat + 8 ≤ Memory.userLimit) :
    (∀ off width : Nat, off + width ≤ 16 ∨ 24 ≤ off ∧ off + width ≤ 40 →
      memLoad (initGroupStore m g) (g.addr + BitVec.ofNat 64 off) (8*width) =
        memLoad m (g.addr + BitVec.ofNat 64 off) (8*width)) ∧
    memLoad (initGroupStore m g) (g.group + 8) 8 = memLoad m (g.group + 8) 8 := by
  let z := memStore m (usageAddr g.sc) (memLoad m (usageAddr g.sc) 64 + BitVec.ofNat 64 (g.lastIdx+1))
  have k : KeptBytes m (initGroupStore m g) [(usageAddr g.sc,8),(g.addr+16,8)] :=
    (KeptBytes.store m _ _).trans (KeptBytes.store z _ _)
  have metaLow := a.metaR.1
  have groupLow := a.groupR.1
  have apart := a.separate
  unfold NumDisjoint at apart usage; dsimp only at apart usage
  have addr : (g.addr + 16).toNat = g.addr.toNat + 16 := toNat_add_small (c := 16) (by unfold Memory.userLimit at metaLow; omega)
  have base : (g.group + 8).toNat = g.group.toNat + 8 := toNat_add_small (c := 8) (by unfold Memory.userLimit at groupLow; omega)
  constructor
  · intro off width site
    have d : (g.addr + BitVec.ofNat 64 off).toNat = g.addr.toNat + off := toNat_add_small (by unfold Memory.userLimit at metaLow; omega)
    apply k.load_disj inj (by omega)
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [NumDisjoint] <;> omega
  · apply k.load_disj inj (by omega)
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [NumDisjoint] <;> omega

private theorem available_after_mask {m g} (a : InitArea m g) (inj : AllInjective m) :
    memLoad (maskStore m g) (g.addr + 24) 32 = g.avail := by
  let z := memStore m (g.addr + 24) g.avail
  have writes : KeptBytes z (maskStore m g) [(g.addr+28,4),(g.group,8)] :=
    (KeptBytes.store z (g.addr+28) g.freed).trans (KeptBytes.store _ g.group g.addr)
  have ww := (a.metaRW 24 4 (by decide)).2
  have now : memLoad z (g.addr + 24) 32 = g.avail := memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ ww
  have low := a.metaR.1
  have groupLow := a.groupR.1
  have apart := a.separate
  unfold NumDisjoint at apart; dsimp only at apart
  have d24 : (g.addr + 24).toNat = g.addr.toNat + 24 := toNat_add_small (c := 24) (by unfold Memory.userLimit at low; omega)
  have d28 : (g.addr + 28).toNat = g.addr.toNat + 28 := toNat_add_small (c := 28) (by unfold Memory.userLimit at low; omega)
  refine (writes.load_disj (inj.of_space (KeptBytes.store m (g.addr+24) g.avail).space) (by omega) ?_).trans now
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp only [NumDisjoint] <;> omega

/-- Blocks 69–71 execute the common initialization of a fresh group in at most
48 lifted steps. The next block checks the other link and publishes the singleton. -/
theorem newGroup_init {E H} (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (g : Meta)
    (mem : HeapMem E m H) (inj : AllInjective m) (a : InitArea m g) (vals : InitValues m g)
    (usage : NumDisjoint (g.addr,40) (usageAddr g.sc,8) ∧ NumDisjoint (g.group,9) (usageAddr g.sc,8))
    (code : E.code = image.code) (cls : g.sc < 48) (last : g.lastIdx < 32) (active : g.activeIdx ≤ g.lastIdx)
    (ctx : word v 15 = ctxAddr) (cls12 : word v 12 = BitVec.ofNat 64 g.sc) (cls14 : word v 14 = BitVec.ofNat 64 g.sc)
    (ptr : word v 5 = g.addr) (base : word v 6 = g.group)
    (count : word v 2 = BitVec.ofNat 64 (g.lastIdx+1)) (count3 : word v 3 = BitVec.ofNat 64 (g.lastIdx+1))
    (act : word v 7 = BitVec.ofNat 64 g.activeIdx) (endIdx : word v 8 = BitVec.ofNat 64 g.lastIdx) :
    ∃ w, StepsLe image 48 (blk 69 Fn.alloc_slot.b69 v m s) (blk 73 Fn.alloc_slot.b73 w (groupInitOutput m g) s) ∧
      InitKeeps v w := by
  let first := initGroupStore m g
  let second := maskStore first g
  let z := memStore m (usageAddr g.sc) (memLoad m (usageAddr g.sc) 64 + BitVec.ofNat 64 (g.lastIdx+1))
  have k : KeptBytes m first [(usageAddr g.sc,8),(g.addr+16,8)] :=
    (KeptBytes.store m _ _).trans (KeptBytes.store z _ _)
  have w16 : Writable image.code m (g.addr+16) 8 := (a.metaRW 16 8 (by decide)).2
  have after16 : Writable image.code z (g.addr+16) 8 := w16.memStore _ _
  have back : memLoad first (g.addr+16) 64 = g.group := memLoad_memStore_kernel image.code z _ (by decide) (by decide) _ after16
  obtain ⟨u, s69, all, available, lastWord, scWord, k69⟩ := b69_init v m s g mem code cls last active ctx cls12 cls14
    ptr base count count3 act endIdx w16
  have inj1 := inj.of_space k.space
  obtain ⟨y, s70, gp, gb, idxWord, packed, k70⟩ := b70_init u first s g (a.kept k) inj1
    ((k69.word 5).trans ptr) ((k69.word 6).trans base) back (available.trans vals.avail.symm)
    (by rw [all, vals.freed])
  have mask := maskStore_kept first g
  have kept1 := maskStore_reads (a.kept k) inj1
  have ub : ∀ i, i < 48 → (usageAddr i).toNat + 8 ≤ Memory.userLimit := by decide
  have kept0 := init_reads a inj usage (ub _ cls)
  have next : memLoad second (g.addr+8) 64 = 0 :=
    ((kept1.1 8 8 (.inl (by decide))).trans (kept0.1 8 8 (.inl (by decide)))).trans vals.next
  have old16 : memLoad second (g.addr+32) 16 = memLoad m (g.addr+32) 16 :=
    (kept1.1 32 2 (.inr ⟨by decide,by decide⟩)).trans (kept0.1 32 2 (.inr ⟨by decide,by decide⟩))
  have oldByte : (word y 2).setWidth 8 = memLoad m (g.group+8) 8 := gb.trans kept0.2
  have idx : (word y 0).setWidth 32 = (BitVec.ofNat 64 g.activeIdx).setWidth 32 &&& 31 := by
    rw [idxWord, k69.word 7, act]
  have activeBits (i : Nat) (le : i < 32) : (((BitVec.ofNat 64 i).setWidth 32) &&& 31).setWidth 8 = BitVec.ofNat 8 i :=
    (by revert i; decide)
  have activeMerge (x b : BitVec 32) : (x ||| b &&& 4294967264).setWidth 8 = x.setWidth 8 ||| b.setWidth 8 &&& 224 := by simp
  have activeValue : ((word y 0).setWidth 32 ||| (word y 2).setWidth 32 &&& 4294967264).setWidth 8 = g.activeByte := by
    rw [activeMerge, idx, activeBits _ (by omega), vals.active, ← oldByte]
    simp
  have flags : (word y 3).setWidth 16 = BitVec.ofNat 16 g.lastIdx ||| 32 ||| (BitVec.ofNat 16 g.sc <<< 6) := by
    have eq := congrArg (BitVec.setWidth 16) (packed.trans (by rw [lastWord, scWord]))
    simpa [BitVec.setWidth_ofNat_of_le (by decide : 16 ≤ 32)] using eq
  obtain ⟨w, s71, k71⟩ := b71_init y second s g ((a.kept k).kept mask) (inj1.of_space mask.space)
    ((k70.word 5).trans ((k69.word 5).trans ptr)) gp (available_after_mask (a.kept k) inj1) next activeValue
    (by rw [flags, old16, vals.packed])
  exact ⟨w, (((StepsLe.blockAt (n := 16) func_alloc_slot s69 (by decide)).trans
    (StepsLe.blockAt (n := 16) func_alloc_slot s70 (by decide))).trans
    (StepsLe.blockAt (n := 16) func_alloc_slot s71 (by decide))), (k69.trans k70).trans k71⟩

end ProvableZdr.Mallocng.AllocSlot
