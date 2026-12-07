import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSingleton
import ProvableZdr.Llama2c.Musl.Stdio.FreadPrefixInv
import ProvableZdr.Llama2c.Musl.Stdio.FreadModeInv
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileStream
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtell

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations ProvableZdr.Mallocng
open ProvableZdr.Llama2c.Parts.Checkpoint.ReaderFileFrame

/-! ## Fast BitVec arithmetic helpers (avoids `bv_omega` in large contexts) -/

private theorem bvSub {x y : BitVec 64} (hy : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hy)

private theorem bvSubNat {x : BitVec 64} {k : Nat} (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hklt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk x.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]; exact hk)),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]

private theorem bvSubSub {x a b : BitVec 64} (ha : a.toNat ≤ x.toNat) (hb : b.toNat ≤ x.toNat - a.toNat) :
    (x - a - b).toNat = x.toNat - a.toNat - b.toNat := by
  rw [bvSub (by rw [bvSub ha]; exact hb), bvSub ha]

private theorem bvSub80Sub8 (x : BitVec 64) : x - 80 - 8 = x - BitVec.ofNat 64 88 := by
  bv_omega

private theorem bvAddSubCancel (a b c : BitVec 64) : a + b + (c - b) - 1 = a + c - 1 := by
  bv_omega

/-! ## Kernel-state preservation across `Fread.Timer.regularSpec` -/

private structure FreadKernelKeep (k m : KernelData) (inode : FileId) : Prop where
  curSpace : m.currentSpace? = k.currentSpace?
  table : m.currentFileTable? = k.currentFileTable?
  desc : DescriptorIs k 3 (.file inode) → DescriptorIs m 3 (.file inode)

private theorem FreadKernelKeep.refl {k inode} : FreadKernelKeep k k inode :=
  ⟨rfl, rfl, id⟩

private theorem FreadKernelKeep.trans {a b c inode}
    (h1 : FreadKernelKeep a b inode) (h2 : FreadKernelKeep b c inode) :
    FreadKernelKeep a c inode :=
  ⟨h2.curSpace.trans h1.curSpace, h2.table.trans h1.table, fun d => h2.desc (h1.desc d)⟩

private theorem FreadKernelKeep.kept {k m ws inode} (fr : KeptBytes k m ws) :
    FreadKernelKeep k m inode :=
  ⟨keptCurrentSpace fr, keptTable fr, (ReadFile.KernelFrame.kept fr).desc 3 (.file inode)⟩

private theorem FreadKernelKeep.timers {k m inode} (h : TimersExpired k m) :
    FreadKernelKeep k m inode :=
  ⟨h.memory.1, (expiredSelection h).1, descAfterTimers h⟩

private theorem FreadKernelKeep.phase {k m tid inode}
    (p : PhaseChanged k m tid) (cur : k.current = some tid) :
    FreadKernelKeep k m inode :=
  ⟨(p.memory cur).1, Close.phase_table p cur, (ReadFile.KernelFrame.phase p cur).desc 3 (.file inode)⟩

private theorem FreadKernelKeep.data {c k buf size pages raw out inode}
    {f : ReadFileVector.File c k} (d : ReadFile.Data f buf size pages raw out) :
    FreadKernelKeep k out inode := by
  obtain ⟨mid, fr, sel, _⟩ := d.frame
  exact ⟨sel.trans (keptCurrentSpace fr), d.kernelFrame.table, d.kernelFrame.desc 3 (.file inode)⟩

private theorem FreadKernelKeep.readFileTimer {a o rs inode}
    (p : ReadFile.timerSpec.post a o rs) (r : ReadFile.TimerReady a) :
    FreadKernelKeep a.caller.mem o.store inode := by
  obtain ⟨start, nominal, prior, core, late, _⟩ := p
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, cur, inc, _, _, _, _, data, back, actual⟩ := core
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact ((((((FreadKernelKeep.kept (ReadRequest.frame a.caller a.buf)).trans (.timers prior)).trans
    (.phase inc (inc.current.symm.trans cur))).trans (.data data)).trans
    (.phase back (data.current.trans cur))).trans (.kept stores)).trans (.timers late)

private theorem FreadKernelKeep.history {c n m log inode}
    (past : Fread.Timer.History c n m log) : FreadKernelKeep c.mem m inode := by
  induction past with
  | start initial => exact .kept initial.frame
  | next _ step _ ih =>
    obtain ⟨o, mode, _, _, child⟩ := step.oriented
    have cb := FreadKernelKeep.readFileTimer (inode := inode) step.result step.ready
    rw [child.memory] at cb
    exact ((ih.trans (.kept mode.frame)).trans (.kept (KeptBytes.store ..))).trans cb

private theorem FreadKernelKeep.regular {c o log inode}
    (post : Fread.Timer.regularSpec.post c o log) : FreadKernelKeep c.mem o.store inode := by
  obtain ⟨nominal, _, res, _, late, _⟩ := post
  refine (?_ : FreadKernelKeep c.mem nominal.store inode).trans (.timers late)
  cases res with
  | full hist _ => exact FreadKernelKeep.history hist
  | sticky hist _ stopped _ =>
    obtain ⟨_, mode, _, store⟩ := stopped
    rw [store]; exact (FreadKernelKeep.history hist).trans (.kept mode.frame)
  | stopped hist _ step _ store _ =>
    rw [store]
    obtain ⟨o', mode, _, _, child⟩ := step.oriented
    have cb := FreadKernelKeep.readFileTimer (inode := inode) step.result step.ready
    rw [child.memory] at cb
    exact (((FreadKernelKeep.history hist).trans (.kept mode.frame)).trans
      (.kept (KeptBytes.store ..))).trans cb

/-! ## `FileRep` and `Linked` preservation across `Fread.Timer.regularSpec` -/

private structure FreadGeom (l : Launch) (ds0 : List Decision) (fp : BitVec 64) (H : HeapState)
    (c : Call) : Prop where
  g : ReaderGeom l ds0 fp H c.mem
  file : Fread.fp c = fp
  rsp : c.rsp = readerSp l ds0 - 96
  fs : word c.args 53 = 0x418078
  tlsRd : Readable c.mem 0x418078 8
  tlsVal : memLoad c.mem 0x418078 64 = 0x418078
  dest :
    ((readerSp l ds0 - 4096).toNat ≤ (Fread.dst c).toNat ∧
      (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 - 48).toNat) ∨
    ((readerSp l ds0 + 104).toNat ≤ (Fread.dst c).toNat ∧
      (Fread.dst c).toNat + (Fread.size c).toNat ≤ (readerSp l ds0 + 392).toNat)

namespace FreadGeom

variable {l : Launch} {ds0 : List Decision} {fp : BitVec 64} {H : HeapState} {c : Call}

private theorem errnoEq (h : FreadGeom l ds0 fp H c) :
    Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
  change memLoad c.mem (word c.args 53) 64 + 0x34 = 0x4180ac
  rw [h.fs, h.tlsVal]; decide

private theorem rspSubBounds (h : FreadGeom l ds0 fp H c) {k len : Nat}
    (hk : k ≤ 3900) (hlen : len ≤ k + 48) :
    (readerSp l ds0 - 4096).toNat ≤ (c.rsp - BitVec.ofNat 64 k).toNat ∧
    (c.rsp - BitVec.ofNat 64 k).toNat + len ≤ (readerSp l ds0 - 48).toNat := by
  have spLo := h.g.spLo; have s4096 := h.g.spSub4096; have s48 := h.g.spSub48
  have h96 : (96 : BitVec 64).toNat = 96 := rfl
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h.rsp, bvSubSub (by omega) (by omega), h96, hkNat]
  omega

private theorem stackWithin (h : FreadGeom l ds0 fp H c) {w : Range}
    (hw : ((readerSp l ds0 - 4096).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 + 392).toNat)) :
    Within w (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l) := by
  have := h.g.spLo; have := h.g.spHi; have := h.g.spSub4096; have := h.g.spSub48
  have := h.g.spAdd104; have := h.g.spAdd392
  have := h.g.stackBotLe; have := h.g.spTopLeStackTop; have := h.g.stackBotLeTop
  change (BitVec.ofNat 64 (readerStackBot l)).toNat ≤ w.1.toNat ∧
    w.1.toNat + w.2 ≤ (BitVec.ofNat 64 (readerStackBot l)).toNat + (readerStackTop l - readerStackBot l)
  rw [h.g.stackBotNat]
  rcases hw with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega

private theorem fpDisjStackRange (h : FreadGeom l ds0 fp H c) {w : Range}
    (hw : ((readerSp l ds0 - 4096).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 + 392).toNat)) :
    NumDisjoint (fp, allocationBytes) w :=
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.stackWithin hw) h.g.fpDisjStack

private theorem fpDisjErrno (h : FreadGeom l ds0 fp H c) :
    NumDisjoint (fp, allocationBytes) (0x4180ac, 4) :=
  NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (by unfold Within; decide) h.g.fpDisjData

private theorem dstLow (h : FreadGeom l ds0 fp H c) :
    (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit := by
  have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have := h.g.spHi; have := h.g.spSub48; have := h.g.spAdd392
  rcases h.dest with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega

private theorem writesOk (h : FreadGeom l ds0 fp H c) :
    ∀ w ∈ Basic.Frame.freadWrites c, ReaderCallWrite l ds0 fp w := by
  intro w hw
  simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact .inl (h.rspSubBounds (k := 256) (len := 256) (by decide) (by decide))
  · rw [h.file]; exact .inr (.inr (.inr rfl))
  · rcases h.dest with h1 | h2
    · exact .inl h1
    · exact .inr (.inl h2)
  · rw [h.errnoEq]; exact .inr (.inr (.inl rfl))

private theorem fpOffNat (h : FreadGeom l ds0 fp H c) {off : Nat} (hOff : off < allocationBytes) :
    (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off :=
  toNat_add_ofNat h.g.fpLow hOff

private theorem classifyBufferRegion (h : FreadGeom l ds0 fp H c) {a : Fread.Region}
    (ha : a ∈ Fread.bufferWrites) :
    ((a = .pos ∨ a = .mode) ∧ Within (a.range c) (fp, allocationBytes)) ∨
    (((readerSp l ds0 - 4096).toNat ≤ (a.range c).1.toNat ∧
      (a.range c).1.toNat + (a.range c).2 ≤ (readerSp l ds0 - 48).toNat) ∨
    ((readerSp l ds0 + 104).toNat ≤ (a.range c).1.toNat ∧
      (a.range c).1.toNat + (a.range c).2 ≤ (readerSp l ds0 + 392).toNat)) := by
  have tk : (Fread.takeCount c).toNat ≤ (Fread.size c).toNat := by
    unfold Fread.takeCount; rw [Fread.clipped_length]; exact Nat.min_le_right ..
  simp only [Fread.bufferWrites, Fread.initialRegions, Fread.savedRegions, Fread.copyRegions,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl (h.rspSubBounds (k := 8) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 16) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 24) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 32) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 40) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 48) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 68) (len := 4) (by decide) (by decide)))
  · left; refine ⟨.inr rfl, ?_⟩
    simp only [Fread.Region.range, h.file, Within, allocationBytes, Musl.Stdio.fileBytes, ungetBytes, bufferBytes]
    have h136 : (fp + 136 : BitVec 64).toNat = fp.toNat + 136 := h.fpOffNat (off := 136) (by decide)
    rw [h136]; omega
  · exact .inr (.inl (h.rspSubBounds (k := 64) (len := 8) (by decide) (by decide)))
  · exact .inr (.inl (h.rspSubBounds (k := 80) (len := 8) (by decide) (by decide)))
  · right; simp only [Fread.Region.range]
    rcases h.dest with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · exact .inl ⟨lo, by omega⟩
    · exact .inr ⟨lo, by omega⟩
  · left; refine ⟨.inl rfl, ?_⟩
    simp only [Fread.Region.range, h.file, Within, allocationBytes, Musl.Stdio.fileBytes, ungetBytes, bufferBytes]
    have h8 : (fp + 8 : BitVec 64).toNat = fp.toNat + 8 := h.fpOffNat (off := 8) (by decide)
    rw [h8]; omega

private theorem bufferRegionDisjData (h : FreadGeom l ds0 fp H c) {a : Fread.Region}
    (ha : a ∈ Fread.bufferWrites) :
    (a.range c).1.toNat + (a.range c).2 ≤ Memory.userLimit ∧
    (∀ (p : BitVec 64) (n : Nat), 0x416fa0 ≤ p.toNat → p.toNat + n ≤ 0x4180ac →
      NumDisjoint (p, n) (a.range c)) := by
  rcases h.classifyBufferRegion ha with ⟨_, hSub⟩ | hStk
  · refine ⟨Nat.le_trans hSub.2 h.g.fpLow, fun p n pLo pHi => ?_⟩
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub
      (h.g.writeDisjData pLo pHi (.inr (.inr (.inr rfl))))
  · have hW : ReaderCallWrite l ds0 fp (a.range c) := hStk.elim .inl (fun x => .inr (.inl x))
    exact ⟨h.g.writeLow hW, fun p n pLo pHi => h.g.writeDisjData pLo pHi hW⟩

private theorem retained (h : FreadGeom l ds0 fp H c) :
    Fread.Retained c [⟨fp, .checkpoint⟩] := by
  refine ⟨?_, ?_⟩
  · intro r hr w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    have rBounds : 0x416fa0 ≤ r.1.toNat ∧ r.1.toNat + r.2 / 8 ≤ 0x4180ac := by
      simp only [Refill.globalWords, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have rLow : r.1.toNat + r.2 / 8 ≤ Memory.userLimit := by
      have : (0x4180ac : Nat) ≤ Memory.userLimit := by decide
      omega
    exact h.g.inj.apart rLow (h.bufferRegionDisjData ha).1
      ((h.bufferRegionDisjData ha).2 _ _ rBounds.1 rBounds.2)
  · intro p hp a ha cond
    have pStatic (pLo : 0x416fa0 ≤ p.toNat) (pHi : p.toNat + Musl.Stdio.fileBytes ≤ 0x4180ac) :
        Apart c.mem p Musl.Stdio.fileBytes (a.range c).1 (a.range c).2 := by
      have pLow : p.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by
        have : (0x4180ac : Nat) ≤ Memory.userLimit := by decide
        omega
      exact h.g.inj.apart pLow (h.bufferRegionDisjData ha).1
        ((h.bufferRegionDisjData ha).2 _ _ pLo pHi)
    rcases hp with rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · exact pStatic (by decide) (by decide)
    · exact pStatic (by decide) (by decide)
    · exact pStatic (by decide) (by decide)
    · obtain rfl := List.mem_singleton.mp hf
      have hNotPM : a ≠ .pos ∧ a ≠ .mode := cond.resolve_left (fun ne => ne h.file.symm)
      rcases h.classifyBufferRegion ha with ⟨hPM, _⟩ | hStk
      · rcases hPM with rfl | rfl
        · exact (hNotPM.1 rfl).elim
        · exact (hNotPM.2 rfl).elim
      · have fpFileLow : fp.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by
          have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
        have hSubFp : Within (fp, Musl.Stdio.fileBytes) (fp, allocationBytes) :=
          ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
        exact h.g.inj.apart fpFileLow (h.bufferRegionDisjData ha).1
          (NumDisjoint.within hSubFp ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.fpDisjStackRange hStk))

private theorem fpLinkDisjRange (h : FreadGeom l ds0 fp H c) {off : Nat}
    (hOff : off = 104 ∨ off = 112) {w : Range}
    (hw : NumDisjoint (fp, allocationBytes) w) :
    NumDisjoint (fp + BitVec.ofNat 64 off, 8) w := by
  have hSub : Within (fp + BitVec.ofNat 64 off, 8) (fp, allocationBytes) := by
    have hlt : off < allocationBytes := by rcases hOff with rfl | rfl <;> decide
    change fp.toNat ≤ (fp + BitVec.ofNat 64 off).toNat ∧
      (fp + BitVec.ofNat 64 off).toNat + 8 ≤ fp.toNat + allocationBytes
    rw [h.fpOffNat hlt]
    unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes
    rcases hOff with rfl | rfl <;> omega
  exact NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ hw

private theorem tlsDisjStackRange (h : FreadGeom l ds0 fp H c) {w : Range}
    (hw : ((readerSp l ds0 - 4096).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 + 392).toNat)) :
    NumDisjoint (0x418078, 8) w :=
  h.g.writeDisjData (by decide) (by decide) (hw.elim .inl (fun x => .inr (.inl x)))

private theorem modePreserves (h : FreadGeom l ds0 fp H c) {k : KernelData} {o' : Fread.Out}
    (mode : Fread.ModeResult c k o') (room : Fread.ModeRoom c k)
    (viewK : Memory.space k = Memory.space c.mem)
    (repK : FileRep k fp .checkpoint)
    (tlsK : memLoad k 0x418078 64 = 0x418078) :
    FileRep o'.store fp .checkpoint ∧
    field o'.store fp 104 64 = field k fp 104 64 ∧
    field o'.store fp 112 64 = field k fp 112 64 ∧
    memLoad o'.store 0x418078 64 = 0x418078 ∧
    Memory.space o'.store = Memory.space c.mem := by
  have injK : AllInjective k := h.g.inj.of_space viewK
  have spLo := h.g.spLo; have spHi := h.g.spHi; have s48 := h.g.spSub48
  have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h80 : (readerSp l ds0 - 4096).toNat ≤ (Fread.childSlot c).toNat ∧
      (Fread.childSlot c).toNat + 8 ≤ (readerSp l ds0 - 48).toNat :=
    h.rspSubBounds (k := 80) (len := 8) (by decide) (by decide)
  have h88 : (readerSp l ds0 - 4096).toNat ≤ (Fread.childSlot c - 8).toNat ∧
      (Fread.childSlot c - 8).toNat + 8 ≤ (readerSp l ds0 - 48).toNat := by
    have hEq : Fread.childSlot c - 8 = c.rsp - BitVec.ofNat 64 88 := by
      unfold Fread.childSlot; exact bvSub80Sub8 c.rsp
    rw [hEq]
    exact h.rspSubBounds (k := 88) (len := 8) (by decide) (by decide)
  have hModeDisjFp : ∀ off, off = 104 ∨ off = 112 →
      ∀ w ∈ Fread.modePhysical c, Apart k (fp + BitVec.ofNat 64 off) 8 w.1 w.2 := by
    intro off hOff w hw
    have hlt : off < allocationBytes := by rcases hOff with rfl | rfl <;> decide
    have hOffLow : (fp + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by
      rw [h.fpOffNat hlt]; have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; rcases hOff with rfl | rfl <;> omega
    have fpLow := h.g.fpLow
    simp only [Fread.modePhysical, h.file, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact injK.apart hOffLow (by dsimp only; omega) (h.fpLinkDisjRange hOff (h.fpDisjStackRange (.inl h80)))
    · exact injK.apart hOffLow (by dsimp only; omega) (h.fpLinkDisjRange hOff (h.fpDisjStackRange (.inl h88)))
    · have h136 : (fp + 136 : BitVec 64).toNat = fp.toNat + 136 := h.fpOffNat (off := 136) (by decide)
      exact injK.apart hOffLow (by dsimp only; rw [h136]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at fpLow; omega)
        (by unfold NumDisjoint; dsimp only; rw [h.fpOffNat hlt, h136]; rcases hOff with rfl | rfl <;> omega)
    · have h56 : (fp + 56 : BitVec 64).toNat = fp.toNat + 56 := h.fpOffNat (off := 56) (by decide)
      exact injK.apart hOffLow (by dsimp only; rw [h56]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at fpLow; omega)
        (by unfold NumDisjoint; dsimp only; rw [h.fpOffNat hlt, h56]; rcases hOff with rfl | rfl <;> omega)
    · have h32 : (fp + 32 : BitVec 64).toNat = fp.toNat + 32 := h.fpOffNat (off := 32) (by decide)
      exact injK.apart hOffLow (by dsimp only; rw [h32]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at fpLow; omega)
        (by unfold NumDisjoint; dsimp only; rw [h.fpOffNat hlt, h32]; rcases hOff with rfl | rfl <;> omega)
    · have h8 : (fp + 8 : BitVec 64).toNat = fp.toNat + 8 := h.fpOffNat (off := 8) (by decide)
      exact injK.apart hOffLow (by dsimp only; rw [h8]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at fpLow; omega)
        (by unfold NumDisjoint; dsimp only; rw [h.fpOffNat hlt, h8]; rcases hOff with rfl | rfl <;> omega)
  have hModeDisjTls : ∀ w ∈ Fread.modePhysical c, Apart k 0x418078 8 w.1 w.2 := by
    intro w hw
    have fpLow := h.g.fpLow
    have hTlsFp : NumDisjoint (0x418078, 8) (fp, allocationBytes) :=
      h.g.writeDisjData (by decide) (by decide) (.inr (.inr (.inr rfl)))
    simp only [Fread.modePhysical, h.file, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact injK.apart (by decide) (by dsimp only; omega) (h.tlsDisjStackRange (.inl h80))
    · exact injK.apart (by decide) (by dsimp only; omega) (h.tlsDisjStackRange (.inl h88))
    · have h136 : (fp + 136 : BitVec 64).toNat = fp.toNat + 136 := h.fpOffNat (off := 136) (by decide)
      have hSub : Within (fp + 136, 4) (fp, allocationBytes) := by
        unfold Within; dsimp only; rw [h136]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes; omega
      exact injK.apart (by decide) (Nat.le_trans hSub.2 fpLow)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hTlsFp)
    · have h56 : (fp + 56 : BitVec 64).toNat = fp.toNat + 56 := h.fpOffNat (off := 56) (by decide)
      have hSub : Within (fp + 56, 8) (fp, allocationBytes) := by
        unfold Within; dsimp only; rw [h56]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes; omega
      exact injK.apart (by decide) (Nat.le_trans hSub.2 fpLow)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hTlsFp)
    · have h32 : (fp + 32 : BitVec 64).toNat = fp.toNat + 32 := h.fpOffNat (off := 32) (by decide)
      have hSub : Within (fp + 32, 16) (fp, allocationBytes) := by
        unfold Within; dsimp only; rw [h32]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes; omega
      exact injK.apart (by decide) (Nat.le_trans hSub.2 fpLow)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hTlsFp)
    · have h8 : (fp + 8 : BitVec 64).toNat = fp.toNat + 8 := h.fpOffNat (off := 8) (by decide)
      have hSub : Within (fp + 8, 16) (fp, allocationBytes) := by
        unfold Within; dsimp only; rw [h8]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes; omega
      exact injK.apart (by decide) (Nat.le_trans hSub.2 fpLow)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hTlsFp)
  have hRepO : FileRep o'.store fp .checkpoint := by
    have := (mode.stream room (h.file.symm ▸ repK)).1
    rwa [h.file] at this
  have h104Low : (fp + BitVec.ofNat 64 104).toNat + 8 ≤ Memory.userLimit := by
    rw [h.fpOffNat (by decide)]; have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
  have h112Low : (fp + BitVec.ofNat 64 112).toNat + 8 ≤ Memory.userLimit := by
    rw [h.fpOffNat (by decide)]; have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
  exact ⟨hRepO,
    mode.exactFrame.load h104Low (hModeDisjFp 104 (.inl rfl)),
    mode.exactFrame.load h112Low (hModeDisjFp 112 (.inr rfl)),
    (mode.exactFrame.load (by decide) hModeDisjTls).trans tlsK,
    mode.frame.space.trans viewK⟩

private theorem refillPreserves (h : FreadGeom l ds0 fp H c) (hReady : Fread.Timer.RegularReady c)
    {n k prior a out log} (past : Fread.Timer.History c n k prior)
    (step : Fread.Timer.RefillStep c n k a out log)
    (upper : n.toNat ≤ (Fread.size c).toNat)
    (viewK : Memory.space k = Memory.space c.mem)
    (repK : FileRep k fp .checkpoint)
    (tlsK : memLoad k 0x418078 64 = 0x418078) :
    FileRep out.store fp .checkpoint ∧
    field out.store fp 104 64 = field k fp 104 64 ∧
    field out.store fp 112 64 = field k fp 112 64 ∧
    memLoad out.store 0x418078 64 = 0x418078 ∧
    Memory.space out.store = Memory.space c.mem ∧
    n.toNat < (Fread.size c).toNat ∧
    (word out.values 0).toNat ≤ (Fread.size c).toNat - n.toNat := by
  obtain ⟨o', mode, v', regs', child⟩ := step.oriented
  have pos := step.ready.input.positive
  rw [child.count] at pos
  have lt : n.toNat < (Fread.size c).toNat := by
    have hne : n ≠ Fread.size c := fun e => pos (by rw [e]; exact BitVec.sub_self _)
    have hneN : n.toNat ≠ (Fread.size c).toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
    omega
  have room := (hReady.iteration n k prior past lt).room
  obtain ⟨repO', link104O', link112O', tlsO', viewO'⟩ := h.modePreserves mode room viewK repK tlsK
  -- Push the return word for `__stdio_read` at `Fread.childSlot c = c.rsp - 80`
  have frLink : KeptBytes o'.store a.caller.mem [(Fread.childSlot c, 8)] :=
    child.memory ▸ KeptBytes.store ..
  have viewA : Memory.space a.caller.mem = Memory.space c.mem := frLink.space.trans viewO'
  have injO' : AllInjective o'.store := h.g.inj.of_space viewO'
  have injA : AllInjective a.caller.mem := h.g.inj.of_space viewA
  have spLo := h.g.spLo; have spHi := h.g.spHi
  have s4096 := h.g.spSub4096; have s48 := h.g.spSub48
  have s104 := h.g.spAdd104; have s392 := h.g.spAdd392
  have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have h80 : (readerSp l ds0 - 4096).toNat ≤ (Fread.childSlot c).toNat ∧
      (Fread.childSlot c).toNat + 8 ≤ (readerSp l ds0 - 48).toNat :=
    h.rspSubBounds (k := 80) (len := 8) (by decide) (by decide)
  have fpFieldA : ∀ off bits, off + bits / 8 ≤ 232 →
      field a.caller.mem fp off bits = field o'.store fp off bits := by
    intro off bits hFit
    have h233 : fp.toNat + 233 ≤ Memory.userLimit := by
      have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
    have ha := toNat_add_ofNat h233 (i := off) (by omega)
    apply frLink.load (by change (fp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ _; rw [ha]; omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have hPart : Within (fp + BitVec.ofNat 64 off, bits / 8) (fp, allocationBytes) := by
      change fp.toNat ≤ _ ∧ (fp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ fp.toNat + allocationBytes
      rw [ha]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes; omega
    exact injO'.apart (by rw [ha]; omega) (by dsimp only; omega)
      (NumDisjoint.within hPart ⟨Nat.le_refl _, Nat.le_refl _⟩ (h.fpDisjStackRange (.inl h80)))
  have repA : FileRep a.caller.mem fp .checkpoint :=
    repO'.ofFields frLink.space (fun off bits hf => fpFieldA off bits hf)
  have tlsA : memLoad a.caller.mem 0x418078 64 = 0x418078 := by
    refine (frLink.load (by decide) (fun w hw => ?_)).trans tlsO'
    obtain rfl := List.mem_singleton.mp hw
    exact injO'.apart (by decide) (by dsimp only; omega) (h.tlsDisjStackRange (.inl h80))
  -- Compute `a.caller` parameters: `rsp`, `file`, `fs`, `buf`, `errno`
  have hFileA : word a.caller.args 7 = fp := child.file.trans h.file
  have hRspANat : a.caller.rsp.toNat = (readerSp l ds0).toNat - 176 := by
    have h96 : (96 : BitVec 64).toNat = 96 := rfl
    have h80' : (80 : BitVec 64).toNat = 80 := rfl
    rw [child.sp]; unfold Fread.childSlot; rw [h.rsp, bvSubSub (by omega) (by omega), h96, h80']
    omega
  have hFsA : word a.caller.args 53 = 0x418078 :=
    (congrArg Prod.fst (child.saved.2.2.2.2.2.2.trans regs'.ctrl)).trans h.fs
  have hBufA : a.buf = fp + BitVec.ofNat 64 (Musl.Stdio.fileBytes + ungetBytes) := by
    have b1 := step.ready.input.buffer
    rw [hFileA, repA.buf] at b1
    exact b1.symm
  have hSlot : ∀ k : Nat, k ≤ 56 →
      (readerSp l ds0 - 4096).toNat ≤ (a.caller.rsp - BitVec.ofNat 64 k).toNat ∧
      (a.caller.rsp - BitVec.ofNat 64 k).toNat + 8 ≤ (readerSp l ds0 - 48).toNat := by
    intro k hk
    rw [bvSubNat (by rw [hRspANat]; omega), hRspANat]; omega
  have hErrnoA : Musl.errnoSlot (ReadRequest.prepared a.caller a.buf) (word a.caller.args 53) = 0x4180ac := by
    unfold Musl.errnoSlot
    rw [hFsA]
    have hKeepTls : memLoad (ReadRequest.prepared a.caller a.buf) 0x418078 64 = memLoad a.caller.mem 0x418078 64 := by
      apply (ReadRequest.frame a.caller a.buf).load (by decide)
      intro w hw
      simp only [StackWords.ranges, ReadRequest.spills, List.map, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hSlotUse (i : Fin 8) (k : Nat) (hk : 8 * i.val = k) (hle : k ≤ 56) :
          Apart a.caller.mem 0x418078 8 (StackWords.slot a.caller i) 8 := by
        have hEq : StackWords.slot a.caller i = a.caller.rsp - BitVec.ofNat 64 k := by
          unfold StackWords.slot; rw [hk]
        rw [hEq]
        have hr := hSlot k hle
        exact injA.apart (by decide) (by omega) (h.tlsDisjStackRange (.inl hr))
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hSlotUse 1 8 rfl (by decide)
      · exact hSlotUse 2 16 rfl (by decide)
      · exact hSlotUse 3 24 rfl (by decide)
      · exact hSlotUse 7 56 rfl (by decide)
      · exact hSlotUse 4 32 rfl (by decide)
      · exact hSlotUse 5 40 rfl (by decide)
      · exact hSlotUse 6 48 rfl (by decide)
    rw [hKeepTls, tlsA]; decide
  -- Show `ReadFile.ScratchApart a.caller a.buf` and get `FileRep out.store fp .checkpoint`
  have hLinkNat : (ReadFile.linkSlot a.caller).toNat = (readerSp l ds0).toNat - 240 := by
    change (a.caller.rsp - BitVec.ofNat 64 (8 * 8)).toNat = _
    rw [bvSubNat (by rw [hRspANat]; omega), hRspANat]; omega
  have hLink0 :
      (readerSp l ds0 - 4096).toNat ≤ (ReadFile.linkSlot a.caller).toNat ∧
      (ReadFile.linkSlot a.caller).toNat + 8 ≤ (readerSp l ds0 - 48).toNat := by
    rw [hLinkNat]; omega
  have hLinkRange : ∀ d : BitVec 64, d.toNat ≤ 32 →
      (readerSp l ds0 - 4096).toNat ≤ (ReadFile.linkSlot a.caller - d).toNat ∧
      (ReadFile.linkSlot a.caller - d).toNat + 8 ≤ (readerSp l ds0 - 48).toNat := by
    intro d hd
    rw [bvSub (x := ReadFile.linkSlot a.caller) (y := d) (by rw [hLinkNat]; omega), hLinkNat]; omega
  have hScratchApart : ReadFile.ScratchApart a.caller a.buf := by
    intro w hw
    rw [hFileA]
    have fpFileLow : fp.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by
      have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
    have hSubFp : Within (fp, Musl.Stdio.fileBytes) (fp, allocationBytes) :=
      ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
    simp only [ReadFile.scratchRanges, hErrnoA, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact injA.apart (by dsimp only; omega) fpFileLow
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSubFp (h.fpDisjStackRange (.inl hLink0)).symm)
    · have hr := hLinkRange 16 (by decide)
      exact injA.apart (by dsimp only; omega) fpFileLow
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSubFp (h.fpDisjStackRange (.inl hr)).symm)
    · have hr := hLinkRange 32 (by decide)
      exact injA.apart (by dsimp only; omega) fpFileLow
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSubFp (h.fpDisjStackRange (.inl hr)).symm)
    · exact injA.apart (by decide) fpFileLow
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSubFp h.fpDisjErrno.symm)
  have repOut : FileRep out.store fp .checkpoint := by
    have := ReadFile.timerPostStream step.result step.ready (hFileA.symm ▸ repA) (.inl rfl) hScratchApart
    rwa [hFileA] at this
  -- Classify every range in `ReadFile.footprint a.caller a.buf` to preserve `fp+104`, `fp+112`, `0x418078`
  have hDstN : (Fread.dst c + n).toNat = (Fread.dst c).toNat + n.toNat := by
    have hLim := h.dstLow
    have h64 : Memory.userLimit < 2 ^ 64 := by decide
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hRem : (Fread.size c - n - 1).toNat = (Fread.size c).toNat - n.toNat - 1 := by
    have hSub : (Fread.size c - n).toNat = (Fread.size c).toNat - n.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hSub]; change 1 ≤ _; omega)), hSub]
    rfl
  have hLast : (ReadReply.lastByte a.caller).toNat = (Fread.dst c).toNat + (Fread.size c).toNat - 1 := by
    unfold ReadReply.lastByte
    rw [child.dest, child.count, bvAddSubCancel]
    have hLim := h.dstLow
    have h64 : Memory.userLimit < 2 ^ 64 := by decide
    have hSum : (Fread.dst c + Fread.size c).toNat = (Fread.dst c).toNat + (Fread.size c).toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hSum]; change 1 ≤ _; omega)), hSum]
    rfl
  have hSubDest : ∀ w : Range,
      ((Fread.dst c).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Fread.dst c).toNat + (Fread.size c).toNat) →
      ((readerSp l ds0 - 4096).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 + 392).toNat) := by
    intro w ⟨lo, hi⟩
    rcases h.dest with ⟨dLo, dHi⟩ | ⟨dLo, dHi⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  have hFootprintApart : ∀ (p : BitVec 64),
      (p = fp + BitVec.ofNat 64 104 ∨ p = fp + BitVec.ofNat 64 112 ∨ p = 0x418078) →
      ∀ w ∈ ReadFile.footprint a.caller a.buf, Apart a.caller.mem p 8 w.1 w.2 := by
    intro p hp w hw
    have fpLow := h.g.fpLow
    have hPLow : p.toNat + 8 ≤ Memory.userLimit := by
      rcases hp with rfl | rfl | rfl
      · rw [h.fpOffNat (by decide)]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at fpLow; omega
      · rw [h.fpOffNat (by decide)]; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at fpLow; omega
      · decide
    have hDisjStk {r : Range}
        (hr : ((readerSp l ds0 - 4096).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
          ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat)) :
        Apart a.caller.mem p 8 r.1 r.2 := by
      have rLow : r.1.toNat + r.2 ≤ Memory.userLimit := by rcases hr with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
      rcases hp with rfl | rfl | rfl
      · exact injA.apart hPLow rLow (h.fpLinkDisjRange (.inl rfl) (h.fpDisjStackRange hr))
      · exact injA.apart hPLow rLow (h.fpLinkDisjRange (.inr rfl) (h.fpDisjStackRange hr))
      · exact injA.apart hPLow rLow (h.tlsDisjStackRange hr)
    have hDisjFpOff {off len : Nat} (hEnd : off + len ≤ allocationBytes)
        (hMiss : off + len ≤ 104 ∨ 120 ≤ off) :
        Apart a.caller.mem p 8 (fp + BitVec.ofNat 64 off) len := by
      have hOffEq : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off := by
        have h64 : Memory.userLimit < 2 ^ 64 := by decide
        have hOffMod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hOffMod]
        exact Nat.mod_eq_of_lt (by omega)
      have rLow : (fp + BitVec.ofNat 64 off).toNat + len ≤ Memory.userLimit := by rw [hOffEq]; omega
      rcases hp with rfl | rfl | rfl
      · exact injA.apart hPLow rLow (by
          unfold NumDisjoint; dsimp only; rw [h.fpOffNat (by decide), hOffEq]; omega)
      · exact injA.apart hPLow rLow (by
          unfold NumDisjoint; dsimp only; rw [h.fpOffNat (by decide), hOffEq]; omega)
      · have hSub : Within (fp + BitVec.ofNat 64 off, len) (fp, allocationBytes) := by
          change fp.toNat ≤ _ ∧ (fp + BitVec.ofNat 64 off).toNat + len ≤ fp.toNat + allocationBytes
          rw [hOffEq]; omega
        have hTlsFp : NumDisjoint (0x418078, 8) (fp, allocationBytes) :=
          h.g.writeDisjData (by decide) (by decide) (.inr (.inr (.inr rfl)))
        exact injA.apart hPLow rLow (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hTlsFp)
    have hSlotUse (i : Fin 8) (k : Nat) (hk : 8 * i.val = k) (hle : k ≤ 56) :
        Apart a.caller.mem p 8 (StackWords.slot a.caller i) 8 := by
      have hEq : StackWords.slot a.caller i = a.caller.rsp - BitVec.ofNat 64 k := by
        unfold StackWords.slot; rw [hk]
      rw [hEq]
      exact hDisjStk (r := (a.caller.rsp - BitVec.ofNat 64 k, 8)) (.inl (hSlot k hle))
    simp only [ReadFile.footprint, ReadFile.userRanges, ReadFile.fillWrites, ReadFile.scratchRanges,
      ReadFile.kernelWrites, hErrnoA] at hw
    simp only [hBufA, hFileA, StackWords.ranges, ReadRequest.spills,
      List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSlotUse 1 8 rfl (by decide)
    · exact hSlotUse 2 16 rfl (by decide)
    · exact hSlotUse 3 24 rfl (by decide)
    · exact hSlotUse 7 56 rfl (by decide)
    · exact hSlotUse 4 32 rfl (by decide)
    · exact hSlotUse 5 40 rfl (by decide)
    · exact hSlotUse 6 48 rfl (by decide)
    · exact hDisjStk (hSubDest _ (by
        simp only [ReadRequest.directLength, child.dest, child.count]; rw [hDstN, hRem]; omega))
    · exact hDisjFpOff (off := Musl.Stdio.fileBytes + ungetBytes) (len := 1024) (by decide) (by decide)
    · exact hDisjStk (.inl hLink0)
    · exact hDisjFpOff (off := 8) (len := 16) (by decide) (by decide)
    · exact hDisjFpOff (off := 8) (len := 8) (by decide) (by decide)
    · exact hDisjStk (hSubDest _ (by dsimp only; rw [hLast]; omega))
    · exact hDisjStk (.inl hLink0)
    · exact hDisjStk (.inl (hLinkRange 16 (by decide)))
    · exact hDisjStk (.inl (hLinkRange 32 (by decide)))
    · rcases hp with rfl | rfl | rfl
      · exact injA.apart hPLow (by decide) (h.fpLinkDisjRange (.inl rfl) h.fpDisjErrno)
      · exact injA.apart hPLow (by decide) (h.fpLinkDisjRange (.inr rfl) h.fpDisjErrno)
      · exact injA.apart hPLow (by decide) (by unfold NumDisjoint; decide)
    · simpa only [BitVec.add_zero] using hDisjFpOff (off := 0) (len := 4) (by decide) (by decide)
  obtain ⟨viewOut, loadOut⟩ := ReadFile.timerPostMemory step.result step.ready
  have h104Low : (fp + BitVec.ofNat 64 104).toNat + 8 ≤ Memory.userLimit := by
    rw [h.fpOffNat (by decide)]; have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
  have h112Low : (fp + BitVec.ofNat 64 112).toNat + 8 ≤ Memory.userLimit := by
    rw [h.fpOffNat (by decide)]; have := h.g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *; omega
  have h104Out : field out.store fp 104 64 = field k fp 104 64 :=
    (loadOut _ 64 h104Low (hFootprintApart _ (.inl rfl))).trans
      ((fpFieldA 104 64 (by decide)).trans link104O')
  have h112Out : field out.store fp 112 64 = field k fp 112 64 :=
    (loadOut _ 64 h112Low (hFootprintApart _ (.inr (.inl rfl)))).trans
      ((fpFieldA 112 64 (by decide)).trans link112O')
  have hTlsOut : memLoad out.store 0x418078 64 = 0x418078 :=
    (loadOut _ 64 (by decide) (hFootprintApart _ (.inr (.inr rfl)))).trans tlsA
  have hBound : (word out.values 0).toNat ≤ (Fread.size c).toNat - n.toNat := by
    rcases ReadFile.timerPostCount step.result step.ready with zero | ⟨_, _, _, _, _, _, bound⟩
    · rw [zero]; exact Nat.zero_le _
    · rwa [child.count, BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)] at bound
  exact ⟨repOut, h104Out, h112Out, hTlsOut, viewOut.trans viewA, lt, hBound⟩

private theorem historyPreserves (h : FreadGeom l ds0 fp H c) (hReady : Fread.Timer.RegularReady c)
    (rep0 : FileRep c.mem fp .checkpoint) {n k log} (past : Fread.Timer.History c n k log) :
    FileRep k fp .checkpoint ∧
    field k fp 104 64 = field c.mem fp 104 64 ∧
    field k fp 112 64 = field c.mem fp 112 64 ∧
    memLoad k 0x418078 64 = 0x418078 ∧
    Memory.space k = Memory.space c.mem ∧
    n.toNat ≤ (Fread.size c).toNat := by
  induction past with
  | @start m0 initial =>
    have ret := h.retained
    have hMem : Fread.represented [⟨fp, .checkpoint⟩] fp :=
      .inr (.inr (.inr ⟨⟨fp, .checkpoint⟩, List.mem_cons_self, rfl⟩))
    have hRep : FileRep m0 fp .checkpoint := initial.anyStream hReady.entry ret rep0 hMem
    have h104 : field m0 fp 104 64 = field c.mem fp 104 64 :=
      initial.fieldEq hReady.entry ret rep0 hMem 104 64 (by decide) (by decide) (.inr (by decide))
    have h112 : field m0 fp 112 64 = field c.mem fp 112 64 :=
      initial.fieldEq hReady.entry ret rep0 hMem 112 64 (by decide) (by decide) (.inr (by decide))
    have hTls : memLoad m0 0x418078 64 = 0x418078 := by
      refine (initial.frame.load (by decide) (fun w hw => ?_)).trans h.tlsVal
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      exact h.g.inj.apart (by decide) (h.bufferRegionDisjData ha).1
        ((h.bufferRegionDisjData ha).2 0x418078 8 (by decide) (by decide))
    have tk : (Fread.takeCount c).toNat ≤ (Fread.size c).toNat := by
      unfold Fread.takeCount; rw [Fread.clipped_length]; exact Nat.min_le_right ..
    exact ⟨hRep, h104, h112, hTls, initial.frame.space, tk⟩
  | @next n k prior a out log past step positive ih =>
    obtain ⟨repK, l104, l112, tlsK, viewK, upper⟩ := ih
    obtain ⟨repOut, l104', l112', tlsOut, viewOut, lt, bound⟩ :=
      h.refillPreserves hReady past step upper viewK repK tlsK
    have lim := (Fread.size c).isLt
    have hSum : (n + word out.values 0).toNat = n.toNat + (word out.values 0).toNat := by
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨repOut, l104'.trans l104, l112'.trans l112, tlsOut, viewOut, by omega⟩

private theorem regularPreserves (h : FreadGeom l ds0 fp H c) (hReady : Fread.Timer.RegularReady c)
    (rep0 : FileRep c.mem fp .checkpoint) {o rs}
    (post : Fread.Timer.regularSpec.post c o rs) :
    FileRep o.store fp .checkpoint ∧
    field o.store fp 104 64 = field c.mem fp 104 64 ∧
    field o.store fp 112 64 = field c.mem fp 112 64 := by
  obtain ⟨nominal, _, res, _, elapsed, _⟩ := post
  suffices hNom : FileRep nominal.store fp .checkpoint ∧
      field nominal.store fp 104 64 = field c.mem fp 104 64 ∧
      field nominal.store fp 112 64 = field c.mem fp 112 64 by
    have hSpace : Memory.space o.store = Memory.space nominal.store := by
      unfold Memory.space; rw [elapsed.memory.1]
    have hLoad := Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1
    exact ⟨hNom.1.ofFields hSpace (fun off bits _ => hLoad _ _),
      (hLoad _ _).trans hNom.2.1, (hLoad _ _).trans hNom.2.2⟩
  cases res with
  | full past _ =>
    obtain ⟨rep, l104, l112, _, _, _⟩ := h.historyPreserves hReady rep0 past
    exact ⟨rep, l104, l112⟩
  | sticky past lt stopped _ =>
    obtain ⟨repK, l104, l112, tlsK, viewK, _⟩ := h.historyPreserves hReady rep0 past
    obtain ⟨o', mode, _, store⟩ := stopped
    rw [store]
    obtain ⟨repO', l104', l112', _, _⟩ :=
      h.modePreserves mode (hReady.iteration _ _ _ past lt).room viewK repK tlsK
    exact ⟨repO', l104'.trans l104, l112'.trans l112⟩
  | stopped past _ step _ store _ =>
    obtain ⟨repK, l104, l112, tlsK, viewK, upper⟩ := h.historyPreserves hReady rep0 past
    rw [store]
    obtain ⟨repOut, l104', l112', _, _, _, _⟩ :=
      h.refillPreserves hReady past step upper viewK repK tlsK
    exact ⟨repOut, l104'.trans l104, l112'.trans l112⟩

end FreadGeom

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterFread {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFreadType l := by
  intro ds0 H0 fp H c v ds ds' x y t outer o rs frame pre file args regs entry post dest
    pre' ex atY noEntry store physical kernel
  obtain ⟨⟨hArgs, hMem⟩, hReady⟩ := pre
  -- Combine `noFaultSpec`'s trailing `TimersExpired` into `Fread.Timer.regularSpec.post c o rs`
  obtain ⟨nominal1, ⟨nominal0, hRet0, hRes0, hDf0, hExp0, hNom1Eq⟩, hExp1, hOEq⟩ := post
  have hPost : Fread.Timer.regularSpec.post c o rs := by
    refine ⟨nominal0, hRet0, hRes0, hDf0, timersTrans hExp0 hExp1, ?_⟩
    rw [hOEq, hNom1Eq]
  have g := ReaderGeom.ofFrame frame
  have hRsp : c.rsp = readerSp l ds0 - 96 := by
    change word c.args 4 = _; rw [args, regs.rsp]
  have hFs : word c.args 53 = 0x418078 := by rw [args]; exact regs.fs
  have fg : FreadGeom l ds0 fp H c :=
    ⟨hMem ▸ g, file, hRsp, hFs, hMem ▸ frame.statics.tls.1, hMem ▸ frame.statics.tls.2, dest⟩
  -- `Frame.Survives` from `Basic.Frame.timerFreadSurvives`
  have hStack256 : 256 ≤ c.rsp.toNat := by
    rw [hRsp]; have := g.spLo; have := g.spSub96; omega
  have hFsApart : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2 := by
    intro w hw
    rw [hFs]
    exact fg.g.inj.apart (by decide) (fg.g.writeLow (fg.writesOk w hw))
      (fg.g.writeDisjData (by decide) (by decide) (fg.writesOk w hw))
  have hSurv : Basic.Frame.Survives x.machine.external y.machine.external (Basic.Frame.freadWrites c) := by
    rw [hMem, ← store]
    exact Basic.Frame.timerFreadSurvives hReady hPost hStack256 (file ▸ g.fpLow) fg.dstLow hFsApart
  -- Kernel state preservation (`currentSpace?`, `currentFileTable?`, `pipes`, `DescriptorIs`)
  have kk := FreadKernelKeep.regular (inode := l.ports.model) hPost
  have hCurSpace : y.machine.external.currentSpace? = x.machine.external.currentSpace? := by
    rw [← store, hMem]; exact kk.curSpace
  have hTab : y.machine.external.currentFileTable? = x.machine.external.currentFileTable? := by
    rw [← store, hMem]; exact kk.table
  have hPipes : y.machine.external.pipes = x.machine.external.pipes := by
    rw [← store, hMem]; exact Llama2c.ReadCheckpoint.headerPipes hPost
  obtain ⟨_, _, _, _, _, _, _, hDesc3Old, hStdio, _, _, _, _, _⟩ := frame.files
  have hDesc3 : DescriptorIs y.machine.external 3 (.file l.ports.model) := by
    rw [← store]; exact kk.desc (hMem ▸ hDesc3Old)
  -- `FileRep` and `Linked` fields (`fp+104`, `fp+112`)
  have hRep0 : FileRep c.mem fp .checkpoint :=
    hMem ▸ (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1
  obtain ⟨hRep', hLink104, hLink112⟩ := fg.regularPreserves hReady hRep0 hPost
  rw [store] at hRep' hLink104 hLink112
  rw [← hMem] at hLink104 hLink112
  exact readerFrameAfterFileCall frame hSurv fg.writesOk hCurSpace hTab hPipes hDesc3
    hRep' hLink104 hLink112 pre' ex atY noEntry physical kernel

end ProvableZdr.Llama2c.Parts.Checkpoint
