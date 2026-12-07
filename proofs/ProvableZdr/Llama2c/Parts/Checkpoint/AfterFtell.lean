import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReaderFileFrame

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations ProvableZdr.Mallocng

theorem timersTrans {a b c : KernelData} (h1 : TimersExpired a b) (h2 : TimersExpired b c) :
    TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h2)

theorem timersPipes {a b : KernelData} (h : TimersExpired a b) : b.pipes = a.pipes := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem descAfterTimers {k k' : KernelData} {fd : Nat} {inode : FileId}
    (h : TimersExpired k k') (d : DescriptorIs k fd (.file inode)) :
    DescriptorIs k' fd (.file inode) := by
  obtain ⟨tab, entry, desc, sel, atFd, found, tgt⟩ := d
  exact ⟨tab, entry, desc, (expiredSelection h).1.trans sel, atFd, expiredRegular h found tgt, tgt⟩

theorem keptCurrentSpace {m k : KernelData} {ws : List Range} (fr : KeptBytes m k ws) :
    k.currentSpace? = m.currentSpace? := by
  obtain ⟨_, rfl⟩ := fr.eq; rfl

theorem keptTable {m k : KernelData} {ws : List Range} (fr : KeptBytes m k ws) :
    k.currentFileTable? = m.currentFileTable? := by
  obtain ⟨_, rfl⟩ := fr.eq; rfl

theorem keptPipes {m k : KernelData} {ws : List Range} (fr : KeptBytes m k ws) :
    k.pipes = m.pipes := by
  obtain ⟨_, rfl⟩ := fr.eq; rfl

/-- The bottom of the launch stack, paired with `readerStackTop l`. -/
noncomputable def readerStackBot (l : Launch) : Nat :=
  (Loader.layout l.ok.loaded.choose input l.launch l.ok.loaded.choose_spec.choose).bottom

/-- A write range permitted for a `.fileOpen fp H` non-heap reader call (`fread`, `ftell`):
    either in the reader's local stack window `[sp0 - 4096, sp0 - 48)`,
    the transformer struct `[sp0 + 104, sp0 + 392)`,
    the TLS errno slot `(0x4180ac, 4)`, or the checkpoint FILE allocation `(fp, allocationBytes)`. -/
def ReaderCallWrite (l : Launch) (ds0 : List Decision) (fp : BitVec 64) (w : Range) : Prop :=
  ((readerSp l ds0 - 4096).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 - 48).toNat) ∨
  ((readerSp l ds0 + 104).toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (readerSp l ds0 + 392).toNat) ∨
  w = (0x4180ac, 4) ∨
  w = (fp, allocationBytes)

/-- Geometry and separation facts extracted from a `.fileOpen fp H` `ReaderFrame`. -/
structure ReaderGeom (l : Launch) (ds0 : List Decision) (fp : BitVec 64) (H : HeapState)
    (m : KernelData) : Prop where
  spLo : 0x419000 + 31720 ≤ (readerSp l ds0).toNat
  spHi : (readerSp l ds0).toNat + 1048 ≤ AddressSpace.userAddressLimit
  spWinBase : ((readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 32712).toNat =
    (readerSp l ds0).toNat - 31720
  stackTopLe : readerStackTop l ≤ AddressSpace.userAddressLimit
  stackBotLe : readerStackBot l ≤ (readerSp l ds0).toNat - 31720
  spTopLeStackTop : (readerSp l ds0).toNat + 1048 ≤ readerStackTop l
  stackBotLeTop : readerStackBot l ≤ readerStackTop l
  stackForeign : (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l) ∈ (heapEnv l).foreign
  stackBotNat : (BitVec.ofNat 64 (readerStackBot l)).toNat = readerStackBot l
  own : (fp, allocationBytes) ∈ H.allocs
  fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit
  inv : HeapInv (heapEnv l) m H
  stackOffH : OffHeapRange H (windowRange (readerSp l ds0 + 24 + 968) 32712 56)
  errnoOffH : OffHeapRange H (errnoAddr 0x418078, 4)
  fpDisjStack : NumDisjoint (fp, allocationBytes) (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l)
  fpDisjData : NumDisjoint (fp, allocationBytes) (0x416fa0, 0x1220)
  fpDisjRodata : NumDisjoint (fp, allocationBytes) (0x413000, 0x2de8)
  inj : AllInjective m

theorem ReaderGeom.ofFrame {l ds0 H0 fp H ds s}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds s) :
    ReaderGeom l ds0 fp H s.external := by
  obtain ⟨_, _, _, hHeap, _, _, _, _, hStdio, _, _, _, _, _⟩ := frame.files
  have inv : HeapInv (heapEnv l) s.external H := frame.at_ ▸ hHeap.inv
  have hOwn : (fp, allocationBytes) ∈ H.allocs :=
    (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  have locals := frame.cut0.extra.locals
  have layout := locals.layout
  have win0 := locals.heap.window
  have sp0Top : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
  have uLim : AddressSpace.userAddressLimit + 1048 < 2 ^ 64 := by decide
  have sp24 : (readerSp l ds0 + 24).toNat = (readerSp l ds0).toNat + 24 := by
    rw [BitVec.toNat_add]; change ((readerSp l ds0).toNat + 24) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have sp992 : (readerSp l ds0 + 24 + 968).toNat = (readerSp l ds0).toNat + 992 := by
    rw [BitVec.toNat_add, sp24]; change ((readerSp l ds0).toNat + 24 + 968) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have top0 : (readerSp l ds0 + 24 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit := locals.top
  have spHi : (readerSp l ds0).toNat + 1048 ≤ AddressSpace.userAddressLimit := by omega
  have sb0 : 0x419000 ≤ (readerSp l ds0 + 24 + 968).toNat - 32712 := layout.stackBase
  have spLo : 0x419000 + 31720 ≤ (readerSp l ds0).toNat := by omega
  have winBase0 : ((readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 32712).toNat =
      (readerSp l ds0 + 24 + 968).toNat - 32712 := win0.base
  have spWinBase : ((readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 32712).toNat =
      (readerSp l ds0).toNat - 31720 := by rw [winBase0, sp992]; omega
  -- Identify the stack foreign entry in `heapEnv l`.
  let prog := l.ok.loaded.choose
  let choice := l.ok.loaded.choose_spec.choose
  have possible : choice.Possible prog := l.ok.loaded.choose_spec.choose_spec.2.1
  have stackTopLe : readerStackTop l ≤ AddressSpace.userAddressLimit := possible.stackBelow
  have stackBotLeTop : readerStackBot l ≤ readerStackTop l :=
    (layout_bottom_le prog Llama2c.input l.launch choice).2.2
  have stackBotNat : (BitVec.ofNat 64 (readerStackBot l)).toNat = readerStackBot l := by
    rw [BitVec.toNat_ofNat]
    have hlt : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have stackForeign : (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l) ∈ (heapEnv l).foreign := by
    change _ ∈ ([(0x400000, 0x190), (0x401000, 0x11056), (0x413000, 0x2de8),
      (0x416fa0, 0x1220), (0x418060, 0x150),
      (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l)] : List Range)
    simp
  have stackBotAndTop : readerStackBot l ≤ (readerSp l ds0).toNat - 31720 ∧
      (readerSp l ds0).toNat + 1048 ≤ readerStackTop l := by
    obtain ⟨r, hr, rlo, rhi⟩ := layout.stackForeign
    change r.1.toNat ≤ ((readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 32712).toNat at rlo
    change ((readerSp l ds0 + 24 + 968) - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ r.1.toNat + r.2 at rhi
    rw [spWinBase] at rlo rhi
    change r ∈ ([(0x400000, 0x190), (0x401000, 0x11056), (0x413000, 0x2de8),
      (0x416fa0, 0x1220), (0x418060, 0x150),
      (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l)] : List Range) at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have : (0x400000 : BitVec 64).toNat + 0x190 < 0x419000 := by decide
      dsimp only at rhi; omega
    · have : (0x401000 : BitVec 64).toNat + 0x11056 < 0x419000 := by decide
      dsimp only at rhi; omega
    · have : (0x413000 : BitVec 64).toNat + 0x2de8 < 0x419000 := by decide
      dsimp only at rhi; omega
    · have : (0x416fa0 : BitVec 64).toNat + 0x1220 < 0x419000 := by decide
      dsimp only at rhi; omega
    · have : (0x418060 : BitVec 64).toNat + 0x150 < 0x419000 := by decide
      dsimp only at rhi; omega
    · dsimp only at rlo rhi; rw [stackBotNat] at rlo rhi; omega
  have fpTop : fp.toNat + allocationBytes ≤ AddressSpace.userAddressLimit :=
    inv.1.allocBelowTaskSize hOwn
  have fpLow : fp.toNat + allocationBytes ≤ Memory.userLimit := by
    have : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
    omega
  have fpDisjForeign : ∀ r ∈ (heapEnv l).foreign, NumDisjoint (fp, allocationBytes) r := by
    intro r hr
    obtain ⟨regR, hReg, _, hLo, hHi⟩ := inv.1.allocsGroup (fp, allocationBytes) hOwn
    exact NumDisjoint.within ⟨hLo, hHi⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩
      (inv.1.regionsForeign regR hReg r hr)
  have stackOffH : OffHeapRange H (windowRange (readerSp l ds0 + 24 + 968) 32712 56) :=
    foreignOff locals.heap.stackOff inv layout.stackForeign
  have errnoOffH : OffHeapRange H (errnoAddr 0x418078, 4) :=
    foreignOff locals.heap.errnoOff inv ⟨(0x416fa0, 0x1220), layout.dataSeg, by decide, by decide⟩
  exact ⟨spLo, spHi, spWinBase, stackTopLe, stackBotAndTop.1, stackBotAndTop.2,
    stackBotLeTop, stackForeign, stackBotNat, hOwn, fpLow, inv, stackOffH, errnoOffH,
    fpDisjForeign _ stackForeign, fpDisjForeign _ layout.dataSeg, fpDisjForeign _ layout.rodata,
    frame.statics.rodata.inj⟩

namespace ReaderGeom

variable {l : Launch} {ds0 : List Decision} {fp : BitVec 64} {H : HeapState} {m : KernelData}

theorem spSub4096 (g : ReaderGeom l ds0 fp H m) :
    (readerSp l ds0 - 4096).toNat = (readerSp l ds0).toNat - 4096 := by
  have := g.spLo; bv_omega

theorem spSub96 (g : ReaderGeom l ds0 fp H m) :
    (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 := by
  have := g.spLo; bv_omega

theorem spSub48 (g : ReaderGeom l ds0 fp H m) :
    (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 := by
  have := g.spLo; bv_omega

theorem spAdd104 (g : ReaderGeom l ds0 fp H m) :
    (readerSp l ds0 + 104).toNat = (readerSp l ds0).toNat + 104 := by
  have := g.spHi
  have hlt : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
  rw [BitVec.toNat_add]; change ((readerSp l ds0).toNat + 104) % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem spAdd392 (g : ReaderGeom l ds0 fp H m) :
    (readerSp l ds0 + 392).toNat = (readerSp l ds0).toNat + 392 := by
  have := g.spHi
  have hlt : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
  rw [BitVec.toNat_add]; change ((readerSp l ds0).toNat + 392) % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem writeLow (g : ReaderGeom l ds0 fp H m) {w : Range}
    (hw : ReaderCallWrite l ds0 fp w) : w.1.toNat + w.2 ≤ Memory.userLimit := by
  have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have := g.spHi; have := g.spSub48; have := g.spAdd392
  rcases hw with ⟨_, hi⟩ | ⟨_, hi⟩ | rfl | rfl
  · omega
  · omega
  · decide
  · exact g.fpLow

theorem writeDisjProtected (g : ReaderGeom l ds0 fp H m) {a : BitVec 64}
    (hProt : ReaderProtected l ds0 a) {w : Range} (hw : ReaderCallWrite l ds0 fp w) :
    NumDisjoint (a, 1) w := by
  obtain ⟨hLo, hHi, hNot⟩ := hProt
  have := g.spLo; have := g.spHi; have := g.spSub48; have := g.spAdd104; have := g.spAdd392
  rcases hw with ⟨_, wHi⟩ | ⟨wLo, wHi⟩ | rfl | rfl
  · exact .inr (by dsimp only; omega)
  · by_cases hlt : a.toNat < (readerSp l ds0 + 104).toNat
    · exact .inl (by dsimp only; omega)
    · have hge : (readerSp l ds0 + 392).toNat ≤ a.toNat := by omega
      exact .inr (by dsimp only; omega)
  · exact .inr (by change 0x4180ac + 4 ≤ a.toNat; omega)
  · have hWithin : Within (a, 1) (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l) := by
      change (BitVec.ofNat 64 (readerStackBot l)).toNat ≤ a.toNat ∧
        a.toNat + 1 ≤ (BitVec.ofNat 64 (readerStackBot l)).toNat + (readerStackTop l - readerStackBot l)
      rw [g.stackBotNat]
      have := g.stackBotLe; have := g.stackBotLeTop
      omega
    exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWithin g.fpDisjStack).symm

theorem writeDisjData (g : ReaderGeom l ds0 fp H m) {p : BitVec 64} {n : Nat}
    (hLo : 0x416fa0 ≤ p.toNat) (hHi : p.toNat + n ≤ 0x4180ac)
    {w : Range} (hw : ReaderCallWrite l ds0 fp w) : NumDisjoint (p, n) w := by
  have := g.spLo; have := g.spSub4096; have := g.spAdd104
  rcases hw with ⟨wLo, _⟩ | ⟨wLo, _⟩ | rfl | rfl
  · exact .inl (by dsimp only; omega)
  · exact .inl (by dsimp only; omega)
  · exact .inl (by change p.toNat + n ≤ 0x4180ac; omega)
  · have hWithin : Within (p, n) (0x416fa0, 0x1220) := by
      change 0x416fa0 ≤ p.toNat ∧ p.toNat + n ≤ 0x416fa0 + 0x1220
      omega
    exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWithin g.fpDisjData).symm

theorem writeDisjRodata (g : ReaderGeom l ds0 fp H m) {p : BitVec 64} {n : Nat}
    (hLo : 0x413000 ≤ p.toNat) (hHi : p.toNat + n ≤ 0x415de8)
    {w : Range} (hw : ReaderCallWrite l ds0 fp w) : NumDisjoint (p, n) w := by
  have := g.spLo; have := g.spSub4096; have := g.spAdd104
  rcases hw with ⟨wLo, _⟩ | ⟨wLo, _⟩ | rfl | rfl
  · exact .inl (by dsimp only; omega)
  · exact .inl (by dsimp only; omega)
  · exact .inl (by change p.toNat + n ≤ 0x4180ac; omega)
  · have hWithin : Within (p, n) (0x413000, 0x2de8) := by
      change 0x413000 ≤ p.toNat ∧ p.toNat + n ≤ 0x413000 + 0x2de8
      omega
    exact (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWithin g.fpDisjRodata).symm

theorem writeDisjHeapField (g : ReaderGeom l ds0 fp H m) {w : Range}
    (hw : ReaderCallWrite l ds0 fp w) : ∀ f ∈ H.fields, NumDisjoint f.range w := by
  have offWithin {x y : Range} (hOff : OffHeapRange H y) (hSub : Within x y) :
      OffHeapRange H x :=
    ⟨Nat.le_trans hSub.2 hOff.low,
     fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (hOff.regions r hr),
     NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub hOff.ctx,
     fun f hf => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (hOff.statics f hf)⟩
  have := g.spLo; have := g.spHi; have := g.spWinBase
  have := g.spSub4096; have := g.spSub48; have := g.spAdd104; have := g.spAdd392
  rcases hw with ⟨wLo, wHi⟩ | ⟨wLo, wHi⟩ | rfl | rfl
  · have hSub : Within w (windowRange (readerSp l ds0 + 24 + 968) 32712 56) := by
      unfold Within windowRange; dsimp only; rw [g.spWinBase]; omega
    exact fun f hf => fieldApart g.inv.1.layout (offWithin g.stackOffH hSub) hf
  · have hSub : Within w (windowRange (readerSp l ds0 + 24 + 968) 32712 56) := by
      unfold Within windowRange; dsimp only; rw [g.spWinBase]; omega
    exact fun f hf => fieldApart g.inv.1.layout (offWithin g.stackOffH hSub) hf
  · have hErr : OffHeapRange H (0x4180ac, 4) := by
      simpa [errnoAddr] using g.errnoOffH
    exact fun f hf => fieldApart g.inv.1.layout hErr hf
  · exact fun f hf => (g.inv.1.allocsApart _ g.own f hf).symm

end ReaderGeom

/-- Shared `ReaderFrame` preservation for `.fileOpen fp H` across any non-heap call
    (`fread`, `ftell`) whose memory writes are covered by `ReaderCallWrite`. -/
theorem readerFrameAfterFileCall {l : Launch} {ds0 : List Decision} {H0 : HeapState}
    {fp : BitVec 64} {H : HeapState} {ds ds' : List Decision} {s s' : KernelState}
    {W : List Range}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds s)
    (surv : Basic.Frame.Survives s.external s'.external W)
    (writesOk : ∀ w ∈ W, ReaderCallWrite l ds0 fp w)
    (curSpace : s'.external.currentSpace? = s.external.currentSpace?)
    (table : s'.external.currentFileTable? = s.external.currentFileTable?)
    (pipes : s'.external.pipes = s.external.pipes)
    (desc3 : DescriptorIs s'.external 3 (.file l.ports.model))
    (rep' : FileRep s'.external fp .checkpoint)
    (linkPrev : field s'.external fp 104 64 = field s.external fp 104 64)
    (linkNext : field s'.external fp 112 64 = field s.external fp 112 64)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atS' : atPrefix l ds' = s')
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (physical : ReaderPhysical l s')
    (kernel : KernelFacts l s') :
    ReaderFrame l ds0 H0 (.fileOpen fp H) ds' s' := by
  have g := ReaderGeom.ofFrame frame
  have view : Memory.space s'.external = Memory.space s.external := by
    unfold Memory.space; rw [curSpace]
  have fsEq : s'.external.fileSystem = s.external.fileSystem :=
    kernel.fileSystem.trans frame.kernel.fileSystem.symm
  have rd {p : BitVec 64} {n : Nat} (r : Readable s.external p n) : Readable s'.external p n :=
    Musl.Stdio.Exit.readableOfSpace view r
  have wr {p : BitVec 64} {n : Nat} (r : Writable Img.code s.external p n) :
      Writable Img.code s'.external p n :=
    Musl.Stdio.Exit.writableOfSpace view r
  have dataLoad {p : BitVec 64} {bits : Nat} (r : Readable s.external p (bits / 8))
      (hLo : 0x416fa0 ≤ p.toNat) (hHi : p.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad s'.external p bits = memLoad s.external p bits :=
    surv.load (Basic.Frame.Mapped.of_readable r) (fun w hw =>
      g.inj.apart r.1 (g.writeLow (writesOk w hw)) (g.writeDisjData hLo hHi (writesOk w hw)))
  have pipeBytesEq (id : PipeId) : pipeBytes s' id = pipeBytes s id := by
    simp only [pipeBytes, KernelData.pipe?, pipes]
  -- 1. `ReaderKept`
  have kept' : ReaderKept l ds0 s'.external := by
    intro a hProt hMapped0
    obtain ⟨hMap, hByte⟩ := frame.kept a hProt hMapped0
    have hMapped : (Memory.space s.external).mappingAt? a.toNat ≠ none := by
      rw [hMap]; exact hMapped0
    have hUser : a.toNat + 1 ≤ Memory.userLimit := by
      have h1 := hProt.2.1
      have h2 := g.stackTopLe
      have h3 : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
      omega
    refine ⟨(congrArg (fun sp : AddressSpace => sp.mappingAt? a.toNat) view).trans hMap, ?_⟩
    refine (surv.bytes a (by omega) hMapped (fun w hw => ?_)).trans hByte
    exact g.inj.apart hUser (g.writeLow (writesOk w hw)) (g.writeDisjProtected hProt (writesOk w hw))
  -- 2. `HeapInv` and `HeapAt`
  obtain ⟨pMalloc, hpJ, hb16, hHeap, hBud, hFpVal, hFpNe, _, hStdio, hConsumed, hDrained,
    hStdinEof, hGot, hTab⟩ := frame.files
  have inv' : HeapInv (heapEnv l) s'.external H := by
    have mem := g.inv.2.1
    have data := g.inv.2.2
    refine ⟨g.inv.1, ⟨?_, fun regR hReg yes => ⟨rd (mem.rw regR hReg yes).1, wr (mem.rw regR hReg yes).2⟩,
      rd mem.ctxRW.1, wr mem.ctxRW.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      have fld := mem.fields f hf
      have hWidth : 8 * f.width / 8 = f.width := by omega
      refine ⟨rd fld.1, (surv.load (n := 8 * f.width)
        (by rw [hWidth]; exact Basic.Frame.Mapped.of_readable fld.1) (fun w hw => ?_)).trans fld.2⟩
      rw [hWidth]
      exact g.inj.apart fld.1.1 (g.writeLow (writesOk w hw))
        (g.writeDisjHeapField (writesOk w hw) f hf)
    · rw [view]; exact data.budget
    · intro regR hReg x lo hi pg off found
      rw [fsEq]; exact data.noFile regR hReg x lo hi pg off (view ▸ found)
    · intro regR hReg x lo hi; rw [view]; exact data.regionsAnon regR hReg x lo hi
    · intro x hx
      obtain ⟨pos, cov⟩ := data.foreignMapped x hx
      exact ⟨pos, fun i hi => view ▸ cov i hi⟩
    · intro sp selected
      rw [curSpace] at selected
      exact data.brk sp selected
  have heapAt' : HeapAt l ds' H := by
    obtain ⟨fixed, encodes, hRec⟩ := hHeap.history
    obtain ⟨turns, rfl⟩ := pre'
    exact ⟨atS'.symm ▸ inv', hHeap.base,
      ⟨fixed, encodes, hRec.travel turns (OrdinaryTravel.noReturn noEntry frame.outside.noCrossing)⟩⟩
  -- 3. Static `FileRep` and fields in `[0x416fa0, 0x4180ac)`
  have staticRep {p : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep s.external p kind)
      (hLo : 0x416fa0 ≤ p.toNat) (hHi : p.toNat + 232 ≤ 0x4180ac) :
      FileRep s'.external p kind :=
    rep.ofFields view (fun off bits h => by
      have hFit : off + bits / 8 ≤ 232 := h
      have h233 : p.toNat + 233 ≤ Memory.userLimit := by
        have : (0x4180ac : Nat) + 1 ≤ Memory.userLimit := by decide
        omega
      have ha : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
        toNat_add_ofNat h233 (by omega)
      exact dataLoad (rep.readable.sub (by rw [ha]; omega)
        (by change _ + bits / 8 ≤ p.toNat + 232; rw [ha]; omega))
        (by rw [ha]; omega) (by rw [ha]; omega))
  have staticField {p : Ptr} {kind : Musl.Stdio.FileKind} (rep : FileRep s.external p kind)
      (hLo : 0x416fa0 ≤ p.toNat) (hHi : p.toNat + 232 ≤ 0x4180ac)
      {off bits : Nat} (hFit : off + bits / 8 ≤ 232) :
      field s'.external p off bits = field s.external p off bits := by
    have h233 : p.toNat + 233 ≤ Memory.userLimit := by
      have : (0x4180ac : Nat) + 1 ≤ Memory.userLimit := by decide
      omega
    have ha : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
      toNat_add_ofNat h233 (by omega)
    exact dataLoad (rep.readable.sub (by rw [ha]; omega)
      (by change _ + bits / 8 ≤ p.toNat + 232; rw [ha]; omega))
      (by rw [ha]; omega) (by rw [ha]; omega)
  have in8 := staticField hStdio.staticIn (by decide) (by decide) (off := 8) (bits := 64) (by decide)
  have in16 := staticField hStdio.staticIn (by decide) (by decide) (off := 16) (bits := 64) (by decide)
  have in0 := staticField hStdio.staticIn (by decide) (by decide) (off := 0) (bits := 32) (by decide)
  have out40 := staticField hStdio.staticOut (by decide) (by decide) (off := 40) (bits := 64) (by decide)
  have out56 := staticField hStdio.staticOut (by decide) (by decide) (off := 56) (bits := 64) (by decide)
  have err40 := staticField hStdio.staticErr (by decide) (by decide) (off := 40) (bits := 64) (by decide)
  have err56 := staticField hStdio.staticErr (by decide) (by decide) (off := 56) (bits := 64) (by decide)
  have err144 := staticField hStdio.staticErr (by decide) (by decide) (off := 144) (bits := 32) (by decide)
  -- 4. `PipeStdioInv`
  have stdio' : PipeStdioInv l (FileHeap.owns H) [⟨fp, .checkpoint⟩] s' := by
    refine ⟨staticRep hStdio.staticIn (by decide) (by decide),
      staticRep hStdio.staticOut (by decide) (by decide),
      staticRep hStdio.staticErr (by decide) (by decide),
      fun pair hp => ?_, physical.2, err144.trans hStdio.stderrLbf,
      ⟨rd hStdio.noThreads.1, (dataLoad hStdio.noThreads.1 (by decide) (by decide)).trans hStdio.noThreads.2⟩,
      ⟨rd hStdio.needLocks.1, (dataLoad hStdio.needLocks.1 (by decide) (by decide)).trans hStdio.needLocks.2⟩,
      ⟨rd hStdio.listLock.1, (dataLoad hStdio.listLock.1 (by decide) (by decide)).trans hStdio.listLock.2⟩,
      ⟨rd hStdio.listHead.1, wr hStdio.listHead.2⟩,
      ?_, hStdio.distinct, hStdio.kinds, hStdio.two, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rd (hStdio.references _ (by simp)).1,
          (dataLoad (hStdio.references _ (by simp)).1 (by decide) (by decide)).trans
            (hStdio.references _ (by simp)).2⟩
    · have hHead := dataLoad (p := 0x4177c0) (bits := 64) hStdio.listHead.1 (by decide) (by decide)
      have hL := hStdio.links
      simp only [Linked] at hL ⊢
      rw [hHead, linkPrev, linkNext]; exact hL
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact ⟨.inl rfl, g.own, rep', desc3⟩
    · intro f hf f' hf' hne
      obtain rfl := List.mem_singleton.mp hf
      obtain rfl := List.mem_singleton.mp hf'
      exact (hne rfl).elim
    · intro f hf r hr
      exact Apart.of_space' view (hStdio.staticApart f hf r hr)
    · obtain ⟨nIn, bufIn, hBuf, hEqIn⟩ := hStdio.input
      have hExt := hBuf.extent
      rw [hConsumed] at hExt
      have hZero : bufIn.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp hZero
      refine ⟨nIn, [], ⟨by rw [in8, in16, hConsumed]; simp, by simp, by simp⟩,
        by rw [pipeBytesEq]; exact hEqIn⟩
    · have hB := hStdio.budget
      unfold CutCharge stdoutPending stderrPending filePending at hB ⊢
      have ho40 : memLoad s'.external (0x417220 + 40) 64 = memLoad s.external (0x417220 + 40) 64 := out40
      have ho56 : memLoad s'.external (0x417220 + 56) 64 = memLoad s.external (0x417220 + 56) 64 := out56
      have he40 : memLoad s'.external (0x417020 + 40) 64 = memLoad s.external (0x417020 + 40) 64 := err40
      have he56 : memLoad s'.external (0x417020 + 56) 64 = memLoad s.external (0x417020 + 56) 64 := err56
      rw [pipeBytesEq, ho40, ho56, he40, he56]
      exact hB
  -- 5. Remaining `ReaderFiles` fields
  have gotRd : Readable s.external 0x416fd8 8 := by
    have hRef := (hStdio.references (0x416fd0, stdout) (by decide)).1
    refine ⟨by decide, fun i hi => ?_⟩
    obtain ⟨mp, found, perm⟩ := hRef.2 0 (by decide)
    refine ⟨mp, ?_, perm⟩
    change (Memory.space s.external).mapping? ((0x416fd8 + i) / 4096) = some mp
    change (Memory.space s.external).mapping? (0x416fd0 / 4096) = some mp at found
    rw [show (0x416fd8 + i) / 4096 = 0x416fd0 / 4096 by omega]
    exact found
  have files' : ReaderFiles l H0 (.fileOpen fp H) ds' s' := by
    refine ⟨pMalloc, hpJ, hb16, heapAt', hBud, hFpVal, hFpNe, desc3, stdio',
      by unfold ExitFile.consumed at *; rw [in8, in16]; exact hConsumed,
      by unfold ExitFile.drained at *; rw [out40, out56]; exact hDrained,
      fun h => by rw [in0] at h; rw [pipeBytesEq]; exact hStdinEof h,
      (dataLoad gotRd (by decide) (by decide)).trans hGot, ?_⟩
    obtain ⟨tab, hSel, hNone⟩ := hTab
    exact ⟨tab, table.trans hSel, hNone⟩
  -- 6. `ReaderStatics`
  have noOutput' : NoOutputYet l s' := by
    have hOld := frame.statics.noOutput
    have ho40 : memLoad s'.external (0x417220 + 40) 64 = memLoad s.external (0x417220 + 40) 64 := out40
    have ho56 : memLoad s'.external (0x417220 + 56) 64 = memLoad s.external (0x417220 + 56) 64 := out56
    have he40 : memLoad s'.external (0x417020 + 40) 64 = memLoad s.external (0x417020 + 40) 64 := err40
    have he56 : memLoad s'.external (0x417020 + 56) 64 = memLoad s.external (0x417020 + 56) 64 := err56
    refine ⟨by rw [pipeBytesEq]; exact hOld.sink, ?_, ?_⟩
    · unfold stdoutPending filePending at *; rw [ho40, ho56]; exact hOld.stdout
    · unfold stderrPending filePending at *; rw [he40, he56]; exact hOld.stderr
  have rodata' : RodataAtLaunch s'.external := by
    have hRo := frame.statics.rodata
    refine ⟨fun a n lo hi => rd (hRo.access a n lo hi), fun a lo hi => ?_, hRo.inj.of_space view⟩
    have hRdA := hRo.access a 1 lo (by omega)
    have hMapA : (Memory.space s.external).mappingAt? a.toNat ≠ none := by
      obtain ⟨mp, found, _⟩ := hRdA.2 0 (by decide)
      simpa using (show (Memory.space s.external).mappingAt? (a.toNat + 0) ≠ none by rw [found]; simp)
    refine (surv.bytes a (by have := hRdA.1; omega) hMapA (fun w hw => ?_)).trans (hRo.byte a lo hi)
    exact g.inj.apart hRdA.1 (g.writeLow (writesOk w hw)) (g.writeDisjRodata lo (by omega) (writesOk w hw))
  have statics' : ReaderStatics l ds0 s' := by
    exact ⟨⟨rd frame.statics.stderrPtr.1,
        (dataLoad frame.statics.stderrPtr.1 (by decide) (by decide)).trans frame.statics.stderrPtr.2⟩,
      wr frame.statics.errnoWrite,
      ⟨rd frame.statics.tls.1,
        (dataLoad frame.statics.tls.1 (by decide) (by decide)).trans frame.statics.tls.2⟩,
      noOutput', rodata', by rw [view]; exact frame.statics.zero,
      frame.statics.mainWindow.of_space view,
      frame.statics.floor, frame.statics.align, frame.statics.top⟩
  exact ⟨frame.ex0, frame.cut0, frame.here0, frame.prefix_.trans pre', ex, atS',
    frame.outside.travel pre' noEntry, kept', files', statics', kernel, physical,
    frame.allocationsAfterNoEntry pre' noEntry⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ReaderFileFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations ProvableZdr.Mallocng
open ProvableZdr.Llama2c.Parts.Checkpoint.ReaderFileFrame

private theorem seekCurKernel {a : Seek.Activation} {mid rs} {fd : Nat} {inode : FileId}
    (post : Seek.Timer.Post a mid rs) (curMode : (word a.caller.args 2).setWidth 32 = 1) :
    mid.store.currentSpace? = a.caller.mem.currentSpace? ∧
    mid.store.currentFileTable? = a.caller.mem.currentFileTable? ∧
    mid.store.pipes = a.caller.mem.pipes ∧
    (DescriptorIs a.caller.mem fd (.file inode) → DescriptorIs mid.store fd (.file inode)) := by
  obtain ⟨_, space, _, sbefore, tid, args, start, before, inc, cur, _, _, _, _, mode, _, _,
    resumed, back, late⟩ := post
  rw [curMode] at mode
  change args.arg3 = 1 at mode
  rw [mode] at back
  change PhaseChanged sbefore.external resumed tid at back
  have hTab : mid.store.currentFileTable? = a.caller.mem.currentFileTable? :=
    (expiredSelection late).1.trans
      ((Close.phase_table back (inc.current.trans cur)).trans
        ((Close.phase_table inc cur).trans (expiredSelection before).1))
  have hPipes : mid.store.pipes = a.caller.mem.pipes :=
    (timersPipes late).trans
      ((congrArg KernelData.pipes back.eq_tasks).trans
        ((congrArg KernelData.pipes inc.eq_tasks).trans (timersPipes before)))
  refine ⟨space, hTab, hPipes, fun hD => ?_⟩
  have h1 := descAfterTimers before hD
  have h2 := (ReadFile.KernelFrame.phase inc cur).desc fd (.file inode) h1
  have h3 := (ReadFile.KernelFrame.phase back (inc.current.trans cur)).desc fd (.file inode) h2
  exact descAfterTimers late h3

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem afterFtell {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFtellType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame pre file args regs entry post
    pre' ex atY noEntry store physical kernel
  obtain ⟨⟨hArgs, hMem⟩, hReady⟩ := pre
  obtain ⟨nominal, ⟨hPost, _⟩, hExp, _⟩ := post
  have hStore : o.store = y.machine.external := store
  have g := ReaderGeom.ofFrame frame
  -- `Frame.Survives` from `ftellSurvives` + trailing `TimersExpired`
  have hSurvNom : Basic.Frame.Survives a.caller.mem nominal.store [(a.caller.rsp - 24, 24)] :=
    TimerReader.ftellSurvives hReady hPost
  have hSurv : Basic.Frame.Survives x.machine.external y.machine.external [(a.caller.rsp - 24, 24)] := by
    rw [hMem, ← hStore]
    exact hSurvNom.congr hExp.memory.1 hExp.memory.2.1
  -- Kernel state preservation across `Ftell.Public.Timer.Post` + `TimersExpired`
  obtain ⟨_, _, core, tail, _, _, _, inner, _, mid, child, seek, time⟩ := hPost
  have hOuterFr := Fflush.pushFrame a.caller
  have hInnerFr := Ftell.linkedFrame core
  have hOuterSpace : core.mem.currentSpace? = a.caller.mem.currentSpace? :=
    tail.memory ▸ keptCurrentSpace hOuterFr
  have hOuterTab : core.mem.currentFileTable? = a.caller.mem.currentFileTable? :=
    tail.memory ▸ keptTable hOuterFr
  have hOuterPipes : core.mem.pipes = a.caller.mem.pipes :=
    tail.memory ▸ keptPipes hOuterFr
  have hOuterDesc : DescriptorIs a.caller.mem 3 (.file l.ports.model) →
      DescriptorIs core.mem 3 (.file l.ports.model) :=
    tail.memory ▸ (ReadFile.KernelFrame.kept hOuterFr).desc 3 (.file l.ports.model)
  have hInnerSpace : inner.mem.currentSpace? = core.mem.currentSpace? :=
    child.memory ▸ keptCurrentSpace hInnerFr
  have hInnerTab : inner.mem.currentFileTable? = core.mem.currentFileTable? :=
    child.memory ▸ keptTable hInnerFr
  have hInnerPipes : inner.mem.pipes = core.mem.pipes :=
    child.memory ▸ keptPipes hInnerFr
  have hInnerDesc : DescriptorIs core.mem 3 (.file l.ports.model) →
      DescriptorIs inner.mem 3 (.file l.ports.model) :=
    child.memory ▸ (ReadFile.KernelFrame.kept hInnerFr).desc 3 (.file l.ports.model)
  have hMode : (word inner.args 2).setWidth 32 = 1 := by
    rw [child.mode]; rfl
  obtain ⟨hSeekSpace, hSeekTab, hSeekPipes, hSeekDesc⟩ := seekCurKernel (fd := 3) (inode := l.ports.model) seek hMode
  have hAllExp := timersTrans time hExp
  have hCurSpace : y.machine.external.currentSpace? = x.machine.external.currentSpace? := by
    rw [← hStore, hMem]
    exact hAllExp.memory.1.trans (hSeekSpace.trans (hInnerSpace.trans hOuterSpace))
  have hTab : y.machine.external.currentFileTable? = x.machine.external.currentFileTable? := by
    rw [← hStore, hMem]
    exact (expiredSelection hAllExp).1.trans (hSeekTab.trans (hInnerTab.trans hOuterTab))
  have hPipes : y.machine.external.pipes = x.machine.external.pipes := by
    rw [← hStore, hMem]
    exact (timersPipes hAllExp).trans (hSeekPipes.trans (hInnerPipes.trans hOuterPipes))
  obtain ⟨_, _, _, _, _, _, _, hDesc3Old, hStdio, _, _, _, _, _⟩ := frame.files
  have hDesc3 : DescriptorIs y.machine.external 3 (.file l.ports.model) := by
    rw [← hStore]
    exact descAfterTimers hAllExp (hSeekDesc (hInnerDesc (hOuterDesc (hMem ▸ hDesc3Old))))
  -- Show `(a.caller.rsp - 24, 24)` is a `ReaderCallWrite`
  have hRsp : a.caller.rsp = readerSp l ds0 - 96 := by
    change word a.caller.args 4 = _
    rw [args, regs.rsp]
  have hWrite : ReaderCallWrite l ds0 fp (a.caller.rsp - 24, 24) := by
    left
    have := g.spLo; have := g.spSub4096; have := g.spSub48; have := g.spSub96
    rw [hRsp]
    change (readerSp l ds0 - 4096).toNat ≤ (readerSp l ds0 - 96 - 24).toNat ∧
      (readerSp l ds0 - 96 - 24).toNat + 24 ≤ (readerSp l ds0 - 48).toNat
    bv_omega
  have hWritesOk : ∀ w ∈ [(a.caller.rsp - 24, 24)], ReaderCallWrite l ds0 fp w := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact hWrite
  -- `fp` is completely untouched by `(a.caller.rsp - 24, 24)`
  have hView : Memory.space y.machine.external = Memory.space x.machine.external := by
    unfold Memory.space; rw [hCurSpace]
  have hRep0 : FileRep x.machine.external fp .checkpoint :=
    (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1
  have hFpDisjWrite : NumDisjoint (fp, Musl.Stdio.fileBytes) (a.caller.rsp - 24, 24) := by
    have hSubFp : Within (fp, Musl.Stdio.fileBytes) (fp, allocationBytes) :=
      ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
    have hSubW : Within (a.caller.rsp - 24, 24)
        (BitVec.ofNat 64 (readerStackBot l), readerStackTop l - readerStackBot l) := by
      have := g.spLo; have := g.spSub96; have := g.stackBotLe
      have := g.spTopLeStackTop; have := g.stackBotLeTop
      change (BitVec.ofNat 64 (readerStackBot l)).toNat ≤ (a.caller.rsp - 24).toNat ∧
        (a.caller.rsp - 24).toNat + 24 ≤
          (BitVec.ofNat 64 (readerStackBot l)).toNat + (readerStackTop l - readerStackBot l)
      rw [g.stackBotNat, hRsp]
      have h120 : (readerSp l ds0 - 96 - 24).toNat = (readerSp l ds0).toNat - 120 := by bv_omega
      omega
    exact NumDisjoint.within hSubFp hSubW g.fpDisjStack
  have hFpField : ∀ (off bits : Nat), off + bits / 8 ≤ 232 →
      field y.machine.external fp off bits = field x.machine.external fp off bits := by
    intro off bits hFit
    have h233 : fp.toNat + 233 ≤ Memory.userLimit := by
      have := g.fpLow; unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at this; omega
    have ha : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off := toNat_add_ofNat h233 (by omega)
    have hRd := hRep0.readable.sub (by rw [ha]; omega)
      (by change _ + bits / 8 ≤ fp.toNat + 232; rw [ha]; omega)
    refine hSurv.load (Basic.Frame.Mapped.of_readable hRd) (fun w hw => ?_)
    obtain rfl := List.mem_singleton.mp hw
    have hPart : Within (fp + BitVec.ofNat 64 off, bits / 8) (fp, Musl.Stdio.fileBytes) := by
      change fp.toNat ≤ _ ∧ (fp + BitVec.ofNat 64 off).toNat + bits / 8 ≤ fp.toNat + 232
      rw [ha]; omega
    exact g.inj.apart hRd.1 (g.writeLow hWrite)
      (NumDisjoint.within hPart ⟨Nat.le_refl _, Nat.le_refl _⟩ hFpDisjWrite)
  have hRep' : FileRep y.machine.external fp .checkpoint :=
    hRep0.ofFields hView (fun off bits h => hFpField off bits h)
  exact readerFrameAfterFileCall frame hSurv hWritesOk hCurSpace hTab hPipes hDesc3 hRep'
    (hFpField 104 64 (by decide)) (hFpField 112 64 (by decide))
    pre' ex atY noEntry physical kernel

end ProvableZdr.Llama2c.Parts.Checkpoint
