import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRawOpen
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpen

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure ProvableZdr.Mallocng

private theorem timersExpired_pipes {a b : KernelData} (h : TimersExpired a b) :
    b.pipes = a.pipes := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem timersExpired_backing_memLoad {a b : KernelData} (h : TimersExpired a b)
    (p : BitVec 64) (bits : Nat) : memLoad b p bits = memLoad a p bits :=
  Musl.memLoad_of_memory h.memory.1 h.memory.2.1 p bits

private theorem readerStackTop_le (l : Launch) :
    readerStackTop l ≤ AddressSpace.userAddressLimit :=
  l.ok.loaded.choose_spec.choose_spec.2.1.stackBelow

private theorem errnoSlotOf_eq {l : Launch} {ds0 : List Decision} {v : Regs} {m : KernelData}
    (regs : ReaderCallEntry l ds0 v)
    (tls : memLoad m 0x418078 64 = 0x418078) :
    Musl.errnoSlotOf v m = 0x4180ac := by
  unfold Musl.errnoSlotOf Musl.errnoSlot
  have hfs : v[53].get 64 = 0x418078 := regs.fs
  rw [hfs, tls]
  decide

private theorem wrapperFrame_eq {l : Launch} {ds0 : List Decision} {v : Regs} (regs : ReaderCallEntry l ds0 v) :
    Musl.wrapperFrame v Musl.openDepth = (readerSp l ds0 - 224, 128) := by
  unfold Musl.wrapperFrame Musl.openDepth
  have hrsp : v[4].get 64 = readerSp l ds0 - 96 := regs.rsp
  rw [hrsp]
  congr 1
  bv_omega

/-- Every byte outside the wrapper frame `[sp0 - 224, sp0 - 96)` and the aligned errno lane
    `[0x4180a8, 0x4180b0)` keeps its value across `open`. -/
private theorem byte_preserved {l : Launch} {ds0 : List Decision} {v : Regs} {m m' : KernelData}
    (regs : ReaderCallEntry l ds0 v)
    (floor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat)
    (align : (readerSp l ds0).toNat % 16 = 8)
    (top : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (inj : AllInjective m)
    (hload : ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit →
      Apart m a 8 (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth →
      Apart m a 8 (0x4180ac : BitVec 64) 4 →
      memLoad m' a 64 = memLoad m a 64)
    {a : BitVec 64} (low : a.toNat < Memory.userLimit)
    (awayFrame : a.toNat < (readerSp l ds0 - 224).toNat ∨ (readerSp l ds0 - 96).toNat ≤ a.toNat)
    (awayErrno : a.toNat < 0x4180a8 ∨ 0x4180b0 ≤ a.toNat) :
    memByte m' a = memByte m a := by
  let lane : BitVec 64 := BitVec.ofNat 64 (a.toNat / 8 * 8)
  have huser : Memory.userLimit = 2 ^ 47 := rfl
  have hual : AddressSpace.userAddressLimit = 2 ^ 47 - 4096 := rfl
  have hlane : lane.toNat = a.toNat / 8 * 8 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := a.isLt
    omega
  have hbound : lane.toNat + 8 ≤ Memory.userLimit := by rw [huser] at low ⊢; rw [hlane]; omega
  have h224 : (readerSp l ds0 - 224).toNat = (readerSp l ds0).toNat - 224 :=
    rsp_sub_toNat (k := 224) (by omega)
  have h96 : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
    rsp_sub_toNat (k := 96) (by omega)
  have hwf : (Musl.wrapperFrame v Musl.openDepth).1 = readerSp l ds0 - 224 := by
    rw [wrapperFrame_eq regs]
  have hwfLim : (Musl.wrapperFrame v Musl.openDepth).1.toNat + Musl.openDepth ≤ Memory.userLimit := by
    rw [hwf, h224]; change _ + 128 ≤ _; rw [huser]; rw [hual] at top; omega
  have hDisjFrame : NumDisjoint (lane, 8) (Musl.wrapperFrame v Musl.openDepth) := by
    change lane.toNat + 8 ≤ (Musl.wrapperFrame v Musl.openDepth).1.toNat ∨
      (Musl.wrapperFrame v Musl.openDepth).1.toNat + 128 ≤ lane.toNat
    rw [hlane, hwf, h224]
    rw [h224, h96] at awayFrame
    omega
  have hDisjErrno : NumDisjoint (lane, 8) ((0x4180ac : BitVec 64), 4) := by
    change lane.toNat + 8 ≤ (0x4180ac : BitVec 64).toNat ∨ (0x4180ac : BitVec 64).toNat + 4 ≤ lane.toNat
    rw [hlane]
    change _ ≤ 0x4180ac ∨ 0x4180ac + 4 ≤ _
    omega
  have hEq := hload lane hbound (inj.apart hbound hwfLim hDisjFrame)
    (inj.apart hbound (by decide : (0x4180ac : BitVec 64).toNat + 4 ≤ Memory.userLimit) hDisjErrno)
  have hb := memByte_of_memLoad_eq hEq (a.toNat % 8) (by omega)
  have haddr : lane + BitVec.ofNat 64 (a.toNat % 8) = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hlane, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (by omega : a.toNat % 8 < 2 ^ 64),
      show a.toNat / 8 * 8 + a.toNat % 8 = a.toNat by omega, Nat.mod_eq_of_lt this]
  rwa [haddr] at hb

private theorem load_preserved {l : Launch} {ds0 : List Decision} {v : Regs} {m m' : KernelData}
    (regs : ReaderCallEntry l ds0 v)
    (floor : 0x419000 + 2304 ≤ (readerSp l ds0).toNat)
    (align : (readerSp l ds0).toNat % 16 = 8)
    (top : (readerSp l ds0).toNat ≤ AddressSpace.userAddressLimit)
    (inj : AllInjective m)
    (hload : ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit →
      Apart m a 8 (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth →
      Apart m a 8 (0x4180ac : BitVec 64) 4 →
      memLoad m' a 64 = memLoad m a 64)
    {p : BitVec 64} {bits : Nat}
    (low : p.toNat + bits / 8 ≤ Memory.userLimit)
    (awayFrame : p.toNat + bits / 8 ≤ (readerSp l ds0 - 224).toNat ∨ (readerSp l ds0 - 96).toNat ≤ p.toNat)
    (awayErrno : p.toNat + bits / 8 ≤ 0x4180a8 ∨ 0x4180b0 ≤ p.toNat) :
    memLoad m' p bits = memLoad m p bits := by
  apply memLoad_congr
  intro i hi
  have haddr := LinuxUserProofs.toNat_add_ofNat low hi
  apply byte_preserved regs floor align top inj hload (by rw [haddr]; omega)
  · rw [haddr]; omega
  · rw [haddr]; omega

private theorem offHeap_frame {l : Launch} {ds0 : List Decision} {H0 : HeapState}
    {ph : ReaderPhase} {ds : List Decision} {s : KernelState} {H : HeapState}
    (frame : ReaderFrame l ds0 H0 ph ds s)
    (inv : HeapInv (heapEnv l) s.external H) :
    OffHeapRange H (readerSp l ds0 - 224, 128) := by
  have floor := frame.statics.floor
  have top := frame.statics.top
  have hual : AddressSpace.userAddressLimit = 2 ^ 47 - 4096 := rfl
  have huser : Memory.userLimit = 2 ^ 47 := rfl
  have h224 : (readerSp l ds0 - 224).toNat = (readerSp l ds0).toNat - 224 :=
    rsp_sub_toNat (k := 224) (by omega)
  have hlow : (readerSp l ds0 - 224).toNat + 128 ≤ Memory.userLimit := by
    rw [h224, huser]; rw [hual] at top; omega
  have hsf := frame.cut0.extra.locals.layout.stackForeign
  obtain ⟨rF, hrF, hloF, hhiF⟩ := hsf
  have hwin0 := frame.cut0.extra.locals.heap.window
  have hwinBase : (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat =
      (readerSp l ds0 + 24 + 968).toNat - 32712 := hwin0.base
  have hwinLow : 32712 ≤ (readerSp l ds0 + 24 + 968).toNat := hwin0.low
  change rF.1.toNat ≤ (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat at hloF
  change (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤
    rF.1.toNat + rF.2 at hhiF
  have htopBase : (readerSp l ds0 + 24 + 968).toNat = (readerSp l ds0).toNat + 992 := by
    have : readerSp l ds0 + 24 + 968 = readerSp l ds0 + 992 := by bv_omega
    rw [this, BitVec.toNat_add, show (992 : BitVec 64).toNat = 992 from rfl]
    rw [hual] at top
    omega
  have hsubBase : (readerSp l ds0 + 24 + 968 - BitVec.ofNat 64 32712).toNat =
      (readerSp l ds0).toNat + 992 - 32712 := by
    rw [hwinBase, htopBase]
  have hWithin : Within (readerSp l ds0 - 224, 128) rF := by
    refine ⟨Nat.le_trans hloF ?_, Nat.le_trans ?_ hhiF⟩
    · dsimp only at *; rw [hsubBase, h224]; omega
    · dsimp only at *; rw [hsubBase, h224]; rw [htopBase] at hwinLow; omega
  refine ⟨hlow, fun r hr => ?_, ?_, ?_⟩
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWithin (inv.1.regionsForeign r hr rF hrF)
  · left; change ctxAddr.toNat + ctxSize ≤ (readerSp l ds0 - 224).toNat
    rw [h224]; change 0x417400 + 0x3a0 ≤ _; omega
  · intro f hf
    have hstat : (rodataFields ++ globalFields).all (fun g => decide (g.addr.toNat + g.width ≤ 0x419000)) = true := by
      decide +kernel
    have hfb := of_decide_eq_true (List.all_eq_true.mp hstat f hf)
    left
    change f.addr.toNat + f.width ≤ (readerSp l ds0 - 224).toNat
    rw [h224]; omega

private theorem offHeap_errno {l H m}
    (hdataSeg : ((0x416fa0 : BitVec 64), 0x1220) ∈ (heapEnv l).foreign)
    (inv : HeapInv (heapEnv l) m H) :
    OffHeapRange H ((0x4180a8 : BitVec 64), 8) := by
  have hWithin : Within ((0x4180a8 : BitVec 64), 8) ((0x416fa0 : BitVec 64), 0x1220) := by
    unfold Within; decide
  refine ⟨by decide, fun r hr => ?_, by unfold NumDisjoint; decide, ?_⟩
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWithin
      (inv.1.regionsForeign r hr _ hdataSeg)
  · intro f hf
    have hstat : (rodataFields ++ globalFields).all
        (fun g => decide (g.addr.toNat + g.width ≤ 0x4180a8 ∨ 0x4180b0 ≤ g.addr.toNat)) = true := by
      decide +kernel
    have hfb := of_decide_eq_true (List.all_eq_true.mp hstat f hf)
    unfold NumDisjoint Field.range
    simpa only [show ((0x4180a8 : BitVec 64)).toNat = 0x4180a8 from rfl] using hfb

/-- Transport all memory-level clauses of `ReaderFrame` (everything except the
    phase-specific descriptor/inode facts) across an `open` call. -/
private theorem transport_common {l ds0 H0 ds ds' v} {x y : LinuxUserProofs.VM.State image} {H}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (regs : ReaderCallEntry l ds0 v)
    (heapAt : HeapAt l ds H)
    (stdioInv : Concrete.StdioInv l x.machine H)
    (exitTable : Llama2c.Main.Exit.ExitFileTable [] x.machine.external)
    (pre' : ds <+: ds')
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (physical : ReaderPhysical l y.machine)
    (hsp : y.machine.external.currentSpace? = x.machine.external.currentSpace?)
    (hfs : y.machine.external.fileSystem = x.machine.external.fileSystem)
    (hpipes : y.machine.external.pipes = x.machine.external.pipes)
    (hload : ∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit →
      Apart x.machine.external a 8 (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth →
      Apart x.machine.external a 8 (0x4180ac : BitVec 64) 4 →
      memLoad y.machine.external a 64 = memLoad x.machine.external a 64) :
    ReaderKept l ds0 y.machine.external ∧
    ReaderStatics l ds0 y.machine ∧
    HeapAt l ds' H ∧
    Concrete.StdioInv l y.machine H ∧
    Llama2c.Main.Exit.ExitFileTable [] y.machine.external := by
  let m := x.machine.external
  let m' := y.machine.external
  have hspace : Memory.space m' = Memory.space m := congrArg (·.getD {}) hsp
  obtain ⟨above, hwin, habove⟩ := frame.statics.window
  have inj : AllInjective m := hwin.injective
  have floor := frame.statics.floor
  have align := frame.statics.align
  have top := frame.statics.top
  have h224 : (readerSp l ds0 - 224).toNat = (readerSp l ds0).toNat - 224 :=
    rsp_sub_toNat (k := 224) (by omega)
  have h96 : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
    rsp_sub_toNat (k := 96) (by omega)
  have h48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 :=
    rsp_sub_toNat (k := 48) (by omega)
  have hual : AddressSpace.userAddressLimit = 2 ^ 47 - 4096 := rfl
  have huser : Memory.userLimit = 2 ^ 47 := rfl
  have rd {p n} (r : Readable m p n) : Readable m' p n :=
    ⟨r.1, Accessible.of_space' hspace r.2⟩
  have wr {p n} (w : Writable Img.code m p n) : Writable Img.code m' p n :=
    ⟨w.1, Accessible.of_space' hspace w.2.1, fun b hb => Apart.of_space' hspace (w.2.2 b hb)⟩
  have lowLoad {p : BitVec 64} {bits : Nat} (hhi : p.toNat + bits / 8 ≤ 0x4180a8) :
      memLoad m' p bits = memLoad m p bits :=
    load_preserved regs floor align top inj hload
      (by rw [huser]; omega) (.inl (by rw [h224]; omega)) (.inl hhi)
  have pipeEq (id : PipeId) : pipeBytes y.machine id = pipeBytes x.machine id := by
    unfold pipeBytes KernelData.pipe?
    change ((m'.pipes.get? id).map _).getD [] = ((m.pipes.get? id).map _).getD []
    rw [hpipes]
  have kept : ReaderKept l ds0 m' := by
    intro a hprot hmap
    have hstackTop := readerStackTop_le l
    have hlow : a.toNat < Memory.userLimit := by
      have := hprot.2.1; rw [huser]; rw [hual] at hstackTop; omega
    have hge := hprot.1
    rw [h48] at hge
    have hb : memByte m' a = memByte m a :=
      byte_preserved regs floor align top inj hload hlow
        (.inr (by rw [h96]; omega)) (.inr (by omega))
    have old := frame.kept a hprot hmap
    exact ⟨by rw [hspace]; exact old.1, hb.trans old.2⟩
  have rodata : RodataAtLaunch m' := by
    refine ⟨fun a n lo hi => rd (frame.statics.rodata.access a n lo hi), ?_,
      frame.statics.rodata.inj.of_space hspace⟩
    intro a lo hi
    have hb : memByte m' a = memByte m a :=
      byte_preserved regs floor align top inj hload
        (by rw [huser]; omega) (.inl (by rw [h224]; omega)) (.inl (by omega))
    exact hb.trans (frame.statics.rodata.byte a lo hi)
  have hstdout40 : memLoad m' (Musl.Stdio.stdout + 40) 64 = memLoad m (Musl.Stdio.stdout + 40) 64 :=
    lowLoad (by decide)
  have hstdout56 : memLoad m' (Musl.Stdio.stdout + 56) 64 = memLoad m (Musl.Stdio.stdout + 56) 64 :=
    lowLoad (by decide)
  have hstderr40 : memLoad m' (Musl.Stdio.stderr + 40) 64 = memLoad m (Musl.Stdio.stderr + 40) 64 :=
    lowLoad (by decide)
  have hstderr56 : memLoad m' (Musl.Stdio.stderr + 56) 64 = memLoad m (Musl.Stdio.stderr + 56) 64 :=
    lowLoad (by decide)
  have statics : ReaderStatics l ds0 y.machine := by
    refine ⟨⟨rd frame.statics.stderrPtr.1, (lowLoad (by decide)).trans frame.statics.stderrPtr.2⟩,
      wr frame.statics.errnoWrite,
      ⟨rd frame.statics.tls.1, (lowLoad (by decide)).trans frame.statics.tls.2⟩,
      ?_, rodata, by rw [hspace]; exact frame.statics.zero,
      frame.statics.mainWindow.of_space hspace, floor, align, top⟩
    refine ⟨(pipeEq l.ports.sink).trans frame.statics.noOutput.sink, ?_, ?_⟩
    · change (memLoad m' (0x417220 + 40) 64).toNat - (memLoad m' (0x417220 + 56) 64).toNat = 0
      rw [show (0x417220 : BitVec 64) = Musl.Stdio.stdout from rfl, hstdout40, hstdout56]
      exact frame.statics.noOutput.stdout
    · change (memLoad m' (0x417020 + 40) 64).toNat - (memLoad m' (0x417020 + 56) 64).toNat = 0
      rw [show (0x417020 : BitVec 64) = Musl.Stdio.stderr from rfl, hstderr40, hstderr56]
      exact frame.statics.noOutput.stderr
  have heapInv : HeapInv (heapEnv l) m' H := by
    have inv0 : HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ heapAt.inv
    have offF := offHeap_frame frame inv0
    have offE := offHeap_errno frame.cut0.extra.locals.layout.dataSeg inv0
    refine ⟨inv0.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro f hf
      obtain ⟨rfd, hval⟩ := inv0.2.1.fields f hf
      have djF := fieldApart inv0.1.layout offF hf
      have djE := fieldApart inv0.1.layout offE hf
      refine ⟨rd rfd, Eq.trans ?_ hval⟩
      apply memLoad_congr
      intro i hi
      have hwi : i < f.width := by omega
      have haddr := LinuxUserProofs.toNat_add_ofNat rfd.1 hwi
      have hlo : (f.addr + BitVec.ofNat 64 i).toNat < Memory.userLimit := by
        rw [haddr]; have := rfd.1; omega
      apply byte_preserved regs floor align top inj hload hlo
      · rw [haddr]
        change f.addr.toNat + f.width ≤ (readerSp l ds0 - 224).toNat ∨
          (readerSp l ds0 - 224).toNat + 128 ≤ f.addr.toNat at djF
        rw [h224] at djF ⊢; rw [h96]; omega
      · rw [haddr]
        change f.addr.toNat + f.width ≤ (0x4180a8 : BitVec 64).toNat ∨
          (0x4180a8 : BitVec 64).toNat + 8 ≤ f.addr.toNat at djE
        change _ < 0x4180a8 ∨ 0x4180b0 ≤ _
        have : (0x4180a8 : BitVec 64).toNat = 0x4180a8 := rfl
        omega
    · intro r hr hk
      exact ⟨rd (inv0.2.1.rw r hr hk).1, wr (inv0.2.1.rw r hr hk).2⟩
    · exact ⟨rd inv0.2.1.ctxRW.1, wr inv0.2.1.ctxRW.2⟩
    · rw [hspace]; exact inv0.2.2.budget
    · intro r hr a lo hi p off loc
      rw [hfs]; rw [hspace] at loc; exact inv0.2.2.noFile r hr a lo hi p off loc
    · intro r hr a lo hi
      rw [hspace]; exact inv0.2.2.regionsAnon r hr a lo hi
    · intro r hr
      rw [hspace]; exact inv0.2.2.foreignMapped r hr
    · intro sp hsel
      rw [hsp] at hsel; exact inv0.2.2.brk sp hsel
  have heapAt' : HeapAt l ds' H := by
    obtain ⟨turns, rfl⟩ := pre'
    obtain ⟨fixed, enc, hist⟩ := heapAt.history
    refine ⟨atY.symm ▸ heapInv, heapAt.base, fixed, enc,
      hist.travel turns (OrdinaryTravel.noReturn noEntry frame.outside.noCrossing)⟩
  have fileRepKeep {p : Ptr} {kind : Musl.Stdio.FileKind} (hrep : FileRep m p kind)
      (hhi : p.toNat + Musl.Stdio.fileBytes ≤ 0x4180a8) : FileRep m' p kind := by
    apply hrep.ofFields hspace
    intro off bits hfit
    unfold field
    have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
      LinuxUserProofs.toNat_add_ofNat (n := Musl.Stdio.fileBytes + 1) (by rw [huser]; omega) (by omega)
    exact lowLoad (by rw [hadd]; omega)
  have hIn := fileRepKeep stdioInv.staticIn (by decide)
  have hOut := fileRepKeep stdioInv.staticOut (by decide)
  have hErr := fileRepKeep stdioInv.staticErr (by decide)
  have hNoFiles : memLoad m' 0x4177c0 64 = 0 :=
    (lowLoad (by decide)).trans stdioInv.noFiles
  have stdioInv' : Concrete.StdioInv l y.machine H := by
    refine ⟨hIn, hOut, hErr, ?_,
      ⟨rd stdioInv.threads.1, (lowLoad (by decide)).trans stdioInv.threads.2⟩,
      ⟨rd stdioInv.locks.1, (lowLoad (by decide)).trans stdioInv.locks.2⟩,
      ⟨rd stdioInv.listLock.1, (lowLoad (by decide)).trans stdioInv.listLock.2⟩,
      ⟨rd stdioInv.listHead.1, wr stdioInv.listHead.2⟩,
      ⟨[], hNoFiles, by simp, by simp, by simp, by simp, by simp, by simp⟩,
      ?_, ?_, physical.2, ?_, hNoFiles, rodata,
      (lowLoad (by decide)).trans stdioInv.gotFdopen⟩
    · intro pair hp
      have hbound : pair.1.toNat + 8 ≤ 0x4180a8 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨rd (stdioInv.references pair hp).1, (lowLoad hbound).trans (stdioInv.references pair hp).2⟩
    · rw [pipeEq l.ports.source]; exact stdioInv.input
    · intro hflag
      have hf0 : field m' Musl.Stdio.stdin 0 32 = field m Musl.Stdio.stdin 0 32 := lowLoad (by decide)
      have hf8 : field m' Musl.Stdio.stdin 8 64 = field m Musl.Stdio.stdin 8 64 := lowLoad (by decide)
      have hf16 : field m' Musl.Stdio.stdin 16 64 = field m Musl.Stdio.stdin 16 64 := lowLoad (by decide)
      rw [hf0] at hflag
      obtain ⟨hsrc, hcur⟩ := stdioInv.eof hflag
      exact ⟨(pipeEq l.ports.source).trans hsrc, hf8.trans (hcur.trans hf16.symm)⟩
    · unfold CutCharge stdoutPending stderrPending filePending
      rw [pipeEq l.ports.sink,
        show (0x417220 : BitVec 64) = Musl.Stdio.stdout from rfl,
        show (0x417020 : BitVec 64) = Musl.Stdio.stderr from rfl,
        hstdout40, hstdout56, hstderr40, hstderr56]
      exact stdioInv.budget
  have exitTable' : Llama2c.Main.Exit.ExitFileTable [] m' := by
    refine ⟨.inl rfl, rd exitTable.head, wr exitTable.headWritable, hNoFiles, ?_,
      ⟨rd exitTable.flag.1, (lowLoad (by decide)).trans exitTable.flag.2⟩, hErr, ?_, ?_⟩
    · intro r hr
      have hbound : r.1.toNat + 8 ≤ 0x4180a8 := by
        simp only [Musl.Stdio.Exit.refs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      exact ⟨rd (exitTable.refs r hr).1, (lowLoad hbound).trans (exitTable.refs r hr).2⟩
    · rintro p (rfl | rfl | rfl | ⟨_, h, _⟩)
      · exact ⟨.stdin, hIn⟩
      · exact ⟨.stdout, hOut⟩
      · exact ⟨.stderr, hErr⟩
      · cases h
    · intro p hp
      obtain ⟨acc, dr, cn⟩ := exitTable.windows p hp
      have hhi : p.toNat + Musl.Stdio.fileBytes ≤ 0x4180a8 := by
        rcases hp with rfl | rfl | rfl | ⟨_, h, _⟩
        · decide
        · decide
        · decide
        · cases h
      have hfld (off : Nat) (hfit : off + 8 ≤ Musl.Stdio.fileBytes) : field m' p off 64 = field m p off 64 := by
        unfold field
        have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
          LinuxUserProofs.toNat_add_ofNat (n := Musl.Stdio.fileBytes + 1) (by rw [huser]; omega) (by omega)
        exact lowLoad (by rw [hadd]; omega)
      refine ⟨WriteRequest.fileAccessOfSpace acc hspace, ?_, ?_⟩
      · exact (hfld 40 (by decide)).trans (dr.trans (hfld 56 (by decide)).symm)
      · exact (hfld 8 (by decide)).trans (cn.trans (hfld 16 (by decide)).symm)
  exact ⟨kept, statics, heapAt', stdioInv', exitTable'⟩

private theorem lookup_ne_creatable_of_not_creates {k : KernelData} {r : Open.Resources}
    {req : Open.Request} {path : List UInt8} (hnc : req.creates = false)
    {parent name md} : Open.lookup k r req path ≠ .creatable parent name md := by
  unfold Open.lookup
  cases PathInit.lookupStart k r.fileTable r.fsContext req.dirfd path <;> simp
  split
  · simp
  · cases k.fileSystem.resolveFrom _ r.credentials path req.finalComponentPolicy <;> simp [hnc]
    repeat (first | split | simp)

private theorem withBacking_timers {k m : KernelData} (hist : TimersExpired k m) (b : BackingStore) :
    TimersExpired { k with backing := b } { m with backing := b } := by
  induction hist with
  | refl => exact .refl _
  | expire time found target armed _ ih => exact .expire time found target armed ih

/-- Unpack `openSpec.post` with `flags = 0` (`O_RDONLY`) into the single-syscall
    choice and wrapper return, plus the pre-syscall `OpenReady`. -/
private theorem unpack_open_ro {v : Regs} {m : KernelData} {c : Regs × KernelData} {o : Fdopen.Out}
    {rs : List (KernelState × Decision)}
    (pre : openSpec.pre c v m) (post : openSpec.post c o rs)
    (flags : word v 6 = 0) (noKvm : NoKvm m) :
    ∃ (nominal : Fdopen.Out) (tid : Tid) (task : Task) (phase : Task.Phase) (kMid : KernelData)
      (s : KernelState) (d : Decision) (value : BitVec 64) (k' : KernelData)
      (taskS : Task) (r : Open.Resources)
      (ch : Open.Choice s.external r (Open.Arguments.decode (Musl.openArguments v)).toRequest),
      TimersExpired nominal.store o.store ∧
      o = { nominal with store := o.store } ∧
      m.current = some tid ∧ m.task? tid = some task ∧
      TimersExpired (m.setTask tid { task with phase }) kMid ∧
      s.external = { kMid with backing := s.external.backing } ∧
      Musl.CallsKeptApart m s.external tid id [Musl.wrapperFrame v Musl.openDepth] ∧
      Musl.OpenReady s.external (Musl.openArguments v) ∧
      NoKvm s.external ∧
      (∀ reservation : DescriptorReservation r.fileTable r.descriptorLimit 0,
        reservation.descriptor < 2 ^ 31) ∧
      s.external.currentTask? = some taskS ∧
      s.external.currentSpace? = some r.space ∧
      s.external.currentFileTable? = some r.fileTable ∧
      r.fileTableId = taskS.fileTable ∧
      value = (Open.effect s.external r (Open.Arguments.decode (Musl.openArguments v)).toRequest ch).value ∧
      k' = (Open.effect s.external r (Open.Arguments.decode (Musl.openArguments v)).toRequest ch).kernel ∧
      Musl.WrapperReturned v m Musl.openDepth (Musl.openResult value) k' tid nominal := by
  rcases c with ⟨vc, mc⟩
  obtain ⟨hv, hm, -, -, readyKept⟩ := pre
  dsimp only at hv hm
  subst vc; subst mc
  obtain ⟨nominal, postRaw, trailTimers, hoEq⟩ := post
  obtain ⟨tid, s, d, value, k', cur, before, call, rest⟩ := postRaw.1
  rcases rest with ⟨cl, -⟩ | ⟨-, -, wrap⟩
  · have hcl := cl.1
    have hf : v[6].get 64 = 0 := flags
    simp only [Musl.openFlags, hf] at hcl
    exact absurd hcl (by decide)
  obtain ⟨task, phase, kMid, found, hist, hs⟩ := before.1
  dsimp only [id] at hist
  have loads := before.2
  let b := s.external.backing
  let k₀ : KernelData := { m with backing := b }
  have sp₀ : (m.setTask tid { task with phase }).currentSpace? = m.currentSpace? :=
    currentSpace_setTask_of_found _ tid task _ found rfl
  have spS : s.external.currentSpace? = m.currentSpace? := by
    rw [hs]; exact hist.memory.1.trans sp₀
  have kept : Musl.KeptApart m k₀ [Musl.wrapperFrame v Musl.openDepth] := by
    refine ⟨⟨b, rfl⟩, fun a low ap => ?_⟩
    rw [Musl.memLoad_of_memory (b := k₀) (a := s.external) spS.symm rfl]
    exact loads a low ap
  have ready₀ := readyKept k₀ kept
  have ready : Musl.OpenReady s.external (Musl.openArguments v) := by
    have h1 := openReady_setTask (k := k₀) cur found phase ready₀
    have h2 := (Musl.openReadyKept (Musl.openArguments v)).along (withBacking_timers hist b) h1
    rw [hs]; exact h2
  have nk : NoKvm s.external := by
    rw [hs]
    have hnk := expiredNoKvm hist (show NoKvm (m.setTask tid { task with phase }) from ⟨noKvm.files, noKvm.vms⟩)
    exact ⟨hnk.files, hnk.vms⟩
  obtain ⟨a, rfl, -, answers, -, ran⟩ := call
  have ready' := ready
  obtain ⟨t1, p1, lim, sp, tab, fs, ht1, hp1, hl1, hs1, htab1, hfs1, bnd, acc, _, gap, _, noK⟩ := ready'
  let R : Open.Resources := ⟨sp, tab, fs, t1.credentials, t1.fileTable, lim, s.external.descriptorCeilingNat⟩
  let args := Open.Arguments.decode (Musl.openArguments v)
  obtain ⟨e, ng, ranBad⟩ | ⟨ch, restAns, ranCh⟩ :=
    open_choice_every_truncation (growths := some []) (cpu := profileCpu)
      s.external R args.toRequest gap.1 gap.2.1 gap.2.2.1 gap.2.2.2.1 gap.2.2.2.2 answers []
  · have hfail : (Open.execute args).run ⟨s.external, answers, [], some [], profileCpu⟩ = .error (.input e) := by
      rw [Musl.open_run _ _ _ _ _ _ _ ht1 hp1 hl1 hs1 htab1 hfs1 acc, StateT.run_bind, ranBad]; rfl
    have href := growingStacks_run_refused _ ⟨s.external, answers, [], none, profileCpu⟩ _ ng hfail
    have herr : Syscalls.execute s.external Open.number (Musl.openArguments v) answers profileCpu = .error (.input e) :=
      runOutcome_release_error s.external answers
        (Outcome.returns <$> growingStacks (Open.execute args)) (.input e)
        (by simp only [StateT.run_map, href]; rfl)
    dsimp only at ran
    rw [ran] at herr; cases herr
  · have hrun := Musl.acceptedChoice args _ _ _ _ _ _ ht1 hp1 hl1 hs1 htab1 hfs1 acc answers restAns R ch rfl ranCh
    have hgr := growingStacks_run_ok _ ⟨s.external, answers, [], none, profileCpu⟩ _ _ hrun
    let eff := Open.effect s.external R args.toRequest ch
    have hbody : (Outcome.returns <$> growingStacks (Open.execute args)).run
        ⟨s.external, answers, [], none, profileCpu⟩ =
        .ok (.returns eff.value, ⟨eff.kernel, restAns, [], none, profileCpu⟩) := by
      rw [StateT.run_map, hgr]; rfl
    have hro : (Musl.openArguments v).arg2 = Spec.Llama2c.openFlagsRO := by
      change BitVec.signExtend 64 ((v[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
      have hf : v[6].get 64 = 0 := flags
      rw [hf]; decide
    have hnc : args.toRequest.creates = false := by
      change (Open.Request.build At.AT_FDCWD (Musl.openArguments v).arg1 (Musl.openArguments v).arg2
        (Musl.openArguments v).arg3).creates = false
      rw [hro]
      change (OpenLookup.readOnlyRequest 0).creates = false
      decide +kernel
    have hnt : ∀ dev, args.toRequest.truncates dev = false := by
      intro dev
      change (Open.Request.build At.AT_FDCWD (Musl.openArguments v).arg1 (Musl.openArguments v).arg2
        (Musl.openArguments v).arg3).truncates dev = false
      rw [hro]
      change (OpenLookup.readOnlyRequest 0).truncates dev = false
      cases dev <;> decide +kernel
    have htaskEff : eff.kernel.currentTask?.isSome = true := by
      cases ch with
      | openedExisting res _ _ file md _ _ target openedKernel hopen =>
        have hkept := (Musl.openTarget_kept hopen).1
        subst hkept
        change ((if args.toRequest.truncates (s.external.fileSystem.isDeviceNode file) && md.kind == .regular then
            s.external.truncateFile file 0 R.credentials else s.external).installOpenFile R.fileTableId
              res.descriptor ⟨target, 0, Open.openStatus args.toRequest.flags⟩
              (args.toRequest.flags &&& OpenFlags.O_CLOEXEC != 0)).currentTask?.isSome = true
        rw [hnt]
        change s.external.currentTask?.isSome = true
        rw [ht1]; rfl
      | created _ _ _ _ _ _ target _ _ =>
        exact (lookup_ne_creatable_of_not_creates hnc target).elim
      | failed err failure =>
        cases failure with
        | createdAfterLookup _ _ _ _ _ _ target _ _ _ _ =>
          exact (lookup_ne_creatable_of_not_creates hnc target).elim
        | truncation _ _ _ _ _ _ hreq _ _ _ =>
          rw [hnt] at hreq; cases hreq
        | _ =>
          change s.external.currentTask?.isSome = true
          rw [ht1]; rfl
    have hnoKvmEff : NoKvm eff.kernel := by
      cases ch with
      | openedExisting res path cp file md found _ target openedKernel hopen =>
        have hkept := (Musl.openTarget_kept hopen).1
        subst hkept
        change NoKvm ((if args.toRequest.truncates (s.external.fileSystem.isDeviceNode file) && md.kind == .regular then
            s.external.truncateFile file 0 R.credentials else s.external).installOpenFile R.fileTableId
              res.descriptor ⟨target, 0, Open.openStatus args.toRequest.flags⟩
              (args.toRequest.flags &&& OpenFlags.O_CLOEXEC != 0))
        rw [hnt]
        refine ⟨?_, nk.vms⟩
        intro id desc hdesc obj
        change (s.external.openFiles.openFiles.insert s.external.freshOpenFile _).get? id = some desc at hdesc
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hdesc
        split at hdesc
        · cases hdesc
          exact noK path cp file md found target s.external hopen obj
        · exact nk.files id desc (by rwa [Std.TreeMap.get?_eq_getElem?]) obj
      | created _ _ _ _ _ _ target _ _ =>
        exact (lookup_ne_creatable_of_not_creates hnc target).elim
      | failed err failure =>
        cases failure with
        | createdAfterLookup _ _ _ _ _ _ target _ _ _ _ =>
          exact (lookup_ne_creatable_of_not_creates hnc target).elim
        | truncation _ _ _ _ _ _ hreq _ _ _ =>
          rw [hnt] at hreq; cases hreq
        | _ => exact nk
    have hfinal :
        (∃ err, Syscalls.execute s.external Open.number (Musl.openArguments v) answers profileCpu = .error (.input err)) ∨
        (∃ v' dst', (v' = eff.value ∧ dst' = eff.kernel) ∧
          Syscalls.execute s.external Open.number (Musl.openArguments v) answers profileCpu = .ok ⟨.returns v', dst', []⟩) :=
      runOutcome_release_every (fun v' dst' => v' = eff.value ∧ dst' = eff.kernel)
        ⟨rfl, rfl⟩ hbody hnoKvmEff.allKvmReferenced htaskEff
    dsimp only at ran
    rcases hfinal with ⟨_, herr⟩ | ⟨v', dst', ⟨rfl, rfl⟩, hok⟩
    · rw [ran] at herr; cases herr
    rw [ran] at hok
    cases hok
    exact ⟨nominal, tid, task, phase, kMid, s, d, eff.value, eff.kernel, t1, R, ch,
      trailTimers, hoEq, cur, found, hist, hs, before, ready, nk, bnd, ht1, hs1, htab1,
      rfl, rfl, rfl, wrap⟩

/-- Compose `CallsKeptApart` before + a kernel step preserving `(space, backing, fs, pipes)` +
    `CallsKeptApart` after + trailing `TimersExpired`. -/
private theorem compose_open_memory {l ds0} {v : Regs} {m s k' nominal o : KernelData}
    {tid : Tid} {task : Task} {phase : Task.Phase} {kMid : KernelData} {r : BitVec 64}
    (regs : ReaderCallEntry l ds0 v)
    (tls : memLoad m 0x418078 64 = 0x418078)
    (_cur : m.current = some tid) (found : m.task? tid = some task)
    (hist : TimersExpired (m.setTask tid { task with phase }) kMid)
    (hs : s = { kMid with backing := s.backing })
    (before : Musl.CallsKeptApart m s tid id [Musl.wrapperFrame v Musl.openDepth])
    (stepSp : k'.currentSpace? = s.currentSpace?)
    (stepBack : k'.backing = s.backing)
    (stepFs : k'.fileSystem = s.fileSystem)
    (stepPipes : k'.pipes = s.pipes)
    (after_ : Musl.CallsKeptApart k' nominal tid id
      (Musl.wrapperFrame v Musl.openDepth :: Musl.errnoWrites r (Musl.errnoSlotOf v m)))
    (trail : TimersExpired nominal o) :
    o.currentSpace? = m.currentSpace? ∧
    o.fileSystem = m.fileSystem ∧
    o.pipes = m.pipes ∧
    (∀ a : BitVec 64, a.toNat + 8 ≤ Memory.userLimit →
      Apart m a 8 (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth →
      Apart m a 8 (0x4180ac : BitVec 64) 4 →
      memLoad o a 64 = memLoad m a 64) := by
  have hsp1 : s.currentSpace? = m.currentSpace? := by
    rw [hs]
    exact hist.memory.1.trans (currentSpace_setTask_of_found _ tid task _ found rfl)
  have hsp2 : k'.currentSpace? = m.currentSpace? := stepSp.trans hsp1
  have hms2 : Memory.space k' = Memory.space m := congrArg (·.getD {}) hsp2
  obtain ⟨task2, phase2, kMid2, found2, hist2, hnom⟩ := after_.1
  have hsp3 : nominal.currentSpace? = k'.currentSpace? := by
    rw [hnom]
    exact hist2.memory.1.trans (currentSpace_setTask_of_found _ tid task2 _ found2 rfl)
  have hspO : o.currentSpace? = m.currentSpace? :=
    trail.memory.1.trans (hsp3.trans hsp2)
  have hfs1 : s.fileSystem = m.fileSystem := by
    rw [hs]; exact (expiredFileFrame hist).1
  have hfs3 : nominal.fileSystem = k'.fileSystem := by
    rw [hnom]; exact (expiredFileFrame hist2).1
  have hfsO : o.fileSystem = m.fileSystem :=
    (expiredFileFrame trail).1.trans (hfs3.trans (stepFs.trans hfs1))
  have hpipes1 : s.pipes = m.pipes := by
    rw [hs]; change kMid.pipes = (m.setTask tid { task with phase }).pipes
    exact timersExpired_pipes hist
  have hpipes3 : nominal.pipes = k'.pipes := by
    rw [hnom]; change kMid2.pipes = (k'.setTask tid { id task2 with phase := phase2 }).pipes
    exact timersExpired_pipes hist2
  have hpipesO : o.pipes = m.pipes :=
    (timersExpired_pipes trail).trans (hpipes3.trans (stepPipes.trans hpipes1))
  refine ⟨hspO, hfsO, hpipesO, fun a low apFrame apErrno => ?_⟩
  rw [timersExpired_backing_memLoad trail]
  have h2 : memLoad nominal a 64 = memLoad k' a 64 := by
    apply after_.2 a low
    intro w hw
    rcases List.mem_cons.mp hw with rfl | herr
    · exact Apart.of_space' hms2 apFrame
    · unfold Musl.errnoWrites at herr
      split at herr
      · obtain rfl := List.mem_singleton.mp herr
        rw [errnoSlotOf_eq regs tls]
        exact Apart.of_space' hms2 apErrno
      · cases herr
  rw [h2, Musl.memLoad_of_memory stepSp stepBack]
  exact before.2 a low (fun w hw => List.mem_singleton.mp hw ▸ apFrame)

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpen

namespace ProvableZdr.Llama2c.Parts.Checkpoint.OpenFrame

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure ProvableZdr.Mallocng

private theorem openResult_of_error {x : BitVec 64} (h : Musl.ErrorResult x) :
    Musl.openResult x = x := by
  unfold Musl.openResult; unfold Musl.ErrorResult at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  simp [BitVec.toNat_setWidth, BitVec.msb_eq_decide, BitVec.lt_def] at *
  split <;> omega

/-- Shared `afterOpen` proof modulo the two facts missing from `ReaderFrame .closed` /
    `ReaderProtected`:
    1. `InodesUnmapped x.machine.external`
    2. `PathBytes (Memory.space x.machine.external) x.machine.external.backing (reg (atPrefix l ds0) .rdi) false`. -/
theorem afterOpen_of_inodes_path {l : Launch}
    {ds0 H0} {c : Regs × KernelData} {v : Regs} {ds ds' : List Decision}
    {x y : LinuxUserProofs.VM.State image} {t : Thread KernelData} {outer : List (Frame KernelData)}
    {o : Fdopen.Out} {rs : List (KernelState × Decision)}
    (frame : ReaderFrame l ds0 H0 .closed ds x.machine)
    (pre : openSpec.pre c v x.machine.external)
    (flags : word v 6 = 0)
    (path : word v 7 = reg (atPrefix l ds0) .rdi)
    (regs : ReaderCallEntry l ds0 v)
    (entry : CallEntry l "open" v ds x t outer)
    (post : openSpec.post c o rs)
    (opened : word o.values 0 = 3)
    (pre' : ds <+: ds')
    (ex : (Ladder.trace P l.initial ds').ending = .exhausted)
    (atY : atPrefix l ds' = y.machine)
    (noEntry : CallLegs.OrdinaryTravel.NoEntry l ds ds')
    (store : o.store = y.machine.external)
    (physical : ReaderPhysical l y.machine) (kernel : KernelFacts l y.machine)
    (inodes : InodesUnmapped x.machine.external)
    (pathBytes : PathBytes (Memory.space x.machine.external) x.machine.external.backing
      (reg (atPrefix l ds0) .rdi) false) :
    ReaderFrame l ds0 H0 .reopened ds' y.machine := by
  obtain ⟨H, heapAt, budgetAt, stdioInv, exitTable, tab0, tab0Eq, free0⟩ := frame.files
  obtain ⟨nominal, tid, task, phase, kMid, s, d, value, k', taskS, R, ch,
    trailTimers, hoEq, cur, found, hist, hs, before, ready, nk, bnd, htS, hsS, htabS, hridS,
    hvalEq, hk'Eq, wrap⟩ := AfterOpen.unpack_open_ro pre post flags frame.kernel.noKvm
  have hcurTid : tid = l.tid := Option.some.inj (cur.symm.trans entry.running.current)
  subst hcurTid
  have hro : (Musl.openArguments v).arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((v[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    have hf : v[6].get 64 = 0 := flags
    rw [hf]; decide
  have hspS : s.external.currentSpace? = x.machine.external.currentSpace? := by
    rw [hs]; exact hist.memory.1.trans (currentSpace_setTask_of_found _ l.tid task _ found rfl)
  have hmsS : Memory.space s.external = Memory.space x.machine.external :=
    congrArg (·.getD {}) hspS
  have hpathApart : Apart x.machine.external (word v 7) 8
      (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth := by
    obtain ⟨above, hwin, _⟩ := frame.statics.window
    have hlowP : (word v 7).toNat + 8 ≤ Memory.userLimit := by
      rw [path]
      exact Nat.le_trans frame.cut0.extra.modelPath.2.2.2.2.2.1
        (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit)
    have hgeP : (readerSp l ds0 + 24 + 968).toNat ≤ (word v 7).toNat := by
      rw [path]; exact frame.cut0.extra.modelPath.2.2.2.2.1
    have floor := frame.statics.floor
    have top := frame.statics.top
    have hual : AddressSpace.userAddressLimit = 2 ^ 47 - 4096 := rfl
    have huser : Memory.userLimit = 2 ^ 47 := rfl
    have htopBase : (readerSp l ds0 + 24 + 968).toNat = (readerSp l ds0).toNat + 992 := by
      have : readerSp l ds0 + 24 + 968 = readerSp l ds0 + 992 := by bv_omega
      rw [this, BitVec.toNat_add, show (992 : BitVec 64).toNat = 992 from rfl]
      rw [hual] at top; omega
    have h224 : (readerSp l ds0 - 224).toNat = (readerSp l ds0).toNat - 224 :=
      rsp_sub_toNat (k := 224) (by omega)
    have hwf : (Musl.wrapperFrame v Musl.openDepth).1 = readerSp l ds0 - 224 := by
      rw [AfterOpen.wrapperFrame_eq regs]
    apply hwin.injective.apart hlowP (by rw [hwf, h224, huser]; change _ + 128 ≤ _; rw [hual] at top; omega)
    right
    dsimp only; rw [hwf, h224]; change _ + 128 ≤ _; rw [htopBase] at hgeP; omega
  have hloadPath : memLoad s.external (word v 7) 64 = memLoad x.machine.external (word v 7) 64 :=
    before.2 (word v 7) (by
      rw [path]
      exact Nat.le_trans frame.cut0.extra.modelPath.2.2.2.2.2.1
        (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit))
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact hpathApart)
  have hpbS : PathBytes (Memory.space x.machine.external) s.external.backing (word v 7) false :=
    (path.symm ▸ pathBytes).ofLoad rfl hmsS hloadPath
  have hfsS : s.external.fileSystem = l.initial.external.fileSystem := by
    rw [hs]; exact (expiredFileFrame hist).1.trans frame.kernel.fileSystem
  have hmapS : s.external.hostFacts.fileIdentitiesMapped = .known true := by
    rw [hs]; change kMid.hostFacts.fileIdentitiesMapped = _
    rw [(expiredFileFrame hist).2.1]; exact frame.kernel.idsMapped
  have hspR : R.space = Memory.space s.external := by simp [Memory.space, hsS]
  have hpbR : PathBytes R.space s.external.backing (word v 7) false := (hspR.trans hmsS) ▸ hpbS
  obtain ⟨facts⟩ := hpbR.checkpointFacts l s.external hfsS hmapS R (word v 7) (Musl.openArguments v).arg3
  have hreqEq : (Open.Arguments.decode (Musl.openArguments v)).toRequest =
      OpenLookup.readOnlyRequest (word v 7) (Musl.openArguments v).arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, hro, OpenLookup.readOnlyRequest]
    rfl
  rw [← hreqEq] at facts
  have hres : OpenLookup.Result s.external R l.ports.model value k' := by
    rw [hvalEq, hk'Eq]
    exact OpenLookup.effect facts ch
  have htabEqS : s.external.currentFileTable? = some tab0 := by
    rw [hs]
    apply (expiredSelection hist).1.trans
    have hct : x.machine.external.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
    have hct' : (x.machine.external.setTask l.tid { task with phase }).currentTask? = some { task with phase } := by
      simp [KernelData.currentTask?, cur, task?_setTask]
    have hft : (x.machine.external.setTask l.tid { task with phase }).currentFileTable? =
        x.machine.external.currentFileTable? := by
      simp only [KernelData.currentFileTable?, hct, hct', Option.bind_some]; rfl
    exact hft.trans tab0Eq
  have havailS : OpenLookup.Available s.external 3 := by
    intro tab htab
    obtain rfl := Option.some.inj (htabEqS.symm.trans htab)
    refine ⟨free0 3 (by decide), ?_⟩
    · have hpres {i f} (hf : LinuxUserPrelude.descriptorFile? x.machine l.tid i = some f) :
          (tab0.descriptors.get? i).isSome = true := by
        have hft : x.machine.external.fileTable? task.fileTable = some tab0 := by
          simpa [KernelData.currentFileTable?, KernelData.currentTask?, cur, found] using tab0Eq
        cases hent : tab0.descriptors.get? i with
        | none =>
          change tab0.descriptors[i]? = none at hent
          simp [LinuxUserPrelude.descriptorFile?, found, hft, hent] at hf
        | some _ => rfl
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hpres frame.physical.2.stdin
      · exact hpres frame.physical.2.stdout
      · exact hpres frame.physical.2.stderr
  have hdesc := OpenLookup.descriptors (k := s.external) (file := l.ports.model) (fd := 3)
    ⟨taskS, R, htS, htabS, hridS, hres⟩ havailS
  rcases hdesc with ⟨err, rfl, _⟩ | ⟨rfl, hdescK', _, taskK', htK', hk'Inst⟩
  · exfalso
    have herr : Musl.ErrorResult (Musl.openResult err.val.result) := by
      rw [openResult_of_error (Musl.errorResult_result err.val)]
      exact Musl.errorResult_result err.val
    have hret0 := wrap.1
    rw [ite_eq_left herr] at hret0
    have hval0 : word o.values 0 = -1 := by
      have hv0 : o.values[0] = nominal.values[0] := congrArg (fun x => x.values[0]) hoEq
      change (o.values[0]).get 64 = _
      rw [hv0, hret0.1, Value.get_mk64]
    rw [hval0] at opened
    exact absurd opened (by decide)
  have hcomp := AfterOpen.compose_open_memory regs frame.statics.tls.2 cur found hist hs before
    (hk'Inst ▸ rfl) (hk'Inst ▸ rfl) (hk'Inst ▸ rfl) (hk'Inst ▸ rfl) wrap.2.2.2.2 trailTimers
  rw [store] at hcomp
  obtain ⟨hkept, hstat, hheap', hstdio', hexit'⟩ :=
    AfterOpen.transport_common frame regs heapAt stdioInv exitTable pre' atY noEntry physical
      hcomp.1 hcomp.2.1 hcomp.2.2.1 hcomp.2.2.2
  have hinodes' : InodesUnmapped y.machine.external :=
    inodes.of_view (congrArg (·.getD {}) hcomp.1) hcomp.2.1
  have htabK' : k'.currentFileTable? = some (tab0.insert 3 ⟨s.external.freshOpenFile, false⟩) := by
    rw [hk'Inst]
    exact OpenLookup.installedTable htK' htabEqS 3 l.ports.model
  have htabO : y.machine.external.currentFileTable? =
      some (tab0.insert 3 ⟨s.external.freshOpenFile, false⟩) := by
    rw [← store]
    apply (expiredSelection trailTimers).1.trans
    obtain ⟨task2, phase2, kMid2, found2, hist2, hnom⟩ := wrap.2.2.2.2.1
    dsimp only [id] at hist2
    rw [hnom]
    apply (expiredSelection hist2).1.trans
    have hcurK : k'.current = some l.tid := by
      rw [hk'Inst]; change s.external.current = some l.tid
      rw [hs]; exact hist.memory.2.2.1.trans cur
    have hct : k'.currentTask? = some task2 := by simp [KernelData.currentTask?, hcurK, found2]
    have hct' : (k'.setTask l.tid { task2 with phase := phase2 }).currentTask? = some { task2 with phase := phase2 } := by
      simp [KernelData.currentTask?, hcurK, task?_setTask]
    have hft : (k'.setTask l.tid { task2 with phase := phase2 }).currentFileTable? = k'.currentFileTable? := by
      simp only [KernelData.currentFileTable?, hct, hct', Option.bind_some]; rfl
    exact hft.trans htabK'
  have hdescY : Musl.Stdio.DescriptorIs y.machine.external 3 (.file l.ports.model) := by
    obtain ⟨tabD, entD, fD, hselD, hatFd, hatId, htar⟩ := hdescK'
    obtain rfl := Option.some.inj (htabK'.symm.trans hselD)
    obtain ⟨task2, phase2, kMid2, found2, hist2, hnom⟩ := wrap.2.2.2.2.1
    have hopen1 : kMid2.openFiles.openFiles.get? entD.openFileId = some fD :=
      expiredRegular hist2 hatId htar
    have hopen2 : nominal.store.openFiles.openFiles.get? entD.openFileId = some fD := by
      rw [hnom]; exact hopen1
    have hopen3 : y.machine.external.openFiles.openFiles.get? entD.openFileId = some fD := by
      rw [← store]; exact expiredRegular trailTimers hopen2 htar
    exact ⟨_, entD, fD, htabO, hatFd, hopen3, htar⟩
  have hfree4 : ∀ fd : Nat, 4 ≤ fd → (tab0.insert 3 ⟨s.external.freshOpenFile, false⟩).descriptors.get? fd = none := by
    intro fd hfd
    have hne : (3 : Nat) ≠ fd := by omega
    change (tab0.descriptors.insert 3 _).get? fd = none
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    simpa [hne, ← Std.TreeMap.get?_eq_getElem?] using free0 fd (Nat.le_trans (by decide : 3 ≤ 4) hfd)
  exact ⟨frame.ex0, frame.cut0, frame.here0, frame.prefix_.trans pre', ex, atY,
    frame.outside.travel pre' noEntry, hkept,
    ⟨H, hheap', budgetAt, hstdio', hexit', hdescY, hinodes', _, htabO, hfree4⟩,
    hstat, kernel, physical, frame.allocationsAfterNoEntry pre' noEntry⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.OpenFrame
