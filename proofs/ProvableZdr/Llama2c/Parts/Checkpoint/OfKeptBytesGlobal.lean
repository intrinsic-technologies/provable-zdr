import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels.Window
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint
open ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace OfKeptBytesGlobal

private theorem timersPipes {k k' : KernelData} (ht : TimersExpired k k') :
    k'.pipes = k.pipes := by
  induction ht with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem heapInv_timers {E : Mallocng.HeapEnv} {H : Mallocng.HeapState}
    {k k' : KernelData} (h : Mallocng.HeapInv E k H) (ht : TimersExpired k k') :
    Mallocng.HeapInv E k' H := by
  induction ht with
  | refl => exact h
  | expire _ _ _ _ _ ih =>
    exact ih ⟨h.1, ⟨h.2.1.fields, h.2.1.rw, h.2.1.ctxRW⟩,
      ⟨h.2.2.budget, h.2.2.noFile, h.2.2.regionsAnon, h.2.2.foreignMapped, h.2.2.brk⟩⟩

private theorem descriptorIs {k kMid k' : KernelData} {W : List Llama2c.Range}
    {fd : Nat} {ino : FileId}
    (h : Musl.Stdio.DescriptorIs k fd (.file ino))
    (fr : KeptBytes k kMid W) (ht : TimersExpired kMid k') :
    Musl.Stdio.DescriptorIs k' fd (.file ino) := by
  obtain ⟨_, rfl⟩ := fr.eq
  obtain ⟨table, entry, description, htab, hfd, hopen, htarget⟩ := h
  exact ⟨table, entry, description, (Musl.Stdio.expiredSelection ht).1.trans htab, hfd,
    Musl.Stdio.expiredRegular ht hopen htarget, htarget⟩

/-- Static loads below the stack that miss the group-size word. -/
private abbrev StaticWord (a : BitVec 64) (bits : Nat) :=
  a.toNat + bits / 8 ≤ 0x419000 ∧
    (a.toNat + bits / 8 ≤ 0x417324 ∨ 0x417328 ≤ a.toNat)

private theorem fileRep_ofStatic {m k : KernelData} {p : Ptr} {kind : Musl.Stdio.FileKind}
    (rep : FileRep m p kind) (sp : Memory.space k = Memory.space m)
    (hi : p.toNat + Musl.Stdio.fileBytes ≤ 0x417324)
    (words : ∀ (a : BitVec 64) bits, StaticWord a bits →
      memLoad k a bits = memLoad m a bits) :
    FileRep k p kind := by
  apply rep.words (Musl.Stdio.Exit.readableOfSpace sp rep.readable)
    (Musl.Stdio.Exit.writableOfSpace sp rep.writable)
    (Musl.Stdio.Exit.readableOfSpace sp rep.bufRead)
    (Musl.Stdio.Exit.writableOfSpace sp rep.bufWrite)
  intro off bits hmem
  have hfit := repWordsFit (off, bits) hmem
  have hlow : p.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := Nat.le_trans hi (by decide)
  have haddr : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
    LinuxUserProofs.toNat_add_ofNat hlow (by omega)
  exact words (p + BitVec.ofNat 64 off) bits (by unfold StaticWord; rw [haddr]; exact ⟨by omega, .inl (by omega)⟩)

private theorem rodata {m k : KernelData}
    (ro : Mallocng.RodataAtLaunch m) (sp : Memory.space k = Memory.space m)
    (words : ∀ (a : BitVec 64) bits, StaticWord a bits →
      memLoad k a bits = memLoad m a bits) :
    Mallocng.RodataAtLaunch k := by
  refine ⟨fun a n lo hi => Musl.Stdio.Exit.readableOfSpace sp (ro.access a n lo hi), ?_,
    ro.inj.of_space sp⟩
  intro a lo hi
  have hword := words a 8 (by exact ⟨by omega, .inl (by omega)⟩)
  have hbyte := memByte_of_memLoad_eq hword 0 (by decide)
  exact (by simpa using hbyte : memByte k a = memByte m a).trans (ro.byte a lo hi)

private theorem stdioInv {l : Launch} {s s' : KernelState} {H : Mallocng.HeapState}
    (io : Concrete.StdioInv l s H) (sp : Memory.space s'.external = Memory.space s.external)
    (pipes : s'.external.pipes = s.external.pipes)
    (words : ∀ (a : BitVec 64) bits, StaticWord a bits →
      memLoad s'.external a bits = memLoad s.external a bits)
    (endpoints : PipeFrame l s') :
    Concrete.StdioInv l s' H := by
  have hpipeBytes : ∀ id, Spec.Llama2c.pipeBytes s' id = Spec.Llama2c.pipeBytes s id := by
    intro id; simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipes]
  have hnoFiles : memLoad s'.external 0x4177c0 64 = 0 :=
    (words 0x4177c0 64 (by decide)).trans io.noFiles
  have himg := rodata io.rodata sp words
  refine ⟨
    fileRep_ofStatic io.staticIn sp (by decide) words,
    fileRep_ofStatic io.staticOut sp (by decide) words,
    fileRep_ofStatic io.staticErr sp (by decide) words,
    ?_,
    ⟨Musl.Stdio.Exit.readableOfSpace sp io.threads.1,
      (words 0x417361 8 (by decide)).trans io.threads.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace sp io.locks.1,
      (words 0x417363 8 (by decide)).trans io.locks.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace sp io.listLock.1,
      (words 0x4177b8 32 (by decide)).trans io.listLock.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace sp io.listHead.1,
      Musl.Stdio.Exit.writableOfSpace sp io.listHead.2⟩,
    ⟨[], hnoFiles, List.nodup_nil, List.nodup_nil, by decide, by simp, by simp, by simp⟩,
    ?_, ?_, endpoints, ?_, hnoFiles, himg, (words _ _ (by decide)).trans io.gotFdopen⟩
  · intro pair hpair
    have hlow : StaticWord pair.1 64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨Musl.Stdio.Exit.readableOfSpace sp (io.references pair hpair).1,
      (words pair.1 64 hlow).trans (io.references pair hpair).2⟩
  · obtain ⟨consumed, hle, hbytes⟩ := io.input
    exact ⟨consumed, hle, (hpipeBytes l.ports.source).trans hbytes⟩
  · intro hflag
    have hflag0 : (field s.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
      unfold field at hflag ⊢
      rwa [words (Musl.Stdio.stdin + BitVec.ofNat 64 0) 32 (by decide)] at hflag
    obtain ⟨hsrc, hcur⟩ := io.eof hflag0
    exact ⟨(hpipeBytes l.ports.source).trans hsrc,
      (words (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64 (by decide)).trans
        (hcur.trans (words (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64 (by decide)).symm)⟩
  · unfold CutCharge stdoutPending stderrPending filePending
    rw [hpipeBytes l.ports.sink,
      words (0x417220 + 40) 64 (by decide), words (0x417220 + 56) 64 (by decide),
      words (0x417020 + 40) 64 (by decide), words (0x417020 + 56) 64 (by decide)]
    exact io.budget

private theorem exitFileTableNil {m k : KernelData}
    (tab : Llama2c.Main.Exit.ExitFileTable [] m)
    (sp : Memory.space k = Memory.space m)
    (words : ∀ (a : BitVec 64) bits, StaticWord a bits →
      memLoad k a bits = memLoad m a bits) :
    Llama2c.Main.Exit.ExitFileTable [] k := by
  have hrepHi : ∀ p, Musl.Stdio.Exit.Represented [] p → p.toNat + Musl.Stdio.fileBytes ≤ 0x417324 := by
    rintro p (rfl | rfl | rfl | ⟨f, hf, _⟩)
    · decide
    · decide
    · decide
    · cases hf
  have hfieldEq : ∀ p, Musl.Stdio.Exit.Represented [] p → ∀ off : Nat, off + 8 ≤ Musl.Stdio.fileBytes →
      field k p off 64 = field m p off 64 := by
    intro p hp off hfit
    have hhi := hrepHi p hp
    have hlow : p.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := Nat.le_trans hhi (by decide)
    have haddr : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
      LinuxUserProofs.toNat_add_ofNat hlow (by omega)
    exact words (p + BitVec.ofNat 64 off) 64 (by unfold StaticWord; rw [haddr]; exact ⟨by omega, .inl (by omega)⟩)
  refine ⟨.inl rfl,
    Musl.Stdio.Exit.readableOfSpace sp tab.head,
    Musl.Stdio.Exit.writableOfSpace sp tab.headWritable,
    (words ListAdd.head 64 (by decide)).trans tab.links,
    ?_,
    ⟨Musl.Stdio.Exit.readableOfSpace sp tab.flag.1,
      (words ListAdd.need 8 (by decide)).trans tab.flag.2⟩,
    fileRep_ofStatic tab.stderr sp (by decide) words,
    fun p hp => let ⟨kind, rep⟩ := tab.objects p hp;
      ⟨kind, fileRep_ofStatic rep sp (hrepHi p hp) words⟩,
    fun p hp => ?_⟩
  · intro r hr
    have hlow : StaticWord r.1 64 := by
      simp only [Musl.Stdio.Exit.refs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    exact ⟨Musl.Stdio.Exit.readableOfSpace sp (tab.refs r hr).1,
      (words r.1 64 hlow).trans (tab.refs r hr).2⟩
  · obtain ⟨acc, hdr, hco⟩ := tab.windows p hp
    exact ⟨Musl.Stdio.WriteRequest.fileAccessOfSpace acc sp,
      (hfieldEq p hp 40 (by decide)).trans (hdr.trans (hfieldEq p hp 56 (by decide)).symm),
      (hfieldEq p hp 8 (by decide)).trans (hco.trans (hfieldEq p hp 16 (by decide)).symm)⟩

end OfKeptBytesGlobal

open OfKeptBytesGlobal

/-- A pure reader stretch that may also store the libc global word
    `(0x417324, 4)` (block 14) keeps `ReaderFrame`, `ReaderExtra` and
    `ReaderSentinels` (companion of `ofKeptBytes`, `ofKeptBytesExtra` and
    `ofKeptBytesSentinels`). Proof: as for those; the global word is outside the protected stack,
    the path word, the sentinels and every fact of `ReaderFiles`/`ReaderStatics`. -/
theorem ofKeptBytesGlobal {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.ofKeptBytesGlobalType l := by
  intro ds0 H0 ph ds ds' s s' kMid W frame kept within timers pre ex atS noEntry physical kernel
  let s0 := atPrefix l ds0
  have slot : CheckpointSlot l ds0 H0 s0 := frame.cut0.extra
  have loc := slot.locals
  let top := (reg s0 .rsp + 24) + 968
  have win0 : Llama2c.Calls.Window s0.external top 32712 56 := loc.heap.window
  have hspTop : readerSp l ds0 = top - 992 := by
    change reg s0 .rsp = _; dsimp only [top]; bv_omega
  have hspNat : (readerSp l ds0).toNat = top.toNat - 992 := by
    rw [hspTop]; exact win0.at_ (k := 992) (by decide)
  have hwinBase : 0x419000 ≤ top.toNat - 32712 := loc.layout.stackBase
  have hwinLow : 32712 ≤ top.toNat := win0.low
  have hwinHigh : top.toNat + 56 ≤ Memory.userLimit := win0.high
  have hsub96 : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
    rsp_sub_toNat (k := 96) (by omega)
  have hsub48 : (readerSp l ds0 - 48).toNat = (readerSp l ds0).toNat - 48 :=
    rsp_sub_toNat (k := 48) (by omega)
  have hadd104 : (readerSp l ds0 + 104).toNat = (readerSp l ds0).toNat + 104 :=
    LinuxUserProofs.toNat_add_ofNat (i := 104) (n := 392) (by omega) (by decide)
  have hadd392 : (readerSp l ds0 + 392).toNat = (readerSp l ds0).toNat + 392 :=
    LinuxUserProofs.toNat_add_ofNat (i := 392) (n := 393) (by omega) (by decide)
  have hWBounds : ∀ r ∈ W, r ≠ (0x417324,4) →
      (top - BitVec.ofNat 64 32712).toNat ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (top - BitVec.ofNat 64 32712).toNat + (32712 + 56) ∧
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
    intro r hr ne
    rw [win0.base]
    rcases (within r hr).resolve_left ne with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
  have writeLow : ∀ r ∈ W, r.1.toNat + r.2 ≤ Memory.userLimit := by
    intro r hr
    by_cases eq : r = (0x417324,4)
    · subst r; decide
    · exact (hWBounds r hr eq).2.2.2
  have hOffHeap : ∀ {H : Mallocng.HeapState}, Mallocng.HeapWF (heapEnv l) H →
      ∀ r ∈ W, OffHeapRange H r := by
    intro H hwf r hr
    by_cases eq : r = (0x417324,4)
    · subst r
      refine ⟨by decide, ?_, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide +kernel⟩
      intro reg hreg
      apply Mallocng.NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (show Mallocng.Within (0x417324,4) (0x416fa0,0x1220) by unfold Mallocng.Within; decide)
      apply hwf.regionsForeign reg hreg
      simp [heapEnv]
    obtain ⟨hb1, hb2, hlo419, hlim⟩ := hWBounds r hr eq
    obtain ⟨y, hy, ylo, yhi⟩ := loc.layout.stackForeign
    have hStaticEnd : ∀ f ∈ Mallocng.rodataFields ++ Mallocng.globalFields,
        f.addr.toNat + f.width ≤ 0x419000 := by decide +kernel
    refine ⟨hlim, ?_, ?_, ?_⟩
    · intro reg hreg
      have hry : Mallocng.Within r y := ⟨Nat.le_trans ylo hb1, Nat.le_trans hb2 yhi⟩
      exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hry
        (hwf.regionsForeign reg hreg y hy)
    · exact .inl (by
        change Mallocng.ctxAddr.toNat + Mallocng.ctxSize ≤ r.1.toNat
        have hctx : Mallocng.ctxAddr.toNat + Mallocng.ctxSize ≤ 0x419000 := by decide
        omega)
    · intro f hf
      exact .inl (Nat.le_trans (hStaticEnd f hf) hlo419)
  have htm := timers.memory
  have hspT : Memory.space s'.external = Memory.space kMid := congrArg (·.getD {}) htm.1
  have hspEq : Memory.space s'.external = Memory.space s.external := hspT.trans kept.space
  obtain ⟨aboveS, winS, habove8⟩ := frame.statics.window
  have hinjS : AllInjective s.external := winS.injective
  have hpipes : s'.external.pipes = s.external.pipes := by
    obtain ⟨_, hkeq⟩ := kept.eq
    exact (timersPipes timers).trans (by rw [hkeq])
  have hpipeBytes : ∀ id, Spec.Llama2c.pipeBytes s' id = Spec.Llama2c.pipeBytes s id := by
    intro id; simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hpipes]
  have htable : s'.external.currentFileTable? = s.external.currentFileTable? := by
    obtain ⟨_, hkeq⟩ := kept.eq
    exact (Musl.Stdio.expiredSelection timers).1.trans (by rw [hkeq]; rfl)
  have hstatic : ∀ (a : BitVec 64) bits, StaticWord a bits →
      memLoad s'.external a bits = memLoad s.external a bits := by
    rintro a bits ⟨hbound, gap⟩
    rw [Musl.memLoad_of_memory htm.1 htm.2.1]
    apply kept.load_disj hinjS (Nat.le_trans hbound (by decide))
    intro r hr
    by_cases eq : r = (0x417324,4)
    · subst r; exact ⟨by decide, gap⟩
    obtain ⟨_, _, hlo419, hlim⟩ := hWBounds r hr eq
    exact ⟨hlim, .inl (by dsimp only; omega)⟩
  have hheapStep : ∀ {H : Mallocng.HeapState}, HeapAt l ds H → HeapAt l ds' H := by
    intro H hH
    have hinvS : Mallocng.HeapInv (heapEnv l) s.external H := by
      rw [← frame.at_]; exact hH.inv
    have hinvMid : Mallocng.HeapInv (heapEnv l) kMid H :=
      Llama2c.Calls.heapInv_kept hinvS hinjS kept (hOffHeap hinvS.1)
    have hinvS' : Mallocng.HeapInv (heapEnv l) s'.external H :=
      heapInv_timers hinvMid timers
    obtain ⟨fixed, encodes, hrec⟩ := hH.history
    have hrec' : Receipts l ds' H fixed encodes := by
      obtain ⟨turns, hds'⟩ := pre
      rw [← hds']
      exact hrec.travel turns
        (CallLegs.OrdinaryTravel.noReturn (by rw [hds']; exact noEntry) frame.outside.noCrossing)
    exact ⟨by rw [atS]; exact hinvS', hH.base, fixed, encodes, hrec'⟩
  have hkept : ReaderKept l ds0 s'.external := by
    intro a hprot hmap
    obtain ⟨hmapS, hbyteS⟩ := frame.kept a hprot hmap
    refine ⟨by rw [hspEq]; exact hmapS, ?_⟩
    rw [Basic.Frame.Survives.memByte_congr htm.1 htm.2.1 a]
    have topBound : readerStackTop l ≤ Memory.userLimit :=
      Nat.le_trans l.ok.loaded.choose_spec.choose_spec.2.1.stackBelow (by decide)
    have addrBound := Nat.lt_of_lt_of_le hprot.2.1 topBound
    refine (kept.bytes a addrBound ?_).trans hbyteS
    intro r hr
    have hlim := writeLow r hr
    apply hinjS.apart (by omega) hlim
    rcases within r hr with rfl | ⟨_, hhi⟩ | ⟨hlo, hhi⟩
    · exact .inr (by change 0x417328 ≤ a.toNat; have := hprot.1; omega)
    · exact .inr (by dsimp only; have := hprot.1; omega)
    · have hnot := hprot.2.2
      by_cases hlt : a.toNat < (readerSp l ds0 + 104).toNat
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
  have hstatics : ReaderStatics l ds0 s' := by
    refine ⟨
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq frame.statics.stderrPtr.1,
        (hstatic 0x416fc0 64 (by decide)).trans frame.statics.stderrPtr.2⟩,
      Musl.Stdio.Exit.writableOfSpace hspEq frame.statics.errnoWrite,
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq frame.statics.tls.1,
        (hstatic 0x418078 64 (by decide)).trans frame.statics.tls.2⟩,
      ?_,
      rodata frame.statics.rodata hspEq hstatic,
      by rw [hspEq]; exact frame.statics.zero,
      frame.statics.mainWindow.of_space hspEq,
      frame.statics.floor,
      frame.statics.align,
      frame.statics.top⟩
    refine ⟨(hpipeBytes l.ports.sink).trans frame.statics.noOutput.sink, ?_, ?_⟩
    · unfold stdoutPending filePending
      rw [hstatic (0x417220 + 40) 64 (by decide), hstatic (0x417220 + 56) 64 (by decide)]
      exact frame.statics.noOutput.stdout
    · unfold stderrPending filePending
      rw [hstatic (0x417020 + 40) 64 (by decide), hstatic (0x417020 + 56) 64 (by decide)]
      exact frame.statics.noOutput.stderr
  have hfiles : ReaderFiles l H0 ph ds' s' := by
    cases ph with
    | start =>
      obtain ⟨hH0, hio, htab, prior, t, ht, free⟩ := frame.files
      exact ⟨hheapStep hH0,
        stdioInv hio hspEq hpipes hstatic physical.2,
        exitFileTableNil htab hspEq hstatic, by
          obtain ⟨turns, rfl⟩ := pre
          exact beforeFileMalloc prior noEntry, t, htable.trans ht, free⟩
    | fileOpen fp H =>
      obtain ⟨p, rfl, hb16, hHp, budget, hfpEq, hfpNe, hdesc3, hioV5, hconsIn, hdrOut, eof, got, t, ht, free⟩ := frame.files
      have hHp' : HeapAt l ds' p.J := hheapStep hHp
      have hdesc3' : Musl.Stdio.DescriptorIs s'.external 3 (.file l.ports.model) :=
        descriptorIs hdesc3 kept timers
      have hinvP : Mallocng.HeapInv (heapEnv l) s.external p.J := by
        rw [← frame.at_]; exact hHp.inv
      have hfpInfo := hioV5.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self
      have hfpOwns : (fp, allocationBytes) ∈ p.J.allocs := hfpInfo.2.1
      have hfpRep : FileRep s.external fp .checkpoint := hfpInfo.2.2.1
      have hfpField : ∀ (off bits : Nat), 0 < bits / 8 → off + bits / 8 ≤ Musl.Stdio.fileBytes →
          field s'.external fp off bits = field s.external fp off bits := by
        intro off bits hpos hfit
        obtain ⟨reg, hreg, _, hlo, hhi⟩ := hinvP.1.allocsGroup (fp, allocationBytes) hfpOwns
        have hlowFp : fp.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := hfpRep.readable.1
        have haddr : (fp + BitVec.ofNat 64 off).toNat = fp.toNat + off :=
          LinuxUserProofs.toNat_add_ofNat hlowFp (by omega)
        rw [field, field, Musl.memLoad_of_memory htm.1 htm.2.1]
        apply kept.load_disj hinjS (by rw [haddr]; omega)
        intro r hr
        have hoff := hOffHeap hinvP.1 r hr
        have hdisjReg : NumDisjoint reg.range r := hoff.regions reg hreg
        have hsub : Mallocng.Within (fp + BitVec.ofNat 64 off, bits / 8) reg.range := by
          unfold Mallocng.Within
          dsimp only [Mallocng.Region.range] at hlo hhi ⊢
          rw [haddr]
          have hle : Musl.Stdio.fileBytes ≤ allocationBytes := by decide
          omega
        exact ⟨hoff.low, Mallocng.NumDisjoint.within hsub ⟨Nat.le_refl _, Nat.le_refl _⟩ hdisjReg⟩
      have hfpRep' : FileRep s'.external fp .checkpoint := by
        apply hfpRep.words (Musl.Stdio.Exit.readableOfSpace hspEq hfpRep.readable)
          (Musl.Stdio.Exit.writableOfSpace hspEq hfpRep.writable)
          (Musl.Stdio.Exit.readableOfSpace hspEq hfpRep.bufRead)
          (Musl.Stdio.Exit.writableOfSpace hspEq hfpRep.bufWrite)
        intro off bits hmem
        have hfit := repWordsFit (off, bits) hmem
        exact hfpField off bits hfit.1 hfit.2
      have hio' : Musl.Stdio.PipeStdioInv l (Musl.Stdio.FileHeap.owns p.J) [⟨fp, .checkpoint⟩] s' := by
        refine ⟨
          fileRep_ofStatic hioV5.staticIn hspEq (by decide) hstatic,
          fileRep_ofStatic hioV5.staticOut hspEq (by decide) hstatic,
          fileRep_ofStatic hioV5.staticErr hspEq (by decide) hstatic,
          ?_,
          physical.2,
          (hstatic (stderr + BitVec.ofNat 64 144) 32 (by decide)).trans hioV5.stderrLbf,
          ⟨Musl.Stdio.Exit.readableOfSpace hspEq hioV5.noThreads.1,
            (hstatic 0x417361 8 (by decide)).trans hioV5.noThreads.2⟩,
          ⟨Musl.Stdio.Exit.readableOfSpace hspEq hioV5.needLocks.1,
            (hstatic 0x417363 8 (by decide)).trans hioV5.needLocks.2⟩,
          ⟨Musl.Stdio.Exit.readableOfSpace hspEq hioV5.listLock.1,
            (hstatic 0x4177b8 32 (by decide)).trans hioV5.listLock.2⟩,
          ⟨Musl.Stdio.Exit.readableOfSpace hspEq hioV5.listHead.1,
            Musl.Stdio.Exit.writableOfSpace hspEq hioV5.listHead.2⟩,
          ?_,
          hioV5.distinct,
          hioV5.kinds,
          hioV5.two,
          ?_,
          fun f hf g hg hne => Apart.of_space' hspEq (hioV5.slotsApart f hf g hg hne),
          fun f hf r hr => Apart.of_space' hspEq (hioV5.staticApart f hf r hr),
          ?_,
          ?_⟩
        · intro pair hpair
          have hlow : StaticWord pair.1 64 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact ⟨Musl.Stdio.Exit.readableOfSpace hspEq (hioV5.references pair hpair).1,
            (hstatic pair.1 64 hlow).trans (hioV5.references pair hpair).2⟩
        · obtain ⟨hhead, hprev, hnext⟩ := hioV5.links
          exact ⟨(hstatic 0x4177c0 64 (by decide)).trans hhead,
            (hfpField 104 64 (by decide) (by decide)).trans hprev,
            (hfpField 112 64 (by decide) (by decide)).trans hnext⟩
        · intro f hf
          obtain rfl := List.mem_singleton.mp hf
          exact ⟨.inl rfl, hfpOwns, hfpRep', hdesc3'⟩
        · obtain ⟨n, buf, hbuf, htail⟩ := hioV5.input
          have hext := hbuf.extent
          rw [hconsIn] at hext
          have hzero : buf.length = 0 := by omega
          obtain rfl := List.length_eq_zero_iff.mp hzero
          refine ⟨n, [], ⟨?_, by simp, by simp⟩, ?_⟩
          · change (memLoad s'.external (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64).toNat =
              (memLoad s'.external (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64).toNat + 0
            rw [hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64 (by decide),
              hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64 (by decide)]
            change (field s.external Musl.Stdio.stdin 16 64).toNat =
              (field s.external Musl.Stdio.stdin 8 64).toNat + 0
            rw [hconsIn]; omega
          · rw [hpipeBytes l.ports.source]; exact htail
        · unfold CutCharge stdoutPending stderrPending filePending
          rw [hpipeBytes l.ports.sink,
            hstatic (0x417220 + 40) 64 (by decide), hstatic (0x417220 + 56) 64 (by decide),
            hstatic (0x417020 + 40) 64 (by decide), hstatic (0x417020 + 56) 64 (by decide)]
          exact hioV5.budget
      have hconsIn' : Musl.Stdio.ExitFile.consumed s'.external Musl.Stdio.stdin :=
        (hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64 (by decide)).trans
          (hconsIn.trans (hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64 (by decide)).symm)
      have hdrOut' : Musl.Stdio.ExitFile.drained s'.external Musl.Stdio.stdout :=
        (hstatic (stdout + BitVec.ofNat 64 40) 64 (by decide)).trans
          (hdrOut.trans (hstatic (stdout + BitVec.ofNat 64 56) 64 (by decide)).symm)
      exact ⟨p, rfl, hb16, hHp', budget, hfpEq, hfpNe, hdesc3', hio', hconsIn', hdrOut',
        fun flag => (hpipeBytes _).trans (eof (by
          unfold field at flag ⊢
          rwa [hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 0) 32 (by decide)] at flag)),
        (hstatic 0x416fd8 64 (by decide)).trans got, t, htable.trans ht, free⟩
    | failedOpen =>
      exact exitFileTableNil frame.files hspEq hstatic
    | closed =>
      obtain ⟨H, hH, hbud, hio, htab, t, ht, hfree⟩ := frame.files
      exact ⟨H, hheapStep hH, hbud,
        stdioInv hio hspEq hpipes hstatic physical.2,
        exitFileTableNil htab hspEq hstatic,
        t, htable.trans ht, hfree⟩
    | reopened =>
      obtain ⟨H, hH, hbud, hio, htab, hdesc3, unmapped, t, ht, hfree⟩ := frame.files
      exact ⟨H, hheapStep hH, hbud,
        stdioInv hio hspEq hpipes hstatic physical.2,
        exitFileTableNil htab hspEq hstatic,
        descriptorIs hdesc3 kept timers,
        unmapped.of_view hspEq (by
          have fs {a b : KernelData} (h : TimersExpired a b) : b.fileSystem = a.fileSystem := by
            induction h with
            | refl => rfl
            | expire _ _ _ _ _ ih => exact ih
          obtain ⟨_, hstore⟩ := kept.eq
          exact (fs timers).trans (by rw [hstore])),
        t, htable.trans ht, hfree⟩
    | mapped =>
      obtain ⟨H, hH, hbud, hio, htab, hdesc3, t, ht, hfree⟩ := frame.files
      exact ⟨H, hheapStep hH, hbud,
        stdioInv hio hspEq hpipes hstatic physical.2,
        exitFileTableNil htab hspEq hstatic,
        descriptorIs hdesc3 kept timers,
        t, htable.trans ht, hfree⟩
  refine ⟨⟨frame.ex0, frame.cut0, frame.here0, frame.prefix_.trans pre, ex, atS,
    frame.outside.travel pre noEntry, hkept, hfiles, hstatics, kernel, physical,
    frame.allocationsAfterNoEntry pre noEntry⟩, ?_, ?_⟩
  · intro extra
    have pathTop : top.toNat ≤ (reg (atPrefix l ds0) .rdi).toNat := slot.modelPath.2.2.2.2.1
    have rd := Musl.Stdio.Exit.readableOfSpace hspEq extra.pathRead
    have load := (Musl.memLoad_of_memory htm.1 htm.2.1 _ 64).trans
      ((kept.load_disj (n := 64) hinjS extra.pathRead.1 (fun r hr => ⟨writeLow r hr, .inr (by
        rcases within r hr with rfl | ⟨_, hi⟩ | ⟨_, hi⟩
        · change 0x417328 ≤ _; dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega)⟩)))
    obtain ⟨_, eq⟩ := kept.eq
    exact ⟨rd, load.trans extra.pathLoad, hspEq ▸ extra.pathBytes.ofLoad rfl hspEq load,
      extra.unmapped.of_view hspEq ((expiredFileFrame timers).1.trans (by rw [eq]))⟩
  · intro sent
    apply AfterFseekSentinels.carry sent
    intro d dlo dhi
    dsimp only
    have num := rsp_sub_toNat (a := readerSp l ds0 - 96) (k := d) (by omega)
    rw [Musl.memLoad_of_memory htm.1 htm.2.1]
    apply kept.load_disj hinjS (winS.readAt (k := d) (n := 1) (by omega) (by omega)).1
    intro r hr
    refine ⟨writeLow r hr, ?_⟩
    rcases within r hr with rfl | ⟨lo, _⟩ | ⟨lo, _⟩
    · exact .inr (by change 0x417328 ≤ _; dsimp only; omega)
    · exact .inl (by dsimp only; omega)
    · exact .inl (by dsimp only; omega)

end ProvableZdr.Llama2c.Parts.Checkpoint
