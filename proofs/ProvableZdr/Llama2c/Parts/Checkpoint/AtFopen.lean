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

private theorem rf1_atFopen_timersPipes {k k' : KernelData} (ht : TimersExpired k k') :
    k'.pipes = k.pipes := by
  induction ht with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem rf1_atFopen_heapInv_timers {E : Mallocng.HeapEnv} {H : Mallocng.HeapState}
    {k k' : KernelData} (h : Mallocng.HeapInv E k H) (ht : TimersExpired k k') :
    Mallocng.HeapInv E k' H := by
  induction ht with
  | refl => exact h
  | expire _ _ _ _ _ ih =>
    exact ih ⟨h.1, ⟨h.2.1.fields, h.2.1.rw, h.2.1.ctxRW⟩,
      ⟨h.2.2.budget, h.2.2.noFile, h.2.2.regionsAnon, h.2.2.foreignMapped, h.2.2.brk⟩⟩

private theorem rf1_atFopen_fileRep_ofStatic {m k : KernelData} {p : Ptr} {kind : Musl.Stdio.FileKind}
    (rep : FileRep m p kind) (sp : Memory.space k = Memory.space m)
    (hi : p.toNat + Musl.Stdio.fileBytes ≤ 0x419000)
    (words : ∀ (a : BitVec 64) bits, a.toNat + bits / 8 ≤ 0x419000 →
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
  exact words (p + BitVec.ofNat 64 off) bits (by rw [haddr]; omega)

private theorem rf1_atFopen_stdoutDrained {s : KernelState}
    (rep : FileRep s.external stdout .stdout) (zero : stdoutPending s = 0) :
    Musl.Stdio.ExitFile.drained s.external stdout := by
  have bounds := rep.writeBounds
  change WriteBounds _ (field s.external stdout 56 64) (field s.external stdout 40 64) _ _ at bounds
  change (field s.external stdout 40 64).toNat - (field s.external stdout 56 64).toNat = 0 at zero
  rcases bounds with ⟨lo, hi, _⟩ | ⟨_, ordered, _, _⟩
  · exact hi.trans lo.symm
  · exact BitVec.eq_of_toNat_eq (by omega)

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem atFopen {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.atFopenType l := by
  intro ds0 H0 ds y cut here ex0 pre ex atY noEntry timers physical kernel
  let s0 := atPrefix l ds0
  let c := checkpointReaderCall s0
  have slot : CheckpointSlot l ds0 H0 s0 := cut.extra
  have loc := slot.locals
  let top := (reg s0 .rsp + 24) + 968
  have hsp : c.rsp = reg s0 .rsp := (checkpointReaderCall_regs cut).1
  have ef : KeptBytes s0.external (entryStore c) (entryWrites c) := entryFrame c
  have hspTop : reg s0 .rsp = top - 992 := by dsimp only [top]; bv_omega
  have win0 : Llama2c.Calls.Window s0.external top 32712 56 := loc.heap.window
  have hspNat : (reg s0 .rsp).toNat = top.toNat - 992 := by
    rw [hspTop]; exact win0.at_ (k := 992) (by decide)
  have hwinBase : 0x419000 ≤ top.toNat - 32712 := loc.layout.stackBase
  have hwinLow : 32712 ≤ top.toNat := win0.low
  have hwinHigh : top.toNat + 56 ≤ Memory.userLimit := win0.high
  have hInWin : ∀ x ∈ entryWrites c, InWindow top 32712 56 x := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hkb : ∀ k ∈ entryOffsets, 8 ≤ k ∧ k ≤ 96 := by decide
    obtain ⟨klo, khi⟩ := hkb k hk
    refine ⟨992 + k, by omega, by dsimp only; omega, ?_⟩
    change c.rsp - BitVec.ofNat 64 k = top - BitVec.ofNat 64 (992 + k)
    rw [hsp, hspTop, BitVec.ofNat_add]
    bv_omega
  have htm := timers.memory
  have hspT : Memory.space y.machine.external = Memory.space (entryStore c) :=
    congrArg (·.getD {}) htm.1
  have hspEq : Memory.space y.machine.external = Memory.space s0.external :=
    hspT.trans ef.space
  have hstatic : ∀ (a : BitVec 64) bits, a.toNat + bits / 8 ≤ 0x419000 →
      memLoad y.machine.external a bits = memLoad s0.external a bits := by
    intro a bits hbound
    rw [Musl.memLoad_of_memory htm.1 htm.2.1]
    apply ef.load_disj win0.injective (Nat.le_trans hbound (by decide))
    intro w hw
    have hsub := HeapHere.within win0 (hInWin w hw)
    unfold Mallocng.Within windowRange at hsub
    dsimp only at hsub
    rw [win0.base] at hsub
    exact ⟨by omega, .inl (by dsimp only; omega)⟩
  have hpipes : y.machine.external.pipes = s0.external.pipes := by
    obtain ⟨_, hefEq⟩ := ef.eq
    have hp : (entryStore c).pipes = s0.external.pipes := by rw [hefEq]
    exact (rf1_atFopen_timersPipes timers).trans hp
  have hpipeBytes : ∀ id, Spec.Llama2c.pipeBytes y.machine id = Spec.Llama2c.pipeBytes s0 id := by
    intro id; simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hpipes]
  have hstdoutPend : stdoutPending y.machine = stdoutPending s0 := by
    unfold stdoutPending filePending
    rw [hstatic (0x417220 + 40) 64 (by decide), hstatic (0x417220 + 56) 64 (by decide)]
  have hstderrPend : stderrPending y.machine = stderrPending s0 := by
    unfold stderrPending filePending
    rw [hstatic (0x417020 + 40) 64 (by decide), hstatic (0x417020 + 56) 64 (by decide)]
  have hheapAt : HeapAt l ds H0 := by
    have hinvEF : Mallocng.HeapInv (heapEnv l) (entryStore c) H0 := (loc.heap.kept ef hInWin).inv
    have hinvY : Mallocng.HeapInv (heapEnv l) y.machine.external H0 :=
      rf1_atFopen_heapInv_timers hinvEF timers
    obtain ⟨fixed, encodes, hrec⟩ := cut.heap.history
    have hrec' : Receipts l ds H0 fixed encodes := by
      obtain ⟨turns, hds⟩ := pre
      rw [← hds]
      exact hrec.travel turns
        (CallLegs.OrdinaryTravel.noReturn (by rw [hds]; exact noEntry) cut.closed.noCrossing)
    exact ⟨by rw [atY]; exact hinvY, cut.heap.base, fixed, encodes, hrec'⟩
  have hnoFiles : memLoad y.machine.external 0x4177c0 64 = 0 :=
    (hstatic 0x4177c0 64 (by decide)).trans cut.files.noFiles
  have hstdio : Concrete.StdioInv l y.machine H0 := by
    have himg := cut.files.imageOfStaticWords hspEq hstatic
    refine ⟨
      rf1_atFopen_fileRep_ofStatic cut.files.staticIn hspEq (by decide) hstatic,
      rf1_atFopen_fileRep_ofStatic cut.files.staticOut hspEq (by decide) hstatic,
      rf1_atFopen_fileRep_ofStatic cut.files.staticErr hspEq (by decide) hstatic,
      ?_,
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq cut.files.threads.1,
        (hstatic 0x417361 8 (by decide)).trans cut.files.threads.2⟩,
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq cut.files.locks.1,
        (hstatic 0x417363 8 (by decide)).trans cut.files.locks.2⟩,
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq cut.files.listLock.1,
        (hstatic 0x4177b8 32 (by decide)).trans cut.files.listLock.2⟩,
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq cut.files.listHead.1,
        Musl.Stdio.Exit.writableOfSpace hspEq cut.files.listHead.2⟩,
      ⟨[], hnoFiles, List.nodup_nil, List.nodup_nil, by decide, by simp, by simp, by simp⟩,
      ?_, ?_, physical.2, ?_, hnoFiles, himg.1, himg.2⟩
    · intro pair hpair
      have hlow : pair.1.toNat + 64 / 8 ≤ 0x419000 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact ⟨Musl.Stdio.Exit.readableOfSpace hspEq (cut.files.references pair hpair).1,
        (hstatic pair.1 64 hlow).trans (cut.files.references pair hpair).2⟩
    · obtain ⟨consumed, hle, hbytes⟩ := cut.files.input
      exact ⟨consumed, hle, (hpipeBytes l.ports.source).trans hbytes⟩
    · intro hflag
      have hflag0 : (field s0.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
        unfold field at hflag ⊢
        rwa [hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 0) 32 (by decide)] at hflag
      obtain ⟨hsrc, hcur⟩ := cut.files.eof hflag0
      exact ⟨(hpipeBytes l.ports.source).trans hsrc,
        (hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64 (by decide)).trans
          (hcur.trans (hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64 (by decide)).symm)⟩
    · unfold CutCharge
      rw [hpipeBytes l.ports.sink, hstdoutPend, hstderrPend]
      exact cut.files.budget
  have hexitTab : Llama2c.Main.Exit.ExitFileTable [] y.machine.external := by
    have hinjY : AllInjective y.machine.external := win0.injective.of_space hspEq
    refine ⟨.inl rfl, hstdio.listHead.1, hstdio.listHead.2, hstdio.noFiles, ?_,
      hstdio.locks, hstdio.staticErr, ?_, ?_⟩
    · intro r hr
      apply hstdio.references r
      simp only [Musl.Stdio.Exit.refs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
    · rintro p (rfl | rfl | rfl | ⟨f, hf, _⟩)
      · exact ⟨_, hstdio.staticIn⟩
      · exact ⟨_, hstdio.staticOut⟩
      · exact ⟨_, hstdio.staticErr⟩
      · cases hf
    · rintro p (rfl | rfl | rfl | ⟨f, hf, _⟩)
      · refine ⟨⟨hstdio.staticIn.readable, hstdio.staticIn.writable,
          fun x y _ _ => hinjY x y trivial trivial⟩,
          hstdio.staticIn.noPendingWrite (by decide) (by decide), ?_⟩
        exact (hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 8) 64 (by decide)).trans
          (loc.beforeChat.empty.trans (hstatic (Musl.Stdio.stdin + BitVec.ofNat 64 16) 64 (by decide)).symm)
      · refine ⟨⟨hstdio.staticOut.readable, hstdio.staticOut.writable,
          fun x y _ _ => hinjY x y trivial trivial⟩,
          rf1_atFopen_stdoutDrained hstdio.staticOut (hstdoutPend.trans slot.noOutput.stdout),
          hstdio.staticOut.noPendingRead (.inl rfl)⟩
      · refine ⟨⟨hstdio.staticErr.readable, hstdio.staticErr.writable,
          fun x y _ _ => hinjY x y trivial trivial⟩,
          (Llama2c.ReadCheckpoint.stderrBounds hstdio.staticErr).1,
          hstdio.staticErr.noPendingRead (.inr rfl)⟩
      · cases hf
  have hkept : ReaderKept l ds0 y.machine.external := by
    intro a _ _
    exact ⟨by rw [hspT]; rfl, Basic.Frame.Survives.memByte_congr htm.1 htm.2.1 a⟩
  have hstatics : ReaderStatics l ds0 y.machine := by
    have herrWr : Writable Llama2c.Img.code s0.external 0x4180ac 4 := by
      simpa [Mallocng.errnoAddr, loc.layout.codeEq] using loc.heap.errno.2.2.2
    have habi : top.toNat % 16 = 8 := loc.abi
    have htop : top.toNat + 56 ≤ LinuxUser.AddressSpace.userAddressLimit := loc.top
    refine ⟨
      hstdio.references (0x416fc0, stderr) (by decide),
      Musl.Stdio.Exit.writableOfSpace hspEq herrWr,
      ⟨Musl.Stdio.Exit.readableOfSpace hspEq loc.heap.errno.1,
        (hstatic 0x418078 64 (by decide)).trans loc.heap.errno.2.1⟩,
      ⟨(hpipeBytes l.ports.sink).trans slot.noOutput.sink,
        hstdoutPend.trans slot.noOutput.stdout,
        hstderrPend.trans slot.noOutput.stderr⟩,
      hstdio.rodata,
      by rw [hspEq]; exact slot.zero,
      win0.of_space hspEq,
      ?_, ?_, ?_⟩
    · change 0x419000 + 2304 ≤ (reg s0 .rsp).toNat
      rw [hspNat]; omega
    · change (reg s0 .rsp).toNat % 16 = 8
      rw [hspNat]; omega
    · change (reg s0 .rsp).toNat ≤ LinuxUser.AddressSpace.userAddressLimit
      rw [hspNat]; omega
  have sinceLaunch : CallLegs.OrdinaryTravel.NoEntry l [] ds := by
    obtain ⟨turns, rfl⟩ := pre
    exact beforeFileMalloc slot.noHeapSinceLaunch noEntry
  obtain ⟨t, ht, free⟩ := slot.freeFd
  have table : y.machine.external.currentFileTable? = s0.external.currentFileTable? := by
    obtain ⟨_, hstore⟩ := ef.eq
    apply (Musl.Stdio.expiredSelection timers).1.trans
    change (entryStore c).currentFileTable? = _
    rw [hstore]
    rfl
  exact ⟨ex0, cut, here, pre, ex, atY, cut.closed.travel pre noEntry,
    hkept, ⟨hheapAt, hstdio, hexitTab, sinceLaunch, t, table.trans ht, free⟩, hstatics, kernel, physical, True.intro⟩

end ProvableZdr.Llama2c.Parts.Checkpoint
