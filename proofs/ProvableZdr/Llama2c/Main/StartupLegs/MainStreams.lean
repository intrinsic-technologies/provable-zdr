import ProvableZdr.Llama2c.Main.StartupLegs.Facts
import ProvableZdr.Llama2c.Main.Startup.StaticTls
import ProvableZdr.Llama2c.Main.Startup.Preserve
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals

/-! # The stdio state at the reached native main entry

`mainStreams` carries the launch stdio state (`filesAtLaunch`) to a state whose kernel data is
the reached main-entry store `d.mem`. The FILE words lie below the first libc global that
`__init_libc`/TLS write (`MainInput.belowData`), so they keep their launch values, and the
address space is the launch one (`MainInput.space`). The pipe queues are a premise: the
initializer's post frames speak of memory and the file table, not of pipe buffers. -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng
open Musl.Stdio (FileRep field Callbacks ReadBounds WriteBounds)
open ProvableZdr.Llama2c.Main.Startup (Input Initialized MainInput)

private theorem narrowLoad {m k : KernelData} {a : BitVec 64} (bits : Nat) (width : bits ≤ 64)
    (aligned : bits % 8 = 0) (eq : memLoad m a 64 = memLoad k a 64) : memLoad m a bits = memLoad k a bits := by
  have get (store : KernelData) := LinuxUserProofs.VM.extractLsb'_memLoad store a (n:=64) 0 bits (by decide) aligned (by omega)
  have slice := get m
  rw [eq] at slice
  simpa using slice.symm.trans (get k)

section
variable {l : Launch} {c o rs d} (h : Input l.initial c) (init : Initialized l.initial c o rs)
  (main : MainInput l.initial o d)
include h init main

/-- Every word below the first initializer-written global keeps its launch value at main (C's
    `MainInput.belowData`, whose module imports the unported `KernelFiles`). -/
private theorem belowData (a : BitVec 64) (bits : Nat) (width : bits ≤ 64)
    (aligned : bits % 8 = 0) (low : a.toNat + 8 ≤ 0x417314) :
    memLoad d.mem a bits = memLoad l.initial.external a bits := by
  apply narrowLoad bits width aligned
  have limit : a.toNat+8 ≤ 0x419000 := by omega
  exact (MainInput.afterInit h init main limit).trans ((ProvableZdr.Llama2c.Main.Startup.outsideWord h init (.refl _) a
    (by change _ ≤ 0x800000000000; omega) (.inl low)).trans (MainInput.beforeInit h limit))

/-- A static FILE below the first initializer-written global keeps its launch representation. -/
private theorem fileAtMain (p : BitVec 64) (kind : Musl.Stdio.FileKind)
    (low : p.toNat + Musl.Stdio.fileBytes + 8 ≤ 0x417314)
    (rep : FileRep l.initial.external p kind) : FileRep d.mem p kind := by
  have view := main.space h init
  have rd {a n} (r : Readable l.initial.external a n) : Readable d.mem a n := ⟨r.1,Llama2c.Accessible.of_space' view r.2⟩
  have wr {a n} (r : Writable Llama2c.Img.code l.initial.external a n) : Writable Llama2c.Img.code d.mem a n :=
    ⟨r.1,Llama2c.Accessible.of_space' view r.2.1,fun x hx => Llama2c.Apart.of_space' view (r.2.2 x hx)⟩
  have fld (off bits : Nat) (end_ : off ≤ Musl.Stdio.fileBytes) (small : bits ≤ 64) (align : bits % 8 = 0) :
      field d.mem p off bits = field l.initial.external p off bits := by
    apply belowData h init main _ _ small align
    unfold Musl.Stdio.fileBytes at end_ low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  refine ⟨rep.nonnull,rd rep.readable,wr rep.writable,(fld 120 32 (by decide) (by decide) (by decide)).trans rep.descriptor,
    (fld 168 64 (by decide) (by decide) (by decide)).trans rep.getlnUnused,
    (fld 140 32 (by decide) (by decide) (by decide)).trans rep.lock,
    (fun err => (fld 144 32 (by decide) (by decide) (by decide)).trans (rep.stderrLbf err)),?_,?_,
    (fld 88 64 (by decide) (by decide) (by decide)).trans rep.buf,(fld 96 64 (by decide) (by decide) (by decide)).trans rep.size,
    rep.bufLow,rd rep.bufRead,wr rep.bufWrite,?_,?_,?_,?_⟩
  · simpa (disch := decide) only [fld] using rep.flags
  · cases kind <;> simpa (disch := decide) only [Callbacks,fld] using rep.callbacks
  · simpa (disch := decide) only [fld] using rep.readBounds
  · simpa (disch := decide) only [fld] using rep.writeBounds
  · simpa (disch := decide) only [fld] using rep.noPendingWrite
  · simpa (disch := decide) only [fld] using rep.noPendingRead

end

/-- **The stdio state at the reached native main entry.** `s` is any state whose kernel data is
    the reached main-entry store, with the launch's descriptors (`pipes`) and pipe queues
    (`queues`). -/
theorem mainStreams {l : Launch} {c o rs d} {s : KernelState} (cfg : Input l.initial c)
    (init : Initialized l.initial c o rs) (main : MainInput l.initial o d) (mem : s.external = d.mem)
    (pipes : PipeFrame l s) (queues : ∀ id, Llama2c.pipeBytes s id = Llama2c.pipeBytes l.initial id) :
    StdioInv l s (firstHeap l) ∧ ProvableZdr.Llama2c.Main.BuildTokenizerSampler.BeforeChat s.external ∧ ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pristine l s := by
  have old := filesAtLaunch l
  have data := Musl.Stdio.LaunchImage.dataAtLaunch (startupLaunch l).loaded
  have view := main.space cfg init
  have rd {a n} (r : Readable l.initial.external a n) : Readable s.external a n := by
    rw [mem]; exact ⟨r.1,Llama2c.Accessible.of_space' view r.2⟩
  have ld (a : BitVec 64) (bits : Nat) (width : bits ≤ 64) (aligned : bits % 8 = 0) (low : a.toNat + 8 ≤ 0x417314) :
      memLoad s.external a bits = memLoad l.initial.external a bits := by
    rw [mem]; exact belowData cfg init main a bits width aligned low
  have flags := MainInput.libcFlags (startupLaunch l).loaded cfg init main
  have head : memLoad s.external 0x4177c0 64 = memLoad l.initial.external 0x4177c0 64 := by
    rw [mem]; exact main.staticWord cfg init 0x4177c0 (by decide) (by decide) (by decide)
  have lock : memLoad s.external 0x4177b8 32 = memLoad l.initial.external 0x4177b8 32 := by
    rw [mem]
    exact narrowLoad 32 (by decide) (by decide) (main.staticWord cfg init 0x4177b8 (by decide) (by decide) (by decide))
  have file (p : BitVec 64) (kind) (low : p.toNat + Musl.Stdio.fileBytes + 8 ≤ 0x417314)
      (rep : FileRep l.initial.external p kind) : FileRep s.external p kind := by
    rw [mem]; exact fileAtMain cfg init main p kind low rep
  have stdin0 : field s.external Musl.Stdio.stdin 0 32 = field l.initial.external Musl.Stdio.stdin 0 32 :=
    ld _ 32 (by decide) (by decide) (by decide)
  have stdin8 : field s.external Musl.Stdio.stdin 8 64 = field l.initial.external Musl.Stdio.stdin 8 64 :=
    ld _ 64 (by decide) (by decide) (by decide)
  have stdin16 : field s.external Musl.Stdio.stdin 16 64 = field l.initial.external Musl.Stdio.stdin 16 64 :=
    ld _ 64 (by decide) (by decide) (by decide)
  have stderr144 : field s.external Musl.Stdio.stderr 144 32 = field l.initial.external Musl.Stdio.stderr 144 32 :=
    ld _ 32 (by decide) (by decide) (by decide)
  have outPending : stdoutPending s = stdoutPending l.initial := by
    simp only [stdoutPending, filePending]
    rw [ld _ 64 (by decide) (by decide) (by decide), ld (0x417220 + 56) 64 (by decide) (by decide) (by decide)]
  have errPending : stderrPending s = stderrPending l.initial := by
    simp only [stderrPending, filePending]
    rw [ld _ 64 (by decide) (by decide) (by decide), ld (0x417020 + 56) 64 (by decide) (by decide) (by decide)]
  have outZero : stdoutPending l.initial = 0 := by
    simp (disch := decide) only [stdoutPending, filePending, data.load]
    decide +kernel
  have errZero : stderrPending l.initial = 0 := by
    simp (disch := decide) only [stderrPending, filePending, data.load]
    decide +kernel
  have empty : field l.initial.external Musl.Stdio.stdin 8 64 = field l.initial.external Musl.Stdio.stdin 16 64 := by
    simp (disch := decide) only [field, data.load]
    decide +kernel
  have lineBuffer : field l.initial.external Musl.Stdio.stderr 144 32 = 0xffffffff := by
    simp (disch := decide) only [field, data.load]
    decide +kernel
  obtain ⟨_, _, _, _, queued, _, found, drained, _, _⟩ := l.ok.queues
  have sinkEmpty : Llama2c.pipeBytes l.initial l.ports.sink = [] := by
    simp [Llama2c.pipeBytes, found, drained]
  refine ⟨⟨file _ _ (by decide) old.staticIn, file _ _ (by decide) old.staticOut,
    file _ _ (by decide) old.staticErr, ?_, ⟨rd old.threads.1, ?_⟩, ⟨rd old.locks.1, ?_⟩,
    ⟨rd old.listLock.1, lock.trans old.listLock.2⟩, ⟨rd old.listHead.1, ?_⟩,
    ⟨[], head.trans old.noFiles, by simp, by simp, by simp, by simp, by simp, by simp⟩, ?_, ?_, pipes, ?_,
    head.trans old.noFiles, ?_, (ld _ 64 (by decide) (by decide) (by decide)).trans old.gotFdopen⟩,
    ⟨stdin8.trans (empty.trans stdin16.symm), stderr144.trans lineBuffer⟩,
    ⟨(queues _).trans queued, stdin8.trans (empty.trans stdin16.symm), ?_⟩⟩
  · intro pair member
    obtain ⟨r, v⟩ := old.references pair member
    refine ⟨rd r, (ld _ _ (by decide) (by decide) ?_).trans v⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · rw [mem]; exact (flags 0 (by decide)).trans old.threads.2
  · rw [mem]; exact (flags 2 (by decide)).trans old.locks.2
  · have w := old.listHead.2
    rw [mem]
    exact ⟨w.1, Llama2c.Accessible.of_space' view w.2.1, fun x hx => Llama2c.Apart.of_space' view (w.2.2 x hx)⟩
  · obtain ⟨k, hk, eq⟩ := old.input
    exact ⟨k, hk, (queues _).trans eq⟩
  · intro flag
    rw [stdin0] at flag
    obtain ⟨drained', cursors⟩ := old.eof flag
    exact ⟨(queues _).trans drained', stdin8.trans (cursors.trans stdin16.symm)⟩
  · have b := old.budget
    unfold CutCharge at b ⊢
    rw [queues, outPending, errPending]
    exact b
  · refine ⟨fun a n lo hi => rd (old.rodata.access a n lo hi), fun a lo hi => ?_, ?_⟩
    · have w := ld a 8 (by decide) (by decide) (by omega)
      have byte := memByte_of_memLoad_eq w 0 (by decide)
      exact (by simpa using byte : memByte s.external a = memByte l.initial.external a).trans (old.rodata.byte a lo hi)
    · rw [mem]; exact old.rodata.inj.of_space view
  · rw [queues, sinkEmpty, outPending, errPending, outZero, errZero]
    rfl

end ProvableZdr.Llama2c.Composition.Concrete
