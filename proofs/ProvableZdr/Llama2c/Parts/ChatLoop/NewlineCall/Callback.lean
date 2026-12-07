import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Execute
import ProvableZdr.Llama2c.ChatLoop.PiecePrintf
namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall


open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat.NativePrompt

/-- Translate the physical separation at a native cursor into the range
    certificate used by the two stdout callbacks. -/
theorem privateOfWritable {m ranges} (apart : Basic.Space.FilesApart m)
    (access : ∀ r ∈ ranges, Writable Img.code m r.1 r.2) :
    PrivateRanges m ranges := by
  intro r hr addr lo hi page off loc
  obtain ⟨mp, found, perm⟩ := (access r hr).2.1 (addr - r.1.toNat) (by omega)
  rw [show r.1.toNat + (addr - r.1.toNat) = addr by omega] at found
  change mp.pagePermissions.write = true at perm
  obtain ⟨pg, backed⟩ := Memory.backed_of_page_permissions (access := .write) perm
  simp only [Memory.location, AddressSpace.resolve, found, Option.bind_some, backed,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at loc
  have allowed : mp.permissions.write = true := by
    cases h : mp.kind <;> cases h' : mp.fileState <;>
      simp [AddressSpace.Mapping.pagePermissions, backed, h, h'] at perm ⊢ <;> assumption
  exact loc.1 ▸ apart addr mp pg found allowed backed

/-- All spill, errno, and FILE writes of the installed callback have
    writable mappings at entry, including the error return path. -/
theorem writerPrivate {l : Launch} {c sp} (h : PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩)
    (apart : Basic.Space.FilesApart c.mem) : PrivateRanges c.mem (WriteRequest.footprint c) := by
  apply privateOfWritable apart
  intro r member
  rcases List.mem_append.mp member with earlier | file
  · rcases List.mem_append.mp earlier with spills | errno
    · obtain ⟨⟨i, val⟩, mem, rfl⟩ := List.mem_map.mp spills
      apply h.input.room.write i
      rintro rfl
      simp [WriteRequest.spills, WriteRequest.saved, WriteRequest.vectors] at mem
    · let regs := c.args.set 4 (⟨64, WriteRequest.linkSlot c⟩ : Value)
      have spEq : word regs 4 = WriteRequest.linkSlot c := by unfold word regs; rw [Vector.getElem_set_self]; rfl
      have fsEq : word regs 53 = word c.args 53 := by simp [regs, word]
      have norm := h.scratch.normal regs spEq fsEq
      have original {p n} (w : Writable Img.code (WriteRequest.prepared c) p n) :
          Writable Img.code c.mem p n := by
        have view := (WriteRequest.frame c).space.symm
        exact ⟨w.1, Accessible.of_space' view w.2.1, fun a ha => Apart.of_space' view (w.2.2 a ha)⟩
      simp only [WriteRequest.errnoRanges, List.mem_cons, List.not_mem_nil, or_false] at errno
      rcases errno with rfl | rfl | rfl | rfl
      · have eq : WriteRequest.linkSlot c = StackWords.slot c (14 : WriteRequest.Slot) := by
          change c.rsp - 104 - 8 = c.rsp - 112
          bv_omega
        exact eq ▸ h.input.room.write 14 (by decide)
      · exact spEq ▸ original norm.saved.1
      · exact spEq ▸ original norm.link.1
      · exact fsEq ▸ original norm.slot
  · obtain rfl := List.mem_singleton.mp file
    exact h.input.access.write

/-- The probe's four ranges include the winsize scratch window even though
    the pipe descriptor returns ENOTTY. -/
theorem probePrivate {a : Output.FirstProbe.Context} (h : Output.FirstProbe.Room a)
    (apart : Basic.Space.FilesApart a.caller.mem)
    (window : Writable Img.code a.caller.mem (a.caller.rsp - 16) 8) :
    PrivateRanges a.caller.mem (StdoutWrite.writes a.caller) := by
  apply privateOfWritable apart
  intro r hr
  simp only [StdoutWrite.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h.access.writeAt 72 8 (by decide) (by decide)
  · exact window
  · exact h.access.writeAt 144 4 (by decide) (by decide)
  · exact h.spill

/-- The first-use ioctl changes the task phase and expiry state. Its child's
    physical-page exclusion follows from the same mapping and filesystem. -/
theorem probeChildPrivate {l : Launch} {c sp epoch before m child}
    (room : Output.FirstProbe.Room ⟨c, l, sp, epoch⟩)
    (apart : Basic.Space.FilesApart c.mem)
    (probed : Output.FirstProbe.Probed ⟨c, l, sp, epoch⟩ before m)
    (ch : StdoutWrite.Child c Syscalls.Errno.ENOTTY.result m child) :
    PrivateRanges child.mem (WriteRequest.footprint child) := by
  have view := (probed.prefix ch).space
  obtain ⟨prior, time, entered⟩ := probed.entered
  have eqF {a b : KernelData} (h : TimersExpired a b) : b.fileSystem = a.fileSystem := by
    induction h with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  have eqP : m.fileSystem = prior.fileSystem := by
    have changePhase := entered.trans probed.resumed
    obtain ⟨_, _, _, _, _, rfl⟩ := changePhase
    rfl
  obtain ⟨_, install⟩ := (StdoutWrite.installedFrame c).eq
  obtain ⟨_, store⟩ := (StdoutWrite.childFrame c Syscalls.Errno.ENOTTY.result m).eq
  have fs : child.mem.fileSystem = c.mem.fileSystem := by
    rw [ch.memory, store]
    exact eqP.trans ((eqF time).trans (by rw [install]))
  apply writerPrivate (l := l) (room.child before m probed child ch).1
  intro addr mp pg found wr bk
  rw [view] at found
  rw [fs]
  exact apart addr mp pg found wr bk



open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img WriteRequest PipeWrite
open Spec.Llama2c LinuxUser.Syscalls.Files
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev callAtStore (c : Call) (m : KernelData) : Call := {c with mem := m}

theorem guardTimers {c : Call} {k st} (time : TimersExpired c.mem k)
    (guard : ReturnGuard c st) : ReturnGuard (callAtStore c k) st := by
  have ret : (callAtStore c k).ret = c.ret :=
    Musl.memLoad_of_memory time.memory.1 time.memory.2.1 _ _
  cases st with
  | nil => exact guard
  | cons top st => cases top <;> simp only [ReturnGuard, ret] at guard ⊢ <;> exact guard

theorem transTime {a b c} (h : TimersExpired a b) (k : TimersExpired b c) : TimersExpired a c := by
  induction h with
  | refl => exact k
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih k)

private theorem preparedExpire (c : Call) (f s dl tm) :
    prepared (callAtStore c (expiredKernel c.mem f s dl tm)) =
      expiredKernel (prepared c) f s dl tm := by
  change StackWords.save _ (spills c) _ = _
  have aux {n} (xs : List (Fin (n+1) × Ptr)) (k : KernelData) :
      StackWords.save (callAtStore c (expiredKernel c.mem f s dl tm)) xs (expiredKernel k f s dl tm) =
        expiredKernel (StackWords.save c xs k) f s dl tm := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih =>
      simp only [StackWords.save, memStore_expiredKernel]
      exact ih _
  exact aux _ _

theorem preparedTimers (c : Call) {k} (time : TimersExpired c.mem k) :
    TimersExpired (prepared c) (prepared (callAtStore c k)) := by
  obtain ⟨v, m⟩ := c
  change TimersExpired m k at time
  induction time with
  | refl => exact .refl _
  | @expire m k f opened s dl tm found target armed rest ih =>
    let c : Call := ⟨v, m⟩
    have files : (prepared c).openFiles = m.openFiles := by
      obtain ⟨b, h⟩ := (WriteRequest.frame c).eq
      rw [h]
    apply TimersExpired.expire tm (files ▸ found) target armed
    rw [← preparedExpire c]
    exact ih

attribute [local irreducible] prepared StackWords.save

private theorem sinkTimers {m k fd id n} (time : TimersExpired m k) (sink : Sink m fd id n) :
    Sink k fd id n := by
  induction time with
  | refl => exact sink
  | @expire m _ f opened s dl tm found target _ _ ih =>
    apply ih
    obtain ⟨⟨tab, sel, d, num, pipe⟩, queue, reader⟩ := sink
    have different : d.entry.openFileId ≠ f := by
      intro eq
      obtain rfl := Option.some.inj ((eq ▸ d.openFilePresent).symm.trans found)
      rw [pipe] at target
      cases target
    have kept : (expiredKernel m f s dl tm).openFiles.openFiles.get? d.entry.openFileId = some d.openFile := by
      rw [expiredKernel_openFile d.openFilePresent, pipe]
      simp [expiredOpenTarget, different, pipeFile]
    let d' : DescriptorContext (expiredKernel m f s dl tm) tab := {d with openFilePresent := kept}
    exact ⟨⟨tab, sel, d', num, pipe⟩, queue, (Llama2c.Main.BuildTokenizerSampler.readersAfterExpiry dl tm found target id).trans reader⟩

/-- A timing change before entering __stdio_write preserves its physical
    vectors, write guards and pipe descriptor. -/
theorem writerEntryTimers {v m k fd id sp tid} (time : TimersExpired m k)
    (h : WriterEntry ⟨⟨v,m⟩,fd,id,sp,tid⟩) : WriterEntry ⟨⟨v,k⟩,fd,id,sp,tid⟩ := by
  induction time with
  | refl => exact h
  | @expire m _ f opened s dl tm found target armed _ ih =>
    apply ih
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    let d := callAtStore c z
    have one : TimersExpired m z := .expire tm found target armed (.refl _)
    have ep : prepared d = expiredKernel (prepared c) f s dl tm := preparedExpire c f s dl tm
    have errs : errnoRanges d = errnoRanges c := by
      unfold errnoRanges
      rw [ep]
      rfl
    refine ⟨⟨⟨h.input.room.read, h.input.room.write, h.input.room.apart⟩,
      ?_, h.input.apart, h.input.descriptor, h.input.allowed⟩,
      ⟨h.source.selected, h.source.allocated, h.source.low, h.source.user, h.source.read,
        h.source.separate, h.source.small⟩, ?_, ?_, h.ret, h.current⟩
    · exact WriteRequest.fileAccessOfSpace h.input.access rfl
    · change Scratch d
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u rsp fs
        rw [ep]
        exact errnoRoom (h.scratch.normal u rsp fs) rfl rfl
      · rw [ep]
        exact h.scratch.fs
      · rw [ep]
        exact h.scratch.fsApart
      · rw [errs, ep]
        exact h.scratch.separate
    · exact ⟨sinkTimers one h.pipe.sink, h.pipe.short, expiredCurrentQuiet one h.pipe.quiet,
        fun tid here hit => h.pipe.handler tid here ((expiredHandler one).mp hit), expiredNoKvm one h.pipe.kvm⟩

/-- A callback admitted after the prefix's timers yields the post for the
    original invocation. The syscall's prior store and return log stay fixed. -/
theorem writerPostBeforeTimers {v m k fd id sp tid o rs} (time : TimersExpired m k)
    (post : pipeWriteSpec.post ⟨⟨v,k⟩,fd,id,sp,tid⟩ o rs) :
    pipeWriteSpec.post ⟨⟨v,m⟩,fd,id,sp,tid⟩ o rs := by
  induction time with
  | refl => exact post
  | @expire m _ f opened s dl tm found target armed _ ih =>
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    let d := callAtStore c z
    obtain ⟨before, answers, raw, kernel, resumed, w, mid, log, p, answer, out, elapsed, df⟩ := ih post
    have time' : TimersExpired m z := .expire tm found target armed (.refl _)
    obtain ⟨prior, priorTime, parked⟩ := p.entered
    refine ⟨before, answers, raw, kernel, resumed, w, mid, log, ?_, answer, out, elapsed, df⟩
    refine ⟨p.current, ⟨prior, transTime (preparedTimers c time') priorTime, parked⟩,
      p.made, p.effect, p.phase, p.rax, ?_, ?_⟩
    · exact ⟨p.loop.sp, p.loop.n32, p.loop.n64, p.loop.nr, p.loop.iov, p.loop.remaining,
        p.loop.owner, p.loop.controls⟩
    · exact ⟨p.returned.abi, p.returned.frame, p.returned.result, p.returned.store⟩



open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Output.FirstProbe

private theorem installTimers (c : Call) {k} (time : TimersExpired c.mem k) :
    TimersExpired (StdoutWrite.installed c) (StdoutWrite.installed (callAtStore c k)) := by
  apply time.mapKernel (fun m => memStore m (word c.args 7 + 72) (0x40efff : Ptr))
  · intro m
    obtain ⟨b, h⟩ := (KeptBytes.store m (word c.args 7 + 72) (0x40efff : Ptr)).eq
    rw [h]
  · exact fun _ _ _ _ tm => ⟨tm, memStore_expiredKernel ..⟩

/-- The same ioctl was reached from the nominal entry, including any timers
    that expired before __stdout_write started executing. -/
theorem probedBeforeTimers {l sp epoch c k before m} (time : TimersExpired c.mem k)
    (h : Probed ⟨callAtStore c k, l, sp, epoch⟩ before m) :
    Probed ⟨c, l, sp, epoch⟩ before m := by
  obtain ⟨prior, elapsed, entered⟩ := h.entered
  exact ⟨h.current, ⟨prior, transTime (installTimers c time) elapsed, entered⟩, h.resumed⟩

theorem childBeforeTimers {c k m child} (h : StdoutWrite.Child (callAtStore c k) Syscalls.Errno.ENOTTY.result m child) :
    StdoutWrite.Child c Syscalls.Errno.ENOTTY.result m child :=
  ⟨h.file, h.source, h.count, h.stack, h.abi, h.memory⟩

theorem probeRoomTimers {l sp epoch v m k} (time : TimersExpired m k)
    (h : Room ⟨⟨v,m⟩, l, sp, epoch⟩) : Room ⟨⟨v,k⟩, l, sp, epoch⟩ := by
  induction time with
  | refl => exact h
  | @expire m _ f opened s dl tm found target armed _ ih =>
    apply ih
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    have one : TimersExpired m z := .expire tm found target armed (.refl _)
    refine ⟨Llama2c.Main.Exit.FileRep.memory h.file rfl rfl,
      WriteRequest.fileAccessOfSpace h.access rfl,
      ⟨h.kernel.current, ?_, expiredCurrentQuiet one h.kernel.quiet, expiredNoKvm one h.kernel.plain,
        fun hit => h.kernel.handler ((expiredHandler one).mp hit)⟩,
      h.timers.afterExpiry one, ?_, h.spill, h.apart, ?_⟩
    · exact Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.kernel.pipes found target
    · exact h.ret
    · intro before mid probed child args
      exact h.child before mid (probedBeforeTimers (c := c) one probed) child (childBeforeTimers args)

theorem probePostBeforeTimers {l sp epoch v m k o rs} (time : TimersExpired m k)
    (h : Output.FirstProbe.spec.post ⟨⟨v,k⟩, l, sp, epoch⟩ o rs) :
    Output.FirstProbe.spec.post ⟨⟨v,m⟩, l, sp, epoch⟩ o rs := by
  induction time with
  | refl => exact h
  | @expire m _ f opened s dl tm found target armed _ ih =>
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    have one : TimersExpired m z := .expire tm found target armed (.refl _)
    obtain ⟨abi, df, before, mid, inner, wrote, tail, kernel, log, answer, probed, child,
      post, value, elapsed, visit, last⟩ := ih h
    exact ⟨abi, df, before, mid, inner, wrote, tail, kernel, log, answer,
      probedBeforeTimers (c := c) one probed, childBeforeTimers child, post, value, elapsed, visit, last⟩



open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior PipeWrite
set_option maxHeartbeats 800000

/-- The stderr contribution is charged at the actual pre-reply kernel store. -/
def CallbackCredit (l : Launch) (c : Call) : Prop :=
  ∀ prior k, TimersExpired (WriteRequest.prepared c) prior → PhaseChanged prior k l.tid →
    (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
      stderrPending {l.initial with external := k} + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax

private theorem creditTimers {l v m k} (time : TimersExpired m k)
    (h : CallbackCredit l ⟨v,m⟩) : CallbackCredit l ⟨v,k⟩ := by
  have eq : WriteRequest.byteCount ⟨v,k⟩ = WriteRequest.byteCount ⟨v,m⟩ := by
    clear h
    induction time with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  intro prior z last phase
  rw [eq]
  exact h prior z (transTime (preparedTimers ⟨v,m⟩ time) last) phase

/-- Invoke the writer premise at the retimed native entry. Feed its return
    into the FILE wrapper continuation, retaining the physical reply. -/
theorem writerThen {l ds J visits p x c st sp t entry rs dest}
    (writer : Writer l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (ready : WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩)
    (target : WriteRequest.file c = stdout) (credit : CallbackCredit l c)
    (time : TimersExpired c.mem x.machine.external) (stack : ChatStack st) (guard : ReturnGuard c st)
    (en : Thread.enterFn image "__stdio_write" c.args x.machine.external st = some t)
    (run : Running x l.tid t)
    (next : ∀ {q y o childLog u}, NativeReplies l entry (ds ++ q) (rs ++ childLog) →
      pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o childLog →
      Thread.ret image st o = .next u → Running y l.tid u → Cursor l ds J visits q y →
      dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨v, m⟩ := c
  have actual := writerEntryTimers time ready
  have privateWrites := writerPrivate (l := l) actual cur.phys.kernel.filesApart
  apply mapEnd (ScopedChunk.chunk (writer actual target privateWrites (creditTimers time credit) cur stack (guardTimers (c := ⟨v, _⟩) time guard) en run))
  rintro q y ⟨o, childLog, u, records, post, ret, back, cursor⟩
  exact next (joinReplies log records) (writerPostBeforeTimers time post) ret back cursor

/-- Invoke the first-use probe at the live store, supplying a private
    footprint and a credit for every ENOTTY child that it can reach. -/
theorem probeThen {l ds J visits p x c st sp epoch t entry rs dest}
    (probe : Probe l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (ready : Output.FirstProbe.Room ⟨c, l, sp, epoch⟩)
    (target : word c.args 7 = stdout) (scratch : Writable code c.mem (c.rsp - 16) 8)
    (credit : ∀ before m child, Output.FirstProbe.Probed ⟨c, l, sp, epoch⟩ before m →
      StdoutWrite.Child c Syscalls.Errno.ENOTTY.result m child → CallbackCredit l child)
    (time : TimersExpired c.mem x.machine.external) (stack : ChatStack st) (guard : ReturnGuard c st)
    (en : Thread.enterFn image "__stdout_write" c.args x.machine.external st = some t)
    (run : Running x l.tid t)
    (next : ∀ {q y o childLog u}, NativeReplies l entry (ds ++ q) (rs ++ childLog) →
      Output.FirstProbe.spec.post ⟨c, l, sp, epoch⟩ o childLog →
      Thread.ret image st o = .next u → Running y l.tid u → Cursor l ds J visits q y →
      dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨v, initial⟩ := c
  have actual := probeRoomTimers time ready
  have view := congrArg (·.getD {}) time.memory.1
  have w : Writable code x.machine.external ((⟨v, initial⟩ : Call).rsp-16) 8 :=
    ⟨scratch.1, Accessible.of_space' view scratch.2.1, fun a ha => Apart.of_space' view (scratch.2.2 a ha)⟩
  have parent := probePrivate actual cur.phys.kernel.filesApart w
  apply mapEnd (ScopedChunk.chunk (probe actual target parent (fun before m child reached args =>
    ⟨probeChildPrivate actual cur.phys.kernel.filesApart reached args,
      credit before m child (probedBeforeTimers time reached) (childBeforeTimers args)⟩)
    cur stack (guardTimers (c := ⟨v, _⟩) time guard) en run))
  rintro q y ⟨o, childLog, u, records, post, ret, back, cursor⟩
  exact next (joinReplies log records) (probePostBeforeTimers time post) ret back cursor


open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Output

/-- The musl stderr FILE has a zero-capacity buffer. Its two Musl.Stdio.pending-byte
    pointers coincide in both the unopened and oriented states. -/
theorem stderrEmpty {m} (rep : FileRep m stderr .stderr) : Musl.Stdio.pending m stderr = 0 := by
  unfold Musl.Stdio.pending
  rcases rep.writeBounds with ⟨base, pos, _⟩ | ⟨lo, _, mid, hi⟩
  · rw [base, pos]; rfl
  · change _ ≤ _ + 0 at hi
    omega

private abbrev errCell (off : Nat) : Ptr := stderr + BitVec.ofNat 64 off

private theorem errStatic {off} (h : off ∈ [40, 56]) : (errCell off).toNat + 8 ≤ 0x419000 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

private theorem depthAdd (base : Ptr) (d n : Nat) :
    base - BitVec.ofNat 64 d - BitVec.ofNat 64 n = base - BitVec.ofNat 64 (d+n) := by
  rw [BitVec.ofNat_add]; bv_omega

/-- Geometry used at each emitting site, including a first-use probe's nested
    writer. Only the stack window and the empty stderr window are needed in
    addition to the queued-byte bound already present in WriterEntry. -/
structure WriterWindow (entry : KernelState) (c : Call) (d : Nat) : Prop where
  stack : Llama2c.Calls.Window c.mem (mainBase entry + 968) 32712 56
  low : 0x419000 ≤ (mainBase entry + 968).toNat - 32712
  rsp : c.rsp = mainBase entry + 968 - BitVec.ofNat 64 d
  empty : Musl.Stdio.pending c.mem stderr = 0

theorem WriterWindow.ofEntry {entry l H c d} (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] {l.initial with external := c.mem})
    (rsp : c.rsp = mainBase entry + 968 - BitVec.ofNat 64 d) : WriterWindow entry c d :=
  ⟨p.window, p.layout.stackBase, rsp, stderrEmpty stdio.staticErr⟩

private theorem WriterWindow.stackApart {entry c d} (w : WriterWindow entry c d)
    {off n k bytes} (static : (errCell off).toNat + 8 ≤ 0x419000)
    (depth : d + k ≤ 32712) (fits : bytes ≤ d + k)
    (ptr : n = c.rsp - BitVec.ofNat 64 k) : Apart c.mem (errCell off) 8 n bytes := by
  have bound := w.stack.high
  have floor := w.low
  have addr : n.toNat = (mainBase entry + 968).toNat - (d+k) := by
    rw [ptr, w.rsp, depthAdd]; exact w.stack.at_ depth
  exact w.stack.injective.apart (Nat.le_trans static (by decide)) (by omega)
    (.inl (by change (errCell off).toNat + 8 ≤ n.toNat; omega))

private theorem WriterWindow.stdoutApart {entry c d} (w : WriterWindow entry c d)
    {off r} (h : off ∈ [40, 56]) (hr : Within r (stdout, fileBytes)) :
    Apart c.mem (errCell off) 8 r.1 r.2 := by
  have inside : Within (errCell off, 8) (stderr, fileBytes) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (unfold Within; decide)
  exact w.stack.injective.apart (Nat.le_trans (errStatic h) (by decide)) (Nat.le_trans hr.2 (by decide))
    (NumDisjoint.within inside hr (by unfold NumDisjoint; decide))

private theorem currentAndPipes {m k} (time : TimersExpired m k) :
    k.current = m.current ∧ k.pipes = m.pipes := by
  induction time with
  | refl => exact ⟨rfl, rfl⟩
  | expire _ _ _ _ _ ih => exact ih

theorem creditOfWindow {l entry c d sp} (w : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d + 112 ≤ 32712)
    (ready : PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩) : CallbackCredit l c := by
  intro prior k time phase
  obtain ⟨q, found, _, bound⟩ := ready.pipe.sink.queue
  obtain ⟨_, written⟩ := (WriteRequest.frame c).eq
  have tc : prior.current = (WriteRequest.prepared c).current ∧ prior.pipes = (WriteRequest.prepared c).pipes := by
    exact currentAndPipes time
  have memory := phase.memory (tc.1.trans (written ▸ ready.current))
  have load (off : Nat) (h : off ∈ [40, 56]) : field k stderr off 64 = field c.mem stderr off 64 := by
    unfold field
    rw [Musl.memLoad_of_memory (memory.1.trans time.memory.1) (memory.2.trans time.memory.2.1)]
    apply (WriteRequest.frame c).load (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    obtain ⟨⟨i,v⟩, _, rfl⟩ := List.mem_map.mp hr
    have index := i.isLt
    exact w.stackApart (errStatic h) (k := 8*i.val) (by omega) (by omega) rfl
  have empty : stderrPending {l.initial with external := k} = 0 := by
    change (field k stderr 40 64).toNat - (field k stderr 56 64).toNat = 0
    rw [load 40 (by decide), load 56 (by decide)]
    exact w.empty
  have pipes : k.pipes = c.mem.pipes := by
    obtain ⟨_, _, _, _, _, rfl⟩ := phase
    exact tc.2.trans (by rw [written])
  have found' : k.pipe? l.ports.sink = some q := by simpa only [KernelData.pipe?, pipes] using found
  simpa [empty, Spec.Llama2c.pipeBytes, found', Pipe.queued] using bound

private theorem WriterWindow.probe {entry a d} {before m child} (w : WriterWindow entry a.caller d)
    (lo : 8 ≤ d) (hi : d+32 ≤ 32712) (file : word a.caller.args 7 = stdout)
    (io : FirstProbe.Probed a before m) (ch : StdoutWrite.Child a.caller Syscalls.Errno.ENOTTY.result m child) :
    WriterWindow entry child (d+32) := by
  have pref := io.prefix ch
  have cell (off : Nat) (h : off ∈ [40, 56]) :
      field child.mem stderr off 64 = field a.caller.mem stderr off 64 := by
    apply pref.load _ _ (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    simp only [StdoutWrite.writes, file, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact w.stdoutApart h (by unfold Within; decide)
    · exact w.stackApart (errStatic h) (k := 16) (by omega) (by omega) rfl
    · exact w.stdoutApart h (by unfold Within; decide)
    · exact w.stackApart (errStatic h) (k := 32) hi (by omega) rfl
  refine ⟨w.stack.of_space pref.space, w.low, ?_, ?_⟩
  · rw [ch.stack, w.rsp]; exact depthAdd _ d 32
  · unfold Musl.Stdio.pending; rw [cell 40 (by decide), cell 56 (by decide)]; exact w.empty


theorem probeFunds {entry a} (w : WriterWindow entry a.caller 3392) (file : word a.caller.args 7 = stdout)
    (ready : FirstProbe.Room a) : Writable Img.code a.caller.mem (a.caller.rsp - 16) 8 ∧
      ∀ before m child, FirstProbe.Probed a before m →
        StdoutWrite.Child a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m child → CallbackCredit a.launch child := by
  constructor
  · have ptr : a.caller.rsp - 16 = mainBase entry + 968 - BitVec.ofNat 64 (3392 + 16) := by
      rw [w.rsp]; exact depthAdd _ 3392 16
    rw [ptr]; exact w.stack.writeAt (by decide) (by decide)
  · intro before m child io ch
    exact creditOfWindow (w.probe (by decide) (by decide) file io ch) (by decide) (by decide)
      (ready.child before m io child ch).1

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
