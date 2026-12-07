import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapPath
import ProvableZdr.Llama2c.ReadCheckpoint.Frame.View
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.Reply
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Musl.Stdio.Close

/-!
# musl's `__mmap` for the checkpoint, through the kernel

`read_checkpoint` calls `__mmap(0, file_size, PROT_READ, MAP_PRIVATE, fd, 0)` (0x4020b1) on the
reopened read-only description at fd 3. The `mmap_satisfies` covers the anonymous calls
of the allocator. This is the same wrapper contract for the file-backed call: for every reply, the
one call made is `mmap` with the release arguments, its result and kernel data are a
`chosenEffect` of the checkpoint's description (an error with the kernel unchanged, or the dense
file installed at a fresh candidate address), and `__mmap` returns the result, or -1 with `errno`
set.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Mman ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open ProvableZdr.Llama2c.Basic.Space (SpaceReturn reply_space_ok replyEvery_space)

/-! ## The description across stores, expiries and phase changes -/

/-- Move the checkpoint description to kernel data with the same descriptor tables, open-file
descriptions, file tree and settings. -/
private def transferRegular {k k' : KernelData} (d : Source k) (tables : k'.currentFileTable? = k.currentFileTable?)
    (opened : k'.openFiles.openFiles.get? d.file.entry.openFileId = some d.file.openFile) (tree : k'.fileSystem = k.fileSystem)
    (settings : k'.hostFacts.settings = k.hostFacts.settings) : Source k' where
  table := d.table
  selected := tables.trans d.selected
  file := { d.file with
    openFilePresent := opened
    metadataPresent := by rw [tree]; exact d.file.metadataPresent }
  fd := d.fd
  status := d.status
  regular := d.regular
  tmpfs := d.tmpfs
  pages := d.pages
  contents := by
    change k'.fileSystem.contents.get? d.file.file = _
    rw [tree]; exact d.contents
  dense := d.dense
  charge := by
    have h := d.charge
    change Mmap.chargeGap? k' d.file.file = none
    unfold Mmap.chargeGap? KernelData.overcommit at h ⊢
    rw [tree, settings]; exact h

def transfer {k k' : KernelData} (d : Source k) (tables : k'.currentFileTable? = k.currentFileTable?)
    (opened : k'.openFiles = k.openFiles) (tree : k'.fileSystem = k.fileSystem)
    (settings : k'.hostFacts.settings = k.hostFacts.settings) : Source k' :=
  transferRegular d tables (opened ▸ d.file.openFilePresent) tree settings

@[simp] theorem transfer_file {k k' : KernelData} (d : Source k) tables opened tree settings :
    (transfer (k' := k') d tables opened tree settings).file.file = d.file.file := rfl

private theorem fieldsOfTasks {a b : KernelData} (h : { a with tasks := b.tasks } = b) :
    a.openFiles = b.openFiles ∧ a.fileSystem = b.fileSystem ∧ a.hostFacts.settings = b.hostFacts.settings := by
  rw [← h]; exact ⟨rfl, rfl, rfl⟩

def afterPhase {k k' : KernelData} {tid : Tid} (d : Source k) (p : PhaseChanged k k' tid)
    (cur : k.current = some tid) : Source k' :=
  have f := fieldsOfTasks p.eq_tasks
  transfer d (Musl.Stdio.Close.phase_table p cur) f.1 f.2.1 f.2.2

def withBacking {k : KernelData} (d : Source k) (b : BackingStore) :
    Source { k with backing := b } :=
  transfer d rfl rfl rfl rfl

private theorem sourceAfterExpiries {k k'} (h : TimersExpired k k') (d : Source k) :
    ∃ d' : Source k', d'.file.file = d.file.file := by
  induction h with
  | refl => exact ⟨d, rfl⟩
  | @expire k final id opened state dl tm found target armed rest ih =>
    have different : d.file.entry.openFileId ≠ id := by
      intro eq
      have obj := d.file.openFilePresent
      rw [eq, found] at obj
      obtain rfl := Option.some.inj obj
      rw [d.file.targetIsFile] at target
      contradiction
    have kept := expiredKernel_openFile d.file.openFilePresent id state dl tm
    have same : expiredOpenTarget id state dl d.file.entry.openFileId d.file.openFile.target = d.file.openFile.target := by
      simp [expiredOpenTarget, different, d.file.targetIsFile]
    rw [same] at kept
    exact ih (transferRegular d rfl kept rfl rfl)

/-! ## The contract -/

structure Activation where
  caller : Call
  src : Source caller.mem

/-- **`__mmap`'s precondition for the checkpoint call.** -/
structure ReadyWith (a : Activation) (timer : Prop) : Prop where
  entry : Musl.WrapperEntry image.code a.caller.args a.caller.mem mmapDepth
  space : ∃ sp, a.caller.mem.currentSpace? = some sp
  valid : ∀ sp, a.caller.mem.currentSpace? = some sp → Basic.Space.RegionsOk sp
  args : mmapArgs a.caller.args = fileArgs
  noTimer : timer
  /-- No page of the checkpoint file is mapped yet. -/
  fresh : ∀ x mp pg, (Memory.space a.caller.mem).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ a.src.file.file

abbrev FileReady (a : Activation) := ReadyWith a (NoArmedTimer a.caller.mem)

/-- **What a returned checkpoint `mmap` leaves**: the effect of some choice on the checkpoint's
description, in the current task's address space. -/
def FileOutcome (k : KernelData) (file : FileId) (value : BitVec 64) (k' : KernelData) : Prop :=
  ∃ task sp, k.currentTask? = some task ∧ k.currentSpace? = some sp ∧
    ∃ (d : Source k) (choice : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false)), d.file.file = file ∧
      value = (chosenEffect k task.space d.file.file choice).value ∧
      k' = (chosenEffect k task.space d.file.file choice).kernel

/-- Caller mappings, physical backing and direction flag after the checkpoint mmap wrapper. -/
structure ReturnFrame (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop extends
    Basic.Frame.Survives c.mem o.store [(fbase c.args, 64), (Musl.errnoSlotOf c.args c.mem, 4)] where
  direction : o.values[22] = c.args[22]
  nextPage : o.store.backing.nextPage = c.mem.backing.nextPage
  /-- The only physical cells that can change belong to the wrapper stack or errno. -/
  cells : ∀ page off, off < BackingStore.pageSize →
    (∀ w ∈ [(fbase c.args,64), (Musl.errnoSlotOf c.args c.mem,4)], ∀ j < w.2,
      Memory.location (Memory.space c.mem) (w.1 + BitVec.ofNat 64 j).toNat ≠ some (page,off)) →
    o.store.backing.read page off = c.mem.backing.read page off

private def fileSpecWith (frame : Call → CFG.Output Value KernelData Reg.count → Prop) (timer : Activation → Prop := fun a => NoArmedTimer a.caller.mem) : CallsSpec where
  Ctx := Activation
  pre a v m := a.caller.Holds v m ∧ ReadyWith a (timer a)
  post a o rs := ∃ t s d value k', a.caller.mem.current = some t ∧ rs = [(s, d)] ∧
    Musl.CallsKeptApart a.caller.mem s.external t id [Musl.wrapperFrame a.caller.args mmapDepth] ∧
    Musl.CallReplied s d Mmap.number (MmapRaw a.caller.args) value k' ∧
    FileOutcome s.external a.src.file.file value k' ∧
    a.caller.Returns o ∧
    word o.values 0 = (if Musl.ErrorResult (mmapFix a.caller.args value) then -1
      else mmapFix a.caller.args value) ∧
    (Musl.ErrorResult (mmapFix a.caller.args value) →
      memLoad o.store (Musl.errnoSlotOf a.caller.args a.caller.mem) 32 =
        (-(mmapFix a.caller.args value)).setWidth 32) ∧
    Musl.CallsKeptApart k' o.store t id
      (Musl.wrapperFrame a.caller.args mmapDepth ::
        Musl.errnoWrites (mmapFix a.caller.args value) (Musl.errnoSlotOf a.caller.args a.caller.mem)) ∧
    frame a.caller o

/-- Checkpoint mmap with the machine and physical backing frame. -/
def fileSpec : CallsSpec := fileSpecWith ReturnFrame

/-- Native file mmap accepts all timer histories, including those at cuts. -/
def timerFileSpec : CallsSpec := fileSpecWith ReturnFrame (fun _ => True)

/-- The original mmap contract, with its virtual mapped-byte frame. -/
def mappedFrameSpec : CallsSpec := fileSpecWith fun c o => Basic.Frame.Survives c.mem o.store
  [(fbase c.args,64),(Musl.errnoSlotOf c.args c.mem,4)]

theorem filePostMappedFrame {a o rs} (h : fileSpec.post a o rs) : mappedFrameSpec.post a o rs := by
  obtain ⟨t,s,d,value,k,cur,hist,pre,call,outcome,ret,rax,errno,post,frame⟩ := h
  exact ⟨t,s,d,value,k,cur,hist,pre,call,outcome,ret,rax,errno,post,frame.toSurvives⟩

theorem filePostDirection {a o rs} (h : fileSpec.post a o rs) : o.values[22] = a.caller.args[22] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,frame⟩ := h
  exact frame.direction

theorem notFixed {args : Regs} (h : mmapArgs args = fileArgs) : (mmapArgs args).flags ≠ 0x32 := by
  rw [h]; decide

theorem FileReady.offset {a : Activation} {timer : Prop} (r : ReadyWith a timer) :
    (word a.caller.args 9).setWidth 32 &&& 0xfff = 0 := by
  have h : word a.caller.args 9 = 0 := congrArg Mmap.Arguments.offset r.args
  rw [h]; decide

theorem FileReady.length {a : Activation} {timer : Prop} (r : ReadyWith a timer) :
    word a.caller.args 6 ≤ 0x7ffffffffffffffe := by
  have h : word a.caller.args 6 = lengthWord := congrArg Mmap.Arguments.length r.args
  rw [h]; decide

/-- Every byte mapped in the caller's space keeps its mapping and, on an allocated page, its
contents, under each choice. -/
theorem chosen_frame {k : KernelData} (d : Source k) {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : Basic.Space.RegionsOk sp)
    (fresh : ∀ x mp pg, sp.mappingAt? x = some mp → mp.kind.filePage? = some pg → pg.file ≠ d.file.file)
    {m : Nat} (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) :
    Basic.Space.Frame k (chosenEffect k t.space d.file.file choice).kernel
      (fun x => ∃ mp, sp.mappingAt? x = some mp) := by
  cases choice with
  | failed e => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
  | allocated a =>
    obtain ⟨place, eq⟩ := placementOfCandidate a.property
    have frame := Basic.Space.mmapFileRO cur found valid d.contents d.dense a.val lengthWord 3
      (fun x _ m pg hm hp => fresh x m pg hm hp)
    refine ⟨fun x ⟨mp, hmp⟩ => frame.mappings x ?_, frame.backing, frame.tree⟩
    have out := place.oldOutside (x := x) (by rw [hmp]; exact Option.some_ne_none _)
    unfold outside at out
    rwa [eq] at out

/-- **A returned checkpoint `mmap` changes only the caller's address space**, keeping the code,
and the armed timers. -/
theorem frame_byte {k k' : KernelData} {S : Nat → Prop} (frame : Basic.Space.Frame k k' S)
    (back : k'.backing = k.backing) {x : Nat} (hx : S x) :
    Memory.byte (Memory.space k') k'.backing x = Memory.byte (Memory.space k) k.backing x := by
  unfold Memory.byte
  rw [frame.location hx, back]

theorem outcome_spaceReturn {y k' : KernelData} {tid : Tid} {file : FileId} {value : BitVec 64}
    (out : FileOutcome y file value k') (cur : y.current = some tid)
    (valid : ∀ sp, y.currentSpace? = some sp → Basic.Space.RegionsOk sp)
    (fresh : ∀ x mp pg, (Memory.space y).mappingAt? x = some mp → mp.kind.filePage? = some pg →
      pg.file ≠ file) :
    SpaceReturn image y k' tid ∧ armedCount k' = armedCount y := by
  obtain ⟨task, sp, ht, hs, d, choice, hfile, rfl, rfl⟩ := out
  obtain ⟨o, -, tk, cu, pr, -⟩ := chosen_fields d task.space choice
  have found : y.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
  have my : Memory.space y = sp := by simp only [Memory.space, hs, Option.getD_some]
  have frame := chosen_frame d ht found (valid sp hs)
    (fun x mp pg hm hp => hfile ▸ fresh x mp pg (my ▸ hm) hp) choice
  refine ⟨⟨cu, tk, pr, ?_⟩, by unfold armedCount armedTimers; rw [o]⟩
  rintro task' htask' ⟨space, hspace, hcode⟩
  have same : task' = task := by
    have h : y.currentTask? = some task' := by
      simp only [KernelData.currentTask?, cur, Option.bind_some, htask']
    rw [ht] at h; exact (Option.some.inj h).symm
  subst same
  rw [found] at hspace; cases hspace
  have ct := chosen_currentTask d task'.space choice
  obtain ⟨sp', hsp'⟩ : ∃ sp', (chosenEffect y task'.space d.file.file choice).kernel.space? task'.space = some sp' := by
    cases choice with
    | failed e => exact ⟨_, found⟩
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated a =>
      have h := installedSpace (BitVec.ofNat 64 a.val) 3 found d.contents d.dense
      unfold installed at h
      rw [(placementOfCandidate a.property).2] at h
      exact h
  have cur' : (chosenEffect y task'.space d.file.file choice).kernel.currentSpace? = some sp' := by
    simp only [KernelData.currentSpace?, ct, ht, Option.bind_some, hsp']
  have ms : Memory.space (chosenEffect y task'.space d.file.file choice).kernel = sp' := by
    simp only [Memory.space, cur', Option.getD_some]
  refine ⟨sp', hsp', fun x hx => ?_⟩
  obtain ⟨low, mp, hmp, hexec, hbyte⟩ := hcode x hx
  have hm := frame.mappings x.1.toNat ⟨mp, hmp⟩
  have hb := frame_byte frame (chosen_fields d task'.space choice).2.2.2.2.2.1 (x := x.1.toNat) ⟨mp, hmp⟩
  rw [ms, my] at hm hb
  exact ⟨low, mp, hm ▸ hmp, hexec, hb.trans hbyte⟩

theorem fpost_kept {a : Activation} {rs : List (KernelState × Decision)}
    (out : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => fileSpec.post a {out with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd
    ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax, errno, after, frame⟩
  exact ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax,
    fun h => (memLoad_expiredKernel ..).trans (errno h),
    Musl.CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd,
    ⟨frame.toSurvives.expiredKernel file state deadline time, frame.direction, frame.nextPage, frame.cells⟩⟩


set_option maxHeartbeats 800000 in
/-- **Every reply to the pending `mmap`**: some reply goes on, and every accepted reply runs the
continuation to `__mmap`'s return (through `__syscall_ret`), where the postcondition holds. -/
theorem fpending {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {c : Call} {src : Source c.mem} {s : List (Frame KernelData)}
    {timer : Activation → Prop} (r : ReadyWith ⟨c, src⟩ (timer ⟨c, src⟩)) (cur : c.mem.current = some tid) {v raw : Regs} {m₄ : KernelData}
    (kept : KeptBytes c.mem m₄ [(fbase c.args, 64)])
    (p56 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12)
    (p48 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (h0 : word v 0 = 9) (h7 : word v 7 = word c.args 7) (h6 : word v 6 = word c.args 6)
    (h2 : word v 2 = ((word c.args 2).setWidth 32).signExtend 64)
    (h10 : word v 10 = ((word c.args 1).setWidth 32).signExtend 64)
    (h8 : word v 8 = ((word c.args 8).setWidth 32).signExtend 64) (h9 : word v 9 = word c.args 9)
    (h3 : word v 3 = ((word c.args 1).setWidth 32).setWidth 64) (h12 : word v 12 = word c.args 7)
    (h4 : word v 4 = fbase c.args + 8) (rest : KeepRest c.args v) (direction : v[22] = c.args[22])
    (hraw : ∀ i (hi : i < Reg.count), Live (Fn.__mmap.live 4) i → raw[i] = v[i])
    {y : VM.State image} {regs : Regs} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__mmap.ir place___mmap) "__mmap" 4 5 s
      (TimersExpired m₄) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd image (fileSpecWith ReturnFrame timer) ⟨c, src⟩ s tid obs acc) 30
        (acc ++ obs y.machine (.reply answers)) u := by
  have same (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mmap.live 4) i) : regs[i] = v[i] :=
    (atCall.live i hi h).trans (hraw i hi h)
  have sw (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mmap.live 4) i) : word regs i hi = word v i hi :=
    congrArg (Value.get 64) (same i hi h)
  have num : callNumber regs = Mmap.number := by
    change word regs 0 &&& 0xffffffff = 9
    rw [sw 0 (by decide) (by decide), h0]; rfl
  have rawOk : MmapRaw c.args (callArguments regs) := by
    change (⟨word regs 7, word regs 6, word regs 2, word regs 10, word regs 8, word regs 9⟩ :
      Mmap.Arguments) = mmapArgs c.args
    rw [sw 7 (by decide) (by decide), sw 6 (by decide) (by decide), sw 2 (by decide) (by decide),
      sw 10 (by decide) (by decide), sw 8 (by decide) (by decide), sw 9 (by decide) (by decide),
      h7, h6, h2, h10, h8, h9]
    rfl
  obtain ⟨bk, hbk⟩ := kept.1
  have cur₄ : m₄.current = some tid := by rw [hbk]; exact cur
  have ready₄ : Musl.CallsReady m₄ := by
    have r := r.entry.ready
    rw [hbk]; exact ⟨r.quiet, ⟨r.kvm.files, r.kvm.vms⟩, r.noHandler⟩
  obtain ⟨ycur, yspace, yback, yready, task, ytask, ycurTask⟩ :=
    callFacts atCall.ready atCall.phase cur₄ ready₄
  have sp₄ : m₄.currentSpace? = c.mem.currentSpace? := by rw [hbk]; rfl
  obtain ⟨sp, hsp⟩ := r.space
  have ys : y.machine.external.currentSpace? = some sp := yspace.trans (sp₄.trans hsp)
  have yms : Memory.space y.machine.external = Memory.space c.mem := by
    unfold Memory.space; rw [yspace, sp₄]
  have yvalid : ∀ sp', y.machine.external.currentSpace? = some sp' → Basic.Space.RegionsOk sp' :=
    fun sp' h => r.valid sp' (sp₄.symm.trans (yspace.symm.trans h))
  have decoded : Mmap.Arguments.decode (callArguments regs) = fileArgs := rawOk.trans r.args
  let d₄ : Source m₄ := hbk ▸ withBacking src bk
  obtain ⟨d₀, file₀⟩ := sourceAfterExpiries atCall.ready d₄
  let dy : Source y.machine.external := afterPhase d₀ atCall.phase (atCall.ready.memory.2.2.1.trans cur₄)
  have dfile : dy.file.file = src.file.file := by
    change d₀.file.file = _
    rw [file₀]
    subst hbk; rfl
  have codeY := codeIn_of_pending atCall.agrees atCall.pending ytask
  have codeMapped : ∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp := by
    obtain ⟨space, hspace, hcode⟩ := codeY
    have e : Memory.space y.machine.external = space := by
      simp only [Memory.space, KernelData.currentSpace?, ycurTask, Option.bind_some, hspace,
        Option.getD_some]
    intro b hb
    obtain ⟨-, mp, hmp, -, -⟩ := hcode b hb
    rw [← yms, e]; exact ⟨mp, hmp⟩
  have yfresh : ∀ x mp pg, (Memory.space y.machine.external).mappingAt? x = some mp →
      mp.kind.filePage? = some pg → pg.file ≠ src.file.file := by
    rw [yms]; exact r.fresh
  let R := fun value k' => FileOutcome y.machine.external src.file.file value k'
  have hexec : ∀ answers, (∃ err, Syscalls.execute y.machine.external Mmap.number
      (callArguments regs) answers profileCpu = .error (.input err)) ∨ ∃ value k', R value k' ∧
      Syscalls.execute y.machine.external Mmap.number (callArguments regs) answers profileCpu =
        .ok ⟨.returns value, k', []⟩ := by
    intro answers
    rcases file_every dy ycurTask ys yready.kvm (callArguments regs) decoded answers profileCpu
      with err | ⟨choice, hok⟩
    · exact .inl err
    · exact .inr ⟨_, _, ⟨task, sp, ycurTask, ys, dy, choice, dfile, rfl, rfl⟩, hok⟩
  have facts (value : BitVec 64) (k' : KernelData) (hR : R value k') :=
    outcome_spaceReturn hR ycur yvalid yfresh
  have noRestart (value k') (out : R value k') : Errno.restartCode? value = none := by
    obtain ⟨_, _, _, _, _, choice, _, rfl, _⟩ := out
    exact chosen_noRestart choice
  have hb : (Fn.__mmap.ir place___mmap).blocks 5 = some (Fn.__mmap.b5 place___mmap) := rfl
  have haddr : image.blockAddr "__mmap" 5 = some 0x408344 := Image.blockAddr_of_entry entry___mmap 5
  have hhandler := yready.noHandler tid 0x408344
  refine ⟨replyEvery_space atCall.agrees atCall.pending atCall.alone R yready.quiet num hexec
    (fun value k' hR => (facts value k' hR).1) noRestart (fun value k' hR => Nat.le_of_eq (facts value k' hR).2)
    ⟨_, _, _, ⟨task, sp, ycurTask, ys, dy, .failed .ENOMEM rfl, dfile, rfl, rfl⟩,
      file_some dy ycurTask ys yready.kvm (callArguments regs) decoded profileCpu .ENOMEM rfl⟩ func___mmap hb haddr hhandler, ?_⟩
  intro answers z u step running
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · rw [atCall.pending.reply_input yready.quiet (by rw [num]; exact hrej)] at step
    cases step
  obtain ⟨scope, z', regsRet, returned⟩ := reply_space_ok atCall.agrees atCall.pending yready.quiet
    num hok (noRestart value k' hR) (facts value k' hR).1 func___mmap hb haddr hhandler
  rw [returned.step] at step
  cases step
  rw [← returned.running.thread_eq running]
  have sc (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mmap.live 4) i) (n0 : i ≠ 0)
      (n1 : i ≠ 1) (n11 : i ≠ 11) : word scope i hi = word v i hi :=
    (congrArg (Value.get 64) (regsRet.2 i hi n0 n1 n11)).trans (sw i hi h)
  have s4 : word scope 4 = fbase c.args + 8 :=
    (sc 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4
  have s12 : word scope 12 = word c.args 7 :=
    (sc 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12
  have s3 : (word scope 3).setWidth 32 = (word c.args 1).setWidth 32 := by
    rw [sc 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have srest : KeepRest c.args scope := rest.trans
    ⟨sc 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      sc 13 (by decide) (by decide) (by decide) (by decide) (by decide),
      sc 14 (by decide) (by decide) (by decide) (by decide) (by decide),
      sc 15 (by decide) (by decide) (by decide) (by decide) (by decide),
      savedControls_of_eq (sc 53 (by decide) (by decide) (by decide) (by decide) (by decide))
        (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
          ((regsRet.2 39 (by decide) (by decide) (by decide) (by decide)).trans
            (same 39 (by decide) (by decide))))⟩
  have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
  obtain ⟨sret, -⟩ := facts value k' hR
  have kcur : k'.current = some tid := sret.current.trans ycur
  obtain ⟨zspace, zback⟩ := PhaseChanged.memory returned.store kcur
  obtain ⟨task', sp', ht', hs', d', choice, hf, hv, hk⟩ := hR
  have view : View m₄ z.machine.external (MmapKeeps c) := by
    have v1 : View m₄ y.machine.external (MmapKeeps c) := View.of_eq yspace yback
    have found' : y.machine.external.space? task'.space = some sp' := by
      simpa only [KernelData.currentSpace?, ht', Option.bind_some] using hs'
    have e' : Memory.space y.machine.external = sp' := by
      simp only [Memory.space, hs', Option.getD_some]
    have frame := chosen_frame d' ht' found' (yvalid sp' hs')
      (fun x mp pg hm hp => hf ▸ yfresh x mp pg (e' ▸ hm) hp) choice
    have inS : ∀ x, MmapKeeps c x → ∃ mp, sp'.mappingAt? x = some mp := by
      intro x ⟨⟨mp, hmp⟩, _⟩
      exact ⟨mp, by rw [← e', yms]; exact hmp⟩
    have v2 : View y.machine.external (chosenEffect y.machine.external task'.space d'.file.file choice).kernel
        (MmapKeeps c) :=
      ⟨fun x hx => frame.mappings x (inS x hx), fun x hx => frame_byte frame (chosen_fields d' task'.space choice).2.2.2.2.2.1 (inS x hx)⟩
    rw [← hk] at v2
    exact (v1.trans v2).trans (View.of_eq zspace zback)
  obtain ⟨ready, slot⟩ := fileReplyReady r.entry (notFixed r.args) codeMapped kept p56 p48 view s4 s12 s3 srest
  obtain ⟨o, path, ret, rax, footprint, errno, good⟩ := mreply c scope z.machine.external ready
  have obsEq : acc ++ obs y.machine (.reply answers) =
      acc ++ callsObserved obs [(y.machine, .reply answers)] := by simp [callsObserved]
  rw [obsEq]
  refine tail_returned (t := mBlock 5 Fn.__mmap.b5 scope z.machine.external []) path rfl
    (fun loc => loc "__mmap" _ 5 _ func___mmap hb) ?_ fpost_kept
  have w : Musl.WrapperEntry image.code c.args c.mem mmapDepth := r.entry
  have top : c.rsp = fbase c.args + 64 := (BitVec.sub_add_cancel _ _).symm
  have lo := fbase_low w
  refine ⟨tid, y.machine, .reply answers, value, k', cur, rfl, ?_,
    ⟨callArguments regs, rawOk, ?_, answers, rfl, hok⟩,
    ⟨task', sp', ht', hs', d', choice, hf, hv, hk⟩, ret, ?_, ?_, ?_, ?_⟩
  · refine Musl.wrapper_before_call ⟨kept.1, fun a low apart => kept.load low (fun w' hw' => ?_)⟩
      atCall.ready atCall.phase cur₄
    obtain rfl := List.mem_singleton.mp hw'
    exact apart _ List.mem_cons_self
  · rw [← num]; exact atCall.pending.madeCall
  · rw [rax, s0]
  · intro bad; rw [← s0] at bad; have e := errno bad; rw [slot, s0] at e; exact e
  · refine Musl.wrapper_after_call returned.store (.refl _) ⟨footprint.1, fun a alow apart => ?_⟩ kcur
    by_cases bad : Musl.ErrorResult (mmapFix c.args (word scope 0))
    · refine footprint.load alow (fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have fr := apart _ List.mem_cons_self
      change Apart z.machine.external a 8 (fbase c.args) 64 at fr
      rcases hr with rfl | rfl | rfl
      · rw [top, sub16]; dsimp only
        have := fbase_add w (a := 48) (by decide)
        exact fr.sub lo (by omega) (by omega)
      · rw [top, sub32]; dsimp only
        have := fbase_add w (a := 32) (by decide)
        exact fr.sub lo (by omega) (by omega)
      · rw [slot]
        rw [s0] at bad
        exact apart _ (List.mem_cons_of_mem _ (by
          simp only [Musl.errnoWrites, bad, ↓reduceIte, List.mem_singleton]))
    · rw [good bad]
  · have f48 := fbase_add w (a := 48) (by decide)
    have f32 := fbase_add w (a := 32) (by decide)
    have fr := w.frame.2
    change Readable c.mem (fbase c.args) 64 at fr
    have e16 : c.rsp - 16 = fbase c.args + BitVec.ofNat 64 48 := by rw [top, sub16]
    have e32 : c.rsp - 32 = fbase c.args + BitVec.ofNat 64 32 := by rw [top, sub32]
    have es : Musl.errnoSlot z.machine.external (word c.args 53) = Musl.errnoSlotOf c.args c.mem := slot
    let F : List Range := [(c.rsp-16,8),(c.rsp-32,8),(Musl.errnoSlot z.machine.external (word c.args 53),4)]
    let W : List Range := [(fbase c.args,64),(Musl.errnoSlotOf c.args c.mem,4)]
    have mapped (x : Range) (hx : x ∈ F) : Basic.Frame.Mapped c.mem x.1 x.2 := by
      dsimp only [F] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · show Basic.Frame.Mapped c.mem (c.rsp - 16) 8
        rw [e16]; exact Basic.Frame.Mapped.of_readable (fr.sub (by rw [f48]; omega) (by rw [f48]; omega))
      · show Basic.Frame.Mapped c.mem (c.rsp - 32) 8
        rw [e32]; exact Basic.Frame.Mapped.of_readable (fr.sub (by rw [f32]; omega) (by rw [f32]; omega))
      · show Basic.Frame.Mapped c.mem (Musl.errnoSlot z.machine.external (word c.args 53)) 4
        rw [es]; exact Basic.Frame.Mapped.of_writable w.errno
    have resumed : scope[22] = c.args[22] :=
      (regsRet.2 22 (by decide) (by decide) (by decide) (by decide)).trans
        ((same 22 (by decide) (by decide)).trans direction)
    have output : o.values[22] = scope[22] := by
      obtain ⟨n,u,_,steps,retStep⟩ := path.under rfl [.call "__mmap" 5 none]
      rw [Thread.ret_call_of_accepts (by rfl : Frame.accepts none o.tag = true),
        Thread.enter_of_blocks func___mmap hb] at retStep
      exact Basic.Direction.steps Basic.Direction.frozen func___mmap hb (fuel:=n+1)
        ⟨_,Nat.le_refl _,steps.trans (.succ retStep (.zero _))⟩
    have cover : Basic.Frame.Survives.Covers ((fbase c.args,64)::F) W := by
      intro x hx
      dsimp only [F,W] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, lo⟩
      · refine ⟨_, List.mem_cons_self, ?_, ?_, lo⟩ <;> dsimp only <;> rw [e16, f48] <;> omega
      · refine ⟨_, List.mem_cons_self, ?_, ?_, lo⟩ <;> dsimp only <;> rw [e32, f32] <;> omega
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_⟩ <;> dsimp only <;> (try rw [es])
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact w.errno.1
    have kernelBacking : k'.backing = y.machine.external.backing := by
      rw [hk]
      exact (chosen_fields d' task'.space choice).2.2.2.2.2.1
    have sameBacking : z.machine.external.backing = m₄.backing := zback.trans (kernelBacking.trans yback)
    refine ⟨(Basic.Frame.survives_of_view kept view (notFixed r.args) footprint mapped).widen cover,
      output.trans resumed, footprint.nextPage.trans ((congrArg BackingStore.nextPage sameBacking).trans kept.nextPage),?_⟩
    intro page off bound away
    have disjoint (x : Range) (hx : x ∈ (fbase c.args,64)::F) :
        ∀ j < x.2, Memory.location (Memory.space c.mem) (x.1+BitVec.ofNat 64 j).toNat ≠ some (page,off) := by
      obtain ⟨range,mem,lo,hi,limit⟩ := cover x hx
      exact location_ne_of_sub lo hi limit (away range mem)
    apply (footprint.cells page off bound ?_).trans
    · rw [sameBacking]
      exact kept.cells page off bound (fun x hx => List.mem_singleton.mp hx ▸ disjoint _ List.mem_cons_self)
    · intro x hx j hj
      have addr := toNat_add_ofNat (mapped x hx).1 hj
      obtain ⟨mp,found⟩ := Option.ne_none_iff_exists'.mp ((mapped x hx).2 j hj)
      let loc := (x.1+BitVec.ofNat 64 j).toNat
      have seen : (Memory.space c.mem).mappingAt? loc=some mp := by dsimp only [loc]; rw [addr]; exact found
      have sameMap := view.maps loc ⟨⟨mp,seen⟩,fun eq => (notFixed r.args eq).elim⟩
      rw [kept.space] at sameMap
      have atCell : Memory.location (Memory.space z.machine.external) loc = Memory.location (Memory.space c.mem) loc := by
        unfold Memory.location AddressSpace.resolve
        rw [sameMap]
      exact atCell ▸ disjoint x (List.mem_cons_of_mem _ hx) j hj

set_option maxHeartbeats 1000000 in
/-- **`__mmap` satisfies its contract through the kernel** (the checkpoint call). -/
private theorem mmapWith_satisfies (timer : Activation → Prop) : SatisfiesCalls image "__mmap" (fileSpecWith ReturnFrame timer) := by
  intro limit
  refine ⟨40 + (30 + 2), ?_⟩
  rintro ⟨c, src⟩ args m - ⟨⟨rfl, rfl⟩, r⟩ s
  have entered : Thread.enterFn image "__mmap" c.args c.mem s =
      some (mBlock 0 Fn.__mmap.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func func___mmap]; rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨n, v, m₄, hn, path, kept, p56, p48, h0, h7, h6, h2, h10, h8, h9, h3, h12, h4, rest⟩ :=
    filePrePath c r.entry (FileReady.offset r) (FileReady.length r) s
  have entryBlock : (Fn.__mmap.ir place___mmap).blocks 0 = some (Fn.__mmap.b0 place___mmap) := rfl
  have direction : v[22] = c.args[22] :=
    Basic.Direction.steps Basic.Direction.frozen func___mmap entryBlock (fuel:=40) ⟨n,hn,path⟩
  refine (CallsInvariant.steps (b := 30 + 2) (fun loc => loc.enterFn entered) path ?_).mono
    (by omega)
  apply CallsInvariant.inlineSyscall msite
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__mmap.live 4) i → raw[i] = v[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := m4_kernel v k s
    exact ⟨raw, live, step⟩
  · intro raw hraw y regs k atCall
    exact fpending (timer := timer) r taskEntry.current kept p56 p48 h0 h7 h6 h2 h10 h8 h9 h3 h12 h4 rest direction hraw atCall


theorem mmapFile_satisfies : SatisfiesCalls image "__mmap" fileSpec :=
  mmapWith_satisfies _

theorem mmapFileTimer_satisfies : SatisfiesCalls image "__mmap" timerFileSpec :=
  mmapWith_satisfies _

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile
