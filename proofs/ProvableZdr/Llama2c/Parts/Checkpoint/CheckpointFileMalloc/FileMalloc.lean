import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFopen
import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerPublic
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Mallocng.ScratchDepth.FileOwnerContract

/-! The construction of the checkpoint FILE allocation from the reader proof. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.CheckpointFileMalloc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem reentry_of_sameControls {s : KernelState} {k : KernelData}
    (r : Concrete.Reentry s)
    (hcode : ∀ (img : Image KernelData), img.code = Llama2c.Img.code →
      ∀ task, k.currentTask? = some task → CodeInSpace img k task.space) :
    Concrete.Reentry { s with external := k } :=
  ⟨r.cpl, r.thread,
   ⟨r.processor.efer, r.processor.cr4, r.processor.debug, r.processor.aet, r.processor.event,
    r.processor.active, r.processor.msr,
    @DecoderFeatures.of_sameControls (LinuxUserProofs.Platform.Profile.bindings 0) KernelData s
      { s with external := k }
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ r.processor.features,
    r.processor.cr0Value, r.processor.cr4Value, r.processor.supported⟩,
   ⟨r.syscall.lstar, r.syscall.sce⟩,
   hcode⟩

private theorem checkpointReaderCall_rsp (s : KernelState) :
    (checkpointReaderCall s).rsp = reg s .rsp := by
  simp only [checkpointReaderCall, Call.rsp, word, argsOf_get]; rfl

private theorem checkpointReaderCall_regs_any (s : KernelState) :
    let c := checkpointReaderCall s
    c.rsp = reg s .rsp ∧ c.mem = s.external ∧
    word c.args 7 = reg s .rdi ∧ word c.args 6 = reg s .rsi ∧
    word c.args 2 = reg s .rdx ∧ word c.args 1 = reg s .rcx ∧
    word c.args 8 = reg s .r8 ∧ word c.args 9 = reg s .r9 := by
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [checkpointReaderCall, Call.rsp, word, argsOf_get]; rfl

/-- Pure `StepsN` inside `read_checkpoint` block 0 to `fopen` entry (`n ≤ 64`). -/
private theorem checkpointPrologueSteps {l : Launch} {ds : List Decision} {H : HeapState}
    {s : KernelState} (slot : CheckpointSlot l ds H s)
    (stack : List (Frame KernelData)) :
    let c := checkpointReaderCall s
    ∃ t n, n ≤ 64 ∧
      Thread.enterFn image "fopen" (fopenArgs c.args) (entryStore c) (frames 1 0x401f8c stack) = some t ∧
      StepsN image n (block 0 (Fn.read_checkpoint.b0 place_read_checkpoint) c.args c.mem stack) t := by
  let c := checkpointReaderCall s
  obtain ⟨t, entered, n, le, steps⟩ := checkpointFopenSteps slot c (checkpointReaderCall_rsp s) rfl stack
  exact ⟨t, n, le, entered, steps⟩

private theorem pidCompare_eq (a b : ProcessId) : compare a b = .eq ↔ a = b := by
  cases a; cases b
  simp only [compare, instOrdProcessId.ord, ProcessId.mk.injEq, Ordering.then_eq_eq, and_true]
  exact compareOfLessAndEq_eq_eq Nat.le_refl Nat.not_le

private local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) where
  eq_of_compare h := (pidCompare_eq _ _).mp h

private abbrev procWithNofile5 (proc : LinuxUser.Process) : LinuxUser.Process :=
  { proc with limits := proc.limits.insert RLIMIT_NOFILE (fixedLimit 5) }

private abbrev kernelWithNofile5 (k : KernelData) (pid : ProcessId) (proc : LinuxUser.Process) : KernelData :=
  { k with processes := k.processes.insert pid (procWithNofile5 proc) }

private abbrev stateWithNofile5 (s : KernelState) (pid : ProcessId) (proc : LinuxUser.Process) : KernelState :=
  { s with external := kernelWithNofile5 s.external pid proc }

private theorem procWithNofile5_nofile (proc : LinuxUser.Process) :
    (Open.nofileLimit (procWithNofile5 proc)).toOption = some 5 := by
  simp only [Open.nofileLimit, ResourceLimits.limit,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
  rfl

private theorem procWithNofile5_data (proc : LinuxUser.Process) :
    (procWithNofile5 proc).limits[RLIMIT_DATA]? = proc.limits[RLIMIT_DATA]? := by
  simp only [Std.TreeMap.getElem?_insert]
  split
  · rename_i h; exact absurd h (by decide)
  · rfl

private theorem kernelWithNofile5_process {k : KernelData} {pid : ProcessId} {proc : LinuxUser.Process} :
    (kernelWithNofile5 k pid proc).process? pid = some (procWithNofile5 proc) := by
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert_self]

private theorem kernelWithNofile5_process_eq {k : KernelData} {pid : ProcessId} {proc : LinuxUser.Process}
    {q : ProcessId} {p : LinuxUser.Process}
    (h : (kernelWithNofile5 k pid proc).process? q = some p) :
    (q = pid ∧ p = procWithNofile5 proc) ∨ (q ≠ pid ∧ k.process? q = some p) := by
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert] at h
  split at h
  · rename_i heq
    have hqp : pid = q := (pidCompare_eq _ _).mp heq
    cases Option.some.inj h
    exact .inl ⟨hqp.symm, rfl⟩
  · rename_i hne
    have hqp : q ≠ pid := fun e => hne ((pidCompare_eq _ _).mpr e.symm)
    exact .inr ⟨hqp, by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using h⟩

private theorem noHandler_withNofile5 {k : KernelData} {pid : ProcessId} {proc : LinuxUser.Process}
    (hproc : k.process? pid = some proc) (hno : ∀ t a, ¬ HandlerAt k t a) :
    ∀ t a, ¬ HandlerAt (kernelWithNofile5 k pid proc) t a := by
  rintro t a ⟨tk, pr, sig, htk, hpr, h1, h2, h3⟩
  rcases kernelWithNofile5_process_eq hpr with ⟨rfl, rfl⟩ | ⟨_, hold⟩
  · exact hno t a ⟨tk, proc, sig, htk, hproc, h1, h2, h3⟩
  · exact hno t a ⟨tk, pr, sig, htk, hold, h1, h2, h3⟩

private theorem kernelFacts_withNofile5 {l : Launch} {s : KernelState}
    (kf : KernelFacts l s) {task : Task} {proc : LinuxUser.Process}
    (cur : s.external.current = some l.tid)
    (htask : s.external.task? l.tid = some task)
    (hproc : s.external.process? task.process = some proc) :
    KernelFacts l (stateWithNofile5 s task.process proc) ∧
    (stateWithNofile5 s task.process proc).external.currentProcess? = some (procWithNofile5 proc) := by
  let k5 := kernelWithNofile5 s.external task.process proc
  let s5 := stateWithNofile5 s task.process proc
  have hcurP : k5.currentProcess? = some (procWithNofile5 proc) := by
    simp only [KernelData.currentProcess?, KernelData.currentTask?, k5,
      KernelData.task?, cur, Option.bind_some]
    change (s.external.task? l.tid).bind (fun t => k5.process? t.process) = _
    rw [htask, Option.bind_some]
    exact kernelWithNofile5_process
  have hdata5 : CurrentDataLimit k5 := by
    obtain ⟨p0, lim0, hp0, hlim0, hge0⟩ := kf.dataLimit
    have hp0' : s.external.process? task.process = some p0 := by
      simpa only [KernelData.currentProcess?, KernelData.currentTask?, cur, htask, Option.bind_some] using hp0
    cases Option.some.inj (hp0'.symm.trans hproc)
    exact ⟨procWithNofile5 proc, lim0, hcurP, (procWithNofile5_data proc).trans hlim0, hge0⟩
  have hstaged5 : LaunchState.Staged k5 l.tid := by
    obtain ⟨t0, p0, hst, hge, hsig⟩ := kf.staged
    cases Option.some.inj (hst.found.symm.trans htask)
    cases Option.some.inj (hst.group.symm.trans hproc)
    have hchild5 : k5.childrenOf l.tid = [] := by
      simp only [KernelData.childrenOf, List.filterMap_eq_nil_iff]
      rintro ⟨qid, qp⟩ hmem
      have hget : k5.process? qid = some qp := by
        simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      rcases kernelWithNofile5_process_eq hget with ⟨rfl, rfl⟩ | ⟨_, hold⟩
      · simp [hst.modeled]
      · have holdMem : (qid, qp) ∈ s.external.processes.toList :=
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
            (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hold)
        exact List.filterMap_eq_nil_iff.mp hst.children (qid, qp) holdMem
    have hnoz5 : NoExternalZombie k5 := by
      intro qid qp hget
      rcases kernelWithNofile5_process_eq hget with ⟨rfl, rfl⟩ | ⟨_, hold⟩
      · simpa only [LinuxUser.Process.exitStatus] using hst.zombies task.process proc hproc
      · exact hst.zombies qid qp hold
    refine ⟨task, procWithNofile5 proc,
      ⟨hst.found, kernelWithNofile5_process, hst.alone, hst.robust, hst.outsideInit,
       hchild5, hst.modeled, hst.external, hst.notifying, hnoz5⟩, hge, hsig⟩
  have ks5 : KernelStore s5 :=
    ⟨⟨kf.noKvm.files, kf.noKvm.vms⟩, noHandler_withNofile5 hproc kf.noHandler, kf.space, ⟨procWithNofile5 proc, hcurP⟩,
     kf.allocatedFiles, kf.allocatedMappings, kf.filesApart⟩
  exact ⟨⟨ks5, kf.armedBound, kf.timers, kf.taskProcess, hdata5,
    ⟨procWithNofile5 proc, 5, hcurP, procWithNofile5_nofile proc⟩,
    kf.fsContext, kf.fileSystem, kf.idsMapped, kf.socketAbsent,
    hstaged5, kf.low, kf.quiet⟩, hcurP⟩

private theorem checkpointSlot_withNofile5 {l ds H s pid proc}
    (slot : CheckpointSlot l ds H s) (cur : s.external.current = some l.tid)
    {task : Task} (htask : s.external.task? l.tid = some task) (hpid : pid = task.process)
    (hproc : s.external.process? pid = some proc) :
    CheckpointSlot l ds H (stateWithNofile5 s pid proc) := by
  subst hpid
  have hcurP : (kernelWithNofile5 s.external task.process proc).currentProcess? = some (procWithNofile5 proc) := by
    simp only [KernelData.currentProcess?, KernelData.currentTask?,
      KernelData.task?, cur, Option.bind_some]
    change (s.external.task? l.tid).bind (fun t => (kernelWithNofile5 s.external task.process proc).process? t.process) = _
    rw [htask, Option.bind_some]
    exact kernelWithNofile5_process
  have h := slot.locals
  have hmode := h.mode
  have hready : Musl.CallsReady (stateWithNofile5 s task.process proc).external :=
    ⟨h.heap.sys.ready.quiet, ⟨h.heap.sys.ready.kvm.files, h.heap.sys.ready.kvm.vms⟩,
     noHandler_withNofile5 hproc h.heap.sys.ready.noHandler⟩
  have hsys5 : HeapSys (stateWithNofile5 s task.process proc).external :=
    ⟨hready, h.heap.sys.space, ⟨h.heap.sys.allocated.files, h.heap.sys.allocated.mapped⟩,
     h.heap.sys.files, ⟨procWithNofile5 proc, hcurP⟩⟩
  have hinv5 : HeapInv (heapEnv l) (stateWithNofile5 s task.process proc).external H :=
    ⟨h.heap.inv.1, ⟨h.heap.inv.2.1.fields, h.heap.inv.2.1.rw, h.heap.inv.2.1.ctxRW⟩,
     ⟨h.heap.inv.2.2.budget, h.heap.inv.2.2.noFile, h.heap.inv.2.2.regionsAnon,
      h.heap.inv.2.2.foreignMapped, h.heap.inv.2.2.brk⟩⟩
  have hheap5 : Llama2c.Calls.HeapHere (heapEnv l) H 0x418078
      (samplerKeep (stateWithNofile5 s task.process proc).external (reg (stateWithNofile5 s task.process proc) .rsp + 24))
      (stateWithNofile5 s task.process proc).external ((reg (stateWithNofile5 s task.process proc) .rsp + 24) + 968) 32712 56 :=
    ⟨h.heap.window.of_space rfl, hinv5, hsys5, h.heap.errno,
     h.heap.tpOut, h.heap.stackOff, h.heap.tpOff,
     h.heap.errnoOff, h.heap.auxv, h.heap.keepOff, h.heap.keepMapped⟩
  have hloc5 : MainLocalsMem l H (stateWithNofile5 s task.process proc) (reg (stateWithNofile5 s task.process proc) .rsp + 24) :=
    ⟨⟨hmode.injective, hmode.low, hmode.stack, hmode.retRead, hmode.retWrite, hmode.pointer,
      hmode.argument, hmode.literal, hmode.argApart, hmode.litApart⟩,
     h.argvHigh, h.user, h.system, h.fs, h.df, h.abi, h.top, hheap5, h.layout, h.noFiles,
     h.sentinels, ⟨h.beforeChat.empty, h.beforeChat.lineBuffer⟩,
     ⟨h.pristine.source, h.pristine.empty, h.pristine.output⟩⟩
  exact ⟨hloc5, slot.transformer, slot.steps, slot.seed, slot.options, slot.mx, slot.gs,
    ⟨slot.noOutput.sink, slot.noOutput.stdout, slot.noOutput.stderr⟩,
    slot.settings, slot.noHeapSinceLaunch,
    ⟨slot.rodata.access, slot.rodata.byte, slot.rodata.inj⟩, slot.gotFdopen,
    slot.singleSpace, slot.space, slot.modelPath, slot.path, slot.freeFd, slot.unmapped,
    slot.inodesUnmapped, slot.modelUnmapped, slot.zero⟩

private theorem stdioInv_withNofile5 {l s H pid proc} (h : Concrete.StdioInv l s H) :
    Concrete.StdioInv l (stateWithNofile5 s pid proc) H := by
  have repEq {p k} (r : FileRep s.external p k) : FileRep (stateWithNofile5 s pid proc).external p k :=
    r.words r.readable r.writable r.bufRead r.bufWrite (fun _ _ _ => rfl)
  have lkEq : ∀ {fs prev head}, Linked s.external prev head fs →
      Linked (stateWithNofile5 s pid proc).external prev head fs := by
    intro fs
    induction fs with
    | nil => intro _ _ lk; exact lk
    | cons f rest ih => intro _ _ lk; exact ⟨lk.1, lk.2.1, ih lk.2.2⟩
  obtain ⟨fs, lk, u1, u2, cnt, mems, ap1, ap2⟩ := h.files
  refine ⟨repEq h.staticIn, repEq h.staticOut, repEq h.staticErr, h.references,
    h.threads, h.locks, h.listLock, h.listHead,
    ⟨fs, lkEq lk, u1, u2, cnt, fun f hf => ?_, ap1, ap2⟩,
    h.input, h.eof,
    ⟨h.endpoints.stdin, h.endpoints.stdout, h.endpoints.stderr, h.endpoints.identities,
     h.endpoints.source, h.endpoints.closed, h.endpoints.sink, h.endpoints.reader⟩,
    h.budget, h.noFiles, ⟨h.rodata.access, h.rodata.byte, h.rodata.inj⟩, h.gotFdopen⟩
  obtain ⟨kd, ow, rp, fd⟩ := mems f hf
  exact ⟨kd, ow, repEq rp, fd⟩

private theorem lookup_rec_transport {e x : Open.LookupResult} (h : e = x) {β : Type}
    (a1 : ∀ f m, e = .existing f m → β) (a2 : ∀ p n m, e = .creatable p n m → β)
    (a3 : ∀ err, e = .failed err → β) (a4 : ∀ r, e = .gap r → β) :
    (Open.LookupResult.rec (motive := fun y => e = y → β) a1 a2 a3 a4 e) rfl =
      (Open.LookupResult.rec (motive := fun y => e = y → β) a1 a2 a3 a4 x) h := by
  subst h; rfl

private theorem open_choice_existing (k : KernelData) (R : Open.Resources) (Q : Open.Request) (P : List UInt8)
    (F : FileId) (M : FileMetadata) (T : OpenTarget) (K2 : KernelData) (d : Nat)
    (hprep : Open.prepare k R Q = .ready P) (hlook : Open.lookup k R Q P = .existing F M)
    (hafter : Open.afterLookupDeterministicError Q M (k.fileSystem.isDeviceNode F)
      (k.fileInUseForExec F) = none)
    (hopen : Open.openTarget k Q F M = .ok (T, K2))
    (hinterp : (Q.modifies && k.interpreterMapped F) = false)
    (hlow : FileTable.LowestFree R.fileTable R.descriptorLimit 0 d) :
    (Open.Choice.read k R Q).run ⟨k, [.value d], [], some [], profileCpu⟩ =
      .ok (.openedExisting ⟨d, hlow⟩ P hprep F M hlook hafter T K2 hopen, ⟨k, [], [], some [], profileCpu⟩) := by
  unfold Open.Choice.read
  run_tac Lean.Elab.Tactic.withMainContext do
    for suffix in ["decodeAfterLookup", "decodeTruncationFailure", "reservation"] do
      let n := Lean.Name.str (Lean.Name.num `_private.LinuxUser.Syscalls.Files.Open 0) "LinuxUser"
      let n := ["Syscalls", "Files", "Open", "Choice", suffix].foldl Lean.Name.str n
      Lean.Elab.Tactic.evalTactic (← `(tactic| try unfold $(Lean.mkIdent n)))
  split
  · rename_i h; rw [hprep] at h; cases h
  · rename_i h; rw [hprep] at h; cases h
  · rename_i h; rw [hprep] at h; cases h
  · rename_i path copied
    have e : path = P := by rw [hprep] at copied; cases copied; rfl
    subst e
    simp only [readAnswer, peekAnswer?, StateT.run, Bind.bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, set, StateT.set, MonadStateOf.set, Pure.pure, StateT.pure, Except.pure, Except.bind,
      dite_eq_left_of_eq_true (eq_true hlow), List.head?]
    conv => lhs; arg 0; whnf
    dsimp only
    rw [lookup_rec_transport hlook]
    dsimp only
    rw [if_neg (by simp [hinterp])]
    repeat' split
    all_goals first | (exfalso; simp_all; done) | skip
    rename_i opened openedKernel heq
    have e := hopen.symm.trans heq
    cases e
    rw (occs := .pos [1]) [hopen]
    rfl

/-- Feed `[.value 3]` to `Open.execute` when `RLIMIT_NOFILE = 5` and fd 3 is
    the lowest available descriptor; produces the successful `openedExisting`
    outcome with return value `3`. -/
private theorem open_value3_ok {k : KernelData} {a : RawArguments} {file : FileId}
    (ready : OpenLookup.Ready k a) (rel : OpenLookup.Release k a file)
    (avail : OpenLookup.Available k 3) (ok : NoKvm k)
    {proc : LinuxUser.Process} (hproc : k.currentProcess? = some proc)
    (hlim5 : (Open.nofileLimit proc).toOption = some 5) :
    ∃ dst, OpenLookup.Reply k file 3 dst ∧
      Syscalls.execute k Open.number a [.value 3] profileCpu = .ok ⟨.returns 3, dst, []⟩ ∧
      ∃ r : Open.Resources, k.currentFileTable? = some r.fileTable ∧
        dst = k.installOpenFile r.fileTableId 3 (OpenLookup.releaseFile file) false := by
  obtain ⟨t, p, lim, sp, tab, ctx, ht, hp, hl, hsp, htab, hctx, acc, gap⟩ := ready
  cases Option.some.inj (hp.symm.trans hproc)
  cases Option.some.inj (hl.symm.trans hlim5)
  let r : Open.Resources := ⟨sp, tab, ctx, t.credentials, t.fileTable, 5, k.descriptorCeilingNat⟩
  let args := Open.Arguments.decode a
  obtain ⟨f⟩ := rel t proc 5 sp tab ctx ht hp hl hsp htab hctx
  have hlow3 : FileTable.LowestFree tab 5 0 3 := by
    obtain ⟨hfree, hocc⟩ := avail tab htab
    unfold FileTable.LowestFree FileTable.lowestFree
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    rw [hr3, hfree]
    simp only [List.all_cons, List.all_nil, Option.isSome_none, Option.isNone_none, Bool.or_false, Bool.not_false,
      hocc 0 (by decide), hocc 1 (by decide), hocc 2 (by decide), Bool.true_or, Bool.or_true,
      Bool.and_true]
    decide
  have hdetNone : Open.afterLookupDeterministicError args.toRequest f.inode
      (k.fileSystem.isDeviceNode file) (k.fileInUseForExec file) = none := by
    unfold Open.afterLookupDeterministicError Open.Request.writes
    rw [f.ordinary, f.noTruncate]
    cases f.inode.appendOnly <;> cases k.fileInUseForExec file <;> decide
  let res : DescriptorReservation r.fileTable r.descriptorLimit 0 := ⟨3, hlow3⟩
  let ch : Open.Choice k r args.toRequest :=
    .openedExisting res f.path f.prepared file f.inode f.lookup hdetNone (.file file) k f.opened
  have hread : (Open.Choice.read k r args.toRequest).run ⟨k, [.value 3], [], some [], profileCpu⟩ =
      .ok (ch, ⟨k, [], [], some [], profileCpu⟩) :=
    open_choice_existing k r args.toRequest f.path file f.inode (.file file) k 3
      f.prepared f.lookup hdetNone f.opened (gap.2.2.2.2 file) hlow3
  have hrun := Musl.acceptedChoice args _ _ _ _ _ _ ht hp hl hsp htab hctx acc [.value 3] [] r ch rfl hread
  have hgrown := growingStacks_run_ok _ ⟨k, [.value 3], [], none, profileCpu⟩ _ _ hrun
  let eff := Open.effect k r args.toRequest ch
  have hchosen : OpenLookup.Result k r file eff.value eff.kernel := OpenLookup.effect f ch
  have hval : eff.value = 3 := by
    change BitVec.ofNat 64 res.descriptor = 3; rfl
  have hkern : eff.kernel = k.installOpenFile r.fileTableId 3 (OpenLookup.releaseFile file) false := by
    change (if args.toRequest.truncates (k.fileSystem.isDeviceNode file) && f.inode.kind == .regular then
      k.truncateFile file 0 r.credentials else k).installOpenFile r.fileTableId 3
      ⟨.file file, 0, Open.openStatus args.toRequest.flags⟩ (args.toRequest.flags &&& OpenFlags.O_CLOEXEC != 0) = _
    rw [f.noTruncate, f.ordinary]; rfl
  have hbody : (Outcome.returns <$> growingStacks (Open.execute args)).run ⟨k, [.value 3], [], none, profileCpu⟩ =
      .ok (.returns eff.value, ⟨eff.kernel, [], [], none, profileCpu⟩) := by
    rw [StateT.run_map, hgrown]; rfl
  have hexec := runOutcome_release_returns _ _ _ _ _ hbody (hchosen.noKvm ok).allKvmReferenced
    (by change eff.kernel.currentTask?.isSome = true; rw [hchosen.task, ht]; rfl)
  rw [hval] at hexec hchosen
  exact ⟨eff.kernel, ⟨t, r, ht, htab, rfl, hchosen⟩, hexec, r, htab, hkern⟩

private theorem stepsN_run_exists {l : Launch} {n : Nat} {u v : Thread KernelData}
    (steps : StepsN image n u v) :
    ∀ {x : LinuxUserProofs.VM.State image}, Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      ∃ y : LinuxUserProofs.VM.State image, Agrees instrs.lifting y ∧ Running y l.tid v ∧ OnlyTask y.machine l.tid := by
  induction steps with
  | zero => intro x ag run only; exact ⟨x, ag, run, only⟩
  | succ first _ ih =>
    intro x ag run only
    obtain ⟨y, _, run', ag'⟩ := instrs.run_step first ag run {}
    have hst := thread_step_store first
    have hs1 := (running_relation ag run).store
    have hs2 := (running_relation ag' run').store
    have onlyY : OnlyTask y.machine l.tid := fun tid tk htk => only tid tk (by rw [hs1, hs2] at hst; rw [hst] at htk; exact htk)
    exact ih ag' run' onlyY

private theorem callSteps_exists_end {l : Launch} {α : Type}
    {obs : KernelState → Decision → List α} {keep : (KernelData → Prop) → Prop}
    {Q : List α → Thread KernelData → Prop} {n : Nat} {acc : List α} {u : Thread KernelData}
    (walk : CallSteps instrs.lifting l.tid obs keep Q n acc u) :
    ∀ {x : LinuxUserProofs.VM.State image}, Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      ∃ y acc' v, Agrees instrs.lifting y ∧ Running y l.tid v ∧ OnlyTask y.machine l.tid ∧ Q acc' v := by
  induction walk with
  | stop h => intro x ag run only; exact ⟨x, _, _, ag, run, only, h⟩
  | step inst _ ih =>
    intro x ag run only
    obtain ⟨y, _, run', ag'⟩ := instrs.run_step inst ag run {}
    have hst := thread_step_store inst
    have hs1 := (running_relation ag run).store
    have hs2 := (running_relation ag' run').store
    have onlyY : OnlyTask y.machine l.tid := fun tid tk htk => only tid tk (by rw [hs1, hs2] at hst; rw [hst] at htk; exact htk)
    exact ih ag' run' onlyY
  | @call m acc th args store f fn site cont st pred hkeep inst sys ready reply _ ih =>
    intro x ag run only
    obtain ⟨y, go, _⟩ := ag.run_call instrs run inst sys {}
    rcases ag.lone_call instrs run only inst sys (.run {}) with rej | ⟨bad, _⟩ |
      ⟨_, y', eqRun, go', ag', only', phase, regs, pend, num, vals⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ |
      ⟨_, bad, _⟩
    · rw [go] at rej; cases rej
    · cases bad
    · cases eqRun
      rw [go'] at go; cases go
      obtain ⟨tk, found, user⟩ := run.user
      have hst := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
      have atCall : CallAt instrs.lifting l.tid args fn f site cont st pred y regs x.machine.external :=
        ⟨ag', pend, num, vals, only', hst ▸ ready, phase⟩
      have rep := reply _ _ _ atCall
      obtain ⟨ans, z, goRep⟩ := rep.some
      rcases rep.every ans with rejRep | ⟨z', v', goRep', runZ, onlyZ, _⟩
      · rw [goRep] at rejRep; cases rejRep
      · rw [goRep'] at goRep; cases goRep
        exact ih _ _ _ ans z v' atCall goRep' runZ (ag'.of_step instrs.runRule goRep') runZ onlyZ
    · cases bad
    · cases bad
    · cases bad
    · cases bad

/-- Constructive existence of `FileMalloc l` together with `FileOrigin` and
    `B16CloseSite l p` from `CutState l .checkpoint` and `Here carry l .checkpoint`,
    using the checkpoint cut and its entry conditions. -/
theorem checkpointFileMallocExists {l : Launch} {ds : List Decision} {H : HeapState}
    (cut : CutState l .checkpoint ds H)
    (here : Here Concrete.carry l .checkpoint (atPrefix l ds)) :
    ∃ p : FileMalloc l, (∃ pages₀, FileOrigin p pages₀) ∧ B16CloseSite l p := by
  let s := atPrefix l ds
  obtain ⟨task, proc, hstaged, _, _⟩ := cut.kernel.staged
  have hcur : s.external.current = some l.tid := here.1.1.current
  have huser : task.phase = .user := by
    obtain ⟨t', ht', hu'⟩ := here.1.1.user
    cases Option.some.inj (ht'.symm.trans hstaged.found)
    exact hu'
  let s5 := stateWithNofile5 s task.process proc
  obtain ⟨kf5, hcurP5⟩ := kernelFacts_withNofile5 cut.kernel hcur hstaged.found hstaged.group
  have slot5 : CheckpointSlot l ds H s5 := checkpointSlot_withNofile5 cut.extra hcur hstaged.found rfl hstaged.group
  have files5 : Concrete.StdioInv l s5 H := stdioInv_withNofile5 cut.files
  have reentry5 : Concrete.Reentry s5 := reentry_of_sameControls cut.reentry cut.reentry.code
  have safe5 : Spec.Llama2c.Safe l.initial s5 l.tid l.ports :=
    ⟨here.1.2.2.completions, here.1.2.2.files, here.1.2.2.opened, here.1.2.2.mapped,
     here.1.2.2.ttys, here.1.2.2.bounded⟩
  have dataRoom5 : DataRoom s5.external H (Budget.need allocationBytes) := by
    have dr := checkpointFopenDataRoom cut.heap cut.extra.noHeapSinceLaunch cut.kernel.dataLimit
    intro p' lim' hp' hlim'
    have heqP : p' = procWithNofile5 proc := Option.some.inj (hp'.symm.trans hcurP5)
    subst heqP
    have hcurP0 : s.external.currentProcess? = some proc := by
      simp only [KernelData.currentProcess?, KernelData.currentTask?, hcur, Option.bind_some]
      change (s.external.task? l.tid).bind (fun t => s.external.process? t.process) = some proc
      rw [hstaged.found, Option.bind_some, hstaged.group]
    exact dr proc lim' hcurP0 ((procWithNofile5_data proc).symm.trans hlim')
  let c := checkpointReaderCall s5
  let a := checkpointFopenContext l H c (reg s5 .rdi)
  have hregs0 := checkpointReaderCall_regs cut
  have hregs5 := checkpointReaderCall_regs_any s5
  have hPreFopen : (Fopen.timerSpec l.tid).pre a (fopenArgs c.args) (entryStore c) :=
    checkpointFopenTimerPreAt_of_parts slot5 files5 kf5 dataRoom5 hcur c
      hregs5.1 hregs5.2.1 hregs5.2.2.1 hregs0.2.2.2.2.2.2.2.1 hregs0.2.2.2.2.2.2.2.2
  have hReady : Fopen.TimerReady a := hPreFopen.2.2
  -- Launch VM at `s5` in `read_checkpoint` block 0
  obtain ⟨_, _, hfunc, _, hlb⟩ := Cut.linkedBlock .checkpoint
  obtain ⟨entry, hfound, _⟩ := Image.func_eq_some hfunc
  have hblk : image.blockAddr "read_checkpoint" 0 = some s5.RIP := by
    change image.blockAddr "read_checkpoint" 0 = some Cut.checkpoint.pc at hlb
    rw [hlb]; exact congrArg some here.1.1.rip.symm
  have hent0 : Thread.enter image "read_checkpoint" 0 c.args s5.external [] =
      some (block 0 (Fn.read_checkpoint.b0 place_read_checkpoint) c.args c.mem []) := by
    rw [Thread.enter_of_func Llama2c.ReadCheckpoint.lookup]; rfl
  obtain ⟨hag0, hrun0⟩ := reentry5.enterAt instrs rfl hcur hstaged.found huser hblk
    ⟨entry, hfound, stackOk_nil _⟩ (fun _ h => nomatch h) hent0
  have honly0 : OnlyTask (launchThread image s5 l.tid
      (block 0 (Fn.read_checkpoint.b0 place_read_checkpoint) c.args c.mem [])).machine l.tid := by
    intro tid' tk' htk'
    have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr htk'
    change (tid', tk') ∈ (atPrefix l ds).external.tasks.toList at hm
    rw [hstaged.alone, List.mem_singleton] at hm
    exact congrArg Prod.fst hm
  -- Step block 0 into `fopen`
  obtain ⟨tFopen, n0, _, hentFopen, hsteps0⟩ := checkpointPrologueSteps slot5 []
  obtain ⟨xFopen, hagF, hrunF, honlyF⟩ := stepsN_run_exists hsteps0 hag0 hrun0 honly0
  -- Step `fopen` prologue to `block 4` (`open` syscall)
  obtain ⟨tF0, w, raw, hentF0, ⟨_, _, hpathF⟩, hsysF, hreqF, hdfF⟩ := Fopen.request hReady.layout (frames 1 0x401f8c [])
  cases Option.some.inj (hentFopen.symm.trans hentF0)
  obtain ⟨xB4, hagB4, hrunB4, honlyB4⟩ := stepsN_run_exists hpathF hagF hrunF honlyF
  -- Issue the `open` syscall at `block 4`
  have hcallB4 : (Fopen.block 4 Fn.fopen.b4 w (Fopen.input a.caller) (frames 1 0x401f8c [])).step image =
      .kernel raw (Fopen.input a.caller) (.block "fopen" 4 5 (frames 1 0x401f8c [])) := hsysF
  obtain ⟨_, goSys, _⟩ := hagB4.run_call instrs hrunB4 hcallB4 Fopen.openSite {}
  rcases hagB4.lone_call instrs hrunB4 honlyB4 hcallB4 Fopen.openSite (.run {}) with rej | ⟨bad, _⟩ |
    ⟨_, xPend, eqR, goPend, hagPend, honlyPend, hphase, regsPend, hpend, hnumPend, hvalsPend⟩ |
    ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
  · rw [goSys] at rej; cases rej
  · cases bad
  · cases eqR
    have hmemB4 : xB4.machine.external = Fopen.input a.caller := (running_relation hagB4 hrunB4).store.symm
    rw [hmemB4] at hphase
    -- Prove `OpenLookup.Ready` & `Release` at `xPend` and feed `[.value 3]`
    have hheldIn := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    obtain ⟨bIn, hstoredIn⟩ := hheldIn.eq
    have hinit : Fopen.input a.caller = { a.caller.mem with backing := bIn } := hstoredIn
    have hbefore : (Fopen.input a.caller).current = some l.tid := hphase.current.symm.trans hpend.current
    obtain ⟨env0⟩ := hReady.resources
    obtain ⟨roomP⟩ := Fopen.kernelPhase env0 hphase hbefore
    have hfsP : xPend.machine.external.fileSystem = a.caller.mem.fileSystem := by
      have same := congrArg KernelData.fileSystem hphase.eq_tasks
      rw [same, hinit]
    have hquietIn : Musl.CallsReady (Fopen.input a.caller) := by
      rw [hinit]; exact ⟨hReady.quiet.quiet, ⟨hReady.quiet.kvm.files, hReady.quiet.kvm.vms⟩, hReady.quiet.noHandler⟩
    have hkernP := Musl.CallsReady.phase hphase hquietIn
    obtain ⟨hliveP, hflagP⟩ := Fopen.capture hreqF hnumPend hvalsPend
    obtain ⟨hreadyP, hrelP⟩ := hReady.lookup _ _ hfsP hliveP roomP
    have hcurPPend : xPend.machine.external.currentProcess? = some (procWithNofile5 proc) := by
      have h1 := (Llama2c.Calls.phaseSame hphase hbefore).2.2
      have h2 : (Fopen.input a.caller).currentProcess? = a.caller.mem.currentProcess? := by
        rw [hinit]; rfl
      have h3 : a.caller.mem.currentProcess? = s5.external.currentProcess? := by
        obtain ⟨_, eqE⟩ := (entryFrame c).eq
        change (entryStore c).currentProcess? = _
        rw [eqE]; rfl
      exact h1.trans (h2.trans (h3.trans hcurP5))
    obtain ⟨dst3, hrep3, hexec3, _⟩ := open_value3_ok hreadyP hrelP roomP.available roomP.noKvm hcurPPend (procWithNofile5_nofile proc)
    have hconv3 : OpenEntry.Returned xPend.machine.external a.token a.checkpoint a.tokenizer 3 dst3 :=
      OpenLookup.descriptors hrep3 roomP.available
    have hallP := OpenLookup.every hreadyP hrelP roomP.noKvm
    have hsomeP := OpenLookup.someReply hreadyP hrelP roomP.noKvm profileCpu
    have hnumEq : callNumber regsPend = Files.Open.number := hliveP.number
    obtain ⟨_, hreplies⟩ := Fopen.everyOfReplies hagPend hpend honlyPend
      (fun answers => by
        rw [hnumEq]
        rcases hallP answers profileCpu with fail | ⟨rv, dst, post, ran⟩
        · exact .inl fail
        · exact .inr ⟨_, _, OpenLookup.descriptors post roomP.available, ran⟩)
      (by obtain ⟨ans, rv, dst, post, ran⟩ := hsomeP
          exact ⟨ans, rv, dst, OpenLookup.descriptors post roomP.available, hnumEq ▸ ran⟩)
      hkernP.quiet (hkernP.noHandler _ _)
    rcases hreplies [.value 3] with rej3 | ⟨rawVal, k3, hreply3, scope3, z3, regs3, hres3⟩
    · -- `hres3` cannot reject since `open_value3_ok` succeeded!
      rcases hallP [.value 3] profileCpu with ⟨err, bad⟩ | ⟨rv, dst, post, ran⟩
      · rw [hexec3] at bad; cases bad
      · have hretP := OpenLookup.descriptors post roomP.available
        have hmem3 := Fopen.memory hretP
        obtain ⟨_, _, _, hresOk⟩ := hpend.reply_memory_ok hagPend hkernP.quiet rfl (hnumEq ▸ ran)
          ⟨hmem3.1, hmem3.2.1, hmem3.2.2.1, CodeKept.of_backing hmem3.2.2.2.1⟩ hmem3.2.2.2.2.1
          (OpenEntry.Returned.noRestart hretP) Fopen.lookup (by rfl) Fopen.openAddr (hkernP.noHandler _ _)
        rw [hresOk.step] at rej3; cases rej3
    -- Unify `rawVal = 3` and extract `TimerReply`, `Saved`, `ReplyMemory`, `DescriptorIs`
    have hraw3 : rawVal = 3 := by
      have hmem3 := Fopen.memory hconv3
      obtain ⟨_, _, regsOut, hresOk⟩ := hpend.reply_memory_ok hagPend hkernP.quiet rfl (hnumEq ▸ hexec3)
        ⟨hmem3.1, hmem3.2.1, hmem3.2.2.1, CodeKept.of_backing hmem3.2.2.2.1⟩ hmem3.2.2.2.2.1
        (OpenEntry.Returned.noRestart hconv3) Fopen.lookup (by rfl) Fopen.openAddr (hkernP.noHandler _ _)
      have hsame := Fopen.resumeValue hresOk hres3 regsOut regs3
      exact hsame.symm
    subst hraw3
    let ev3 : Fopen.Event := (xPend.machine, .reply [.value 3])
    have hrecorded : Fopen.Completed l.tid 2 (word a.caller.args 7) 3 ev3 := by
      have hcpu := OpenLookup.cpu hreadyP hrelP roomP.noKvm [.value 3] {} profileCpu
      have hrec := Fopen.packetRecord hpend hkernP.quiet (hnumEq ▸ hexec3) (hnumEq ▸ (hcpu.trans hexec3))
        hres3.step (by rw [hliveP.number]; exact Fopen.openRecord hliveP hpend roomP [.value 3])
      rw [hliveP.number, hliveP.path] at hrec
      exact hrec
    have htimerRep : Fopen.TimerReply a l.tid ev3 (Fopen.fd a.token) z3.machine.external :=
      ⟨hrecorded, ⟨_, .refl _, hphase⟩, hpend.current, ⟨k3, hreply3, hres3.store⟩⟩
    have hrepMem : Fopen.ReplyMemory a.caller z3.machine.external := by
      have hafter := hres3.store.memory ((Fopen.memory hreply3).1.trans hpend.current)
      have hentered := hphase.memory hbefore
      exact ⟨hafter.1.trans ((Fopen.memory hreply3).2.2.2.2.2.trans hentered.1),
        hafter.2.trans ((Fopen.memory hreply3).2.2.2.1.trans hentered.2)⟩
    have hsaved3 : Fopen.Saved a.caller scope3 := Fopen.savedOnReply hliveP regs3
    have hax3 : word scope3 0 = Fopen.fd a.token := congrArg (Value.get 64) regs3.1
    have hflagOut := regs3.2 22 (by decide) (by decide) (by decide) (by decide)
    have hclear3 : scope3[22].get 1 = 0 := by rw [hflagOut, hflagP, hdfF]; exact hReady.clear
    have hdesc3 : DescriptorIs z3.machine.external a.kind.fd (.file a.inode) := by
      have hkcur := (Fopen.memory hreply3).1.trans hpend.current
      rcases hreply3 with ⟨err, hrawErr, _⟩ | ⟨_, desc3, _, _⟩
      · exact absurd (hrawErr.symm ▸ Musl.errorResult_result err) (by decide : ¬ Musl.ErrorResult (3 : BitVec 64))
      · exact Fopen.phaseDescriptor hres3.store hkcur desc3
    -- Step `fopen` b5 into `__fdopen` b0 and into `malloc` b0
    obtain ⟨hnorm, _, hwrite3, _⟩ := Fopen.geom hReady.layout hReady.errno hsaved3 hrepMem
    obtain ⟨inner, tFd, hentFd, ⟨_, _, hpathFd⟩, hchild, hdirFd⟩ :=
      Fopen.toChild hsaved3 hnorm hax3 hwrite3 (frames 1 0x401f8c [])
    have hclearIn : inner.args[22].get 1 = 0 := hdirFd ▸ hclear3
    obtain ⟨hreadyFd, houterFd⟩ :=
      hReady.allocate l.tid ev3 scope3 z3.machine.external inner htimerRep hsaved3 hrepMem hdesc3 hchild hclearIn
    have hagZ3 : Agrees instrs.lifting z3 := hagPend.of_step instrs.runRule hres3.step
    have honlyZ3 : OnlyTask z3.machine l.tid := hres3.onlyTask (Fopen.memory hreply3).2.1 honlyPend
    obtain ⟨xFd, hagFd, hrunFd, honlyFd⟩ := stepsN_run_exists hpathFd hagZ3 hres3.running honlyZ3
    obtain ⟨tFd0, argsM, uM0, hentFd0, htoAlloc, hpathM0, hliveM⟩ := OpenEntry.calls hreadyFd.entry true []
    obtain ⟨tFd', uM, hentFd', hcalleeM, ⟨_, _, hpathM⟩, hdfM⟩ :=
      Direction.nestedPrefix (f := "__fdopen") (g := "malloc") (by decide) hentFd0 htoAlloc hpathM0
        (Fopen.childFrame :: frames 1 0x401f8c [])
    cases Option.some.inj (hentFd.symm.trans hentFd')
    obtain ⟨xM, hagM, hrunM, honlyM⟩ := stepsN_run_exists hpathM hagFd hrunFd honlyFd
    -- Discharge `(firstFileSpec (FileHeap.rule l.tid)).pre` and execute `malloc` to `CallsEnd`
    have hfirstH : H = firstHeap l := by
      obtain ⟨_, _, hhist⟩ := cut.heap.history
      exact firstHeapOfNoEntry hhist cut.extra.noHeapSinceLaunch
    have hmetas : (a.wrap inner).H.metas = [] := by change H.metas = []; rw [hfirstH]; rfl
    have hsize1264 : (word ((a.wrap inner).heap argsM).call.args 7).toNat = 1264 := by
      change (word argsM 7).toNat = 1264; rw [hliveM.di]; rfl
    have hstoreM : ((a.wrap inner).heap argsM).call.mem = xM.machine.external := by
      have h1 := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr hcalleeM)
      exact h1.symm.trans (running_relation hagM hrunM).store
    have hpreM : (firstFileSpec (FileHeap.rule l.tid)).pre ((a.wrap inner).heap argsM) argsM xM.machine.external := by
      rw [← hstoreM]
      refine ⟨hreadyFd.heap argsM hliveM hdfM, ⟨hsize1264, hmetas⟩, FileHeap.heapRule ?_⟩
      rw [hstoreM]; exact hrunM.current
    obtain ⟨uM', hentM', hgameM⟩ := (firstFile_satisfies (FileHeap.rule l.tid)).budget 0
      ((a.wrap inner).heap argsM) argsM xM.machine.external (Nat.le_refl _) hpreM
      (OpenEntry.calledFrame true :: Fopen.childFrame :: frames 1 0x401f8c [])
    change Thread.enterFn image "malloc" argsM ((a.wrap inner).heap argsM).call.mem _ = some uM at hcalleeM
    rw [hstoreM] at hcalleeM
    cases Option.some.inj (hcalleeM.symm.trans hentM')
    have hsegM := hgameM instrs.knows instrs.lifting l.tid hrunM.current honlyM (KernelState × Decision) recordReply []
    obtain ⟨_, hprogM, _, hinitM⟩ := hsegM
    obtain ⟨yEnd, accEnd, vEnd, _, _, _, hEnd⟩ :=
      callSteps_exists_end (hprogM.callSteps _ [] _ hinitM) hagM hrunM honlyM
    rcases hEnd.returnOrStop with ⟨mid, rs, _, hpostM, _⟩ | ⟨_, _, hstopM, _⟩
    · obtain ⟨htraceM, J, hheapM, hkeptM, hresM⟩ := hpostM
      have hansM : (word mid.values 0 = 0 ∧ J.allocs = (a.wrap inner).H.allocs) ∨
          NewAlloc (a.wrap inner).E mid.store (a.wrap inner).H J (word mid.values 0) 1264 :=
        hresM.imp_right fun ⟨hfresh, _⟩ => hsize1264 ▸ hfresh
      let p : FileMalloc l := {
        a := a
        inner := inner
        e := ev3
        mid := mid
        J := J
        rs := rs
        registers := scope3
        openedStore := z3.machine.external
        args := argsM
        header := rfl
        pc := (checkpointFopenCallerAndStatics_of_parts slot5 files5 dataRoom5 c hregs5.1 hregs5.2.1 hregs0.2.2.2.2.2.2.2.1).2.2.2
        fopen := hReady
        saved := hsaved3
        memory := hrepMem
        opened := htimerRep
        child := hchild
        ready := hreadyFd
        outer := houterFd
        live := hliveM
        df := hdfM
        heap := hheapM
        trace := htraceM
        kept := hkeptM
        answer := hansM
      }
      have hDest5 : Destinations (atFopen c).args (atFopen c).rsp :=
        Destinations.atCheckpoint cut c hregs5.1 hregs5.2.2.2.2.2.2.2 hregs5.2.2.2.2.2.2.1 hregs5.2.2.2.2.2.1
      obtain ⟨pages₀, horigin, hb16⟩ := checkpointFileOriginAndCloseSite_of_parts
        slot5 files5 kf5 reentry5 dataRoom5 safe5 hcur c hregs5.1 hregs5.2.1 hregs0.2.2.1 hregs5.2.2.1 hDest5
        hregs0.2.2.2.2.2.2.2.1 p rfl
      exact ⟨p, ⟨pages₀, horigin⟩, hb16⟩
    · exact hstopM.elim
  · cases bad
  · cases bad
  · cases bad
  · cases bad

end ProvableZdr.Llama2c.Parts.Checkpoint.CheckpointFileMalloc
