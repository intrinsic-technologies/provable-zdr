import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Decode
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadCall

/-! `PhysicalFacts` and `KernelFacts` along the null-read walk.

The instruction, syscall-issue and timer cases follow `FreadCall.lean`. The
reply is the callback's `read`/`readv` of the FILE buffer: a scalar read
writes only the buffer (the direct range is empty), and a vector read of a
NULL destination fails or reads nothing, so it keeps the backing store. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Llama2c.Main.Cleanup ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem kernelFacts_backing {l : Launch} {s z : KernelState} (old : KernelFacts l s)
    (store : z.external = { s.external with backing := z.external.backing })
    (nextPage : z.external.backing.nextPage = s.external.backing.nextPage)
    (apart : Basic.Space.FilesApart z.external) : KernelFacts l z := by
  obtain ⟨b, hb⟩ : ∃ b, z.external = { s.external with backing := b } := ⟨z.external.backing, store⟩
  have hnp : b.nextPage = s.external.backing.nextPage := by
    have : z.external.backing = b := by rw [hb]
    rwa [this] at nextPage
  have sp : Memory.space z.external = Memory.space s.external := by rw [hb]; rfl
  have ks : KernelStore z :=
    ⟨⟨by rw [hb]; exact old.noKvm.files, by rw [hb]; exact old.noKvm.vms⟩,
     fun t a h => old.noHandler t a (by
       obtain ⟨task, proc, sig, ft, fp, rest⟩ := h
       rw [hb] at ft fp; exact ⟨task, proc, sig, ft, fp, rest⟩),
     by rw [hb]; exact old.space,
     by rw [hb]; exact old.process,
     fun p hp => by rw [hb] at hp ⊢; exact hnp ▸ old.allocatedFiles p hp,
     fun a p o hl => by rw [sp] at hl; rw [hb]; exact hnp ▸ old.allocatedMappings a p o hl,
     apart⟩
  refine ⟨ks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold armedCount armedTimers; rw [hb]; exact old.armedBound
  · intro fd f st dl hd ht harmed
    apply old.timers fd f st dl _ ht harmed
    unfold LinuxUserPrelude.descriptorFile? at hd ⊢; rw [hb] at hd; exact hd
  · intro u hu; rw [hb] at hu; exact old.taskProcess u hu
  · unfold CurrentDataLimit; rw [hb]; exact old.dataLimit
  · rw [hb]; exact old.nofileLimit
  · rw [hb]; exact old.fsContext
  · rw [hb]; exact old.fileSystem
  · rw [hb]; exact old.idsMapped
  · intro id; rw [hb]; exact old.socketAbsent id
  · obtain ⟨t, p, one, g, sig⟩ := old.staged
    exact ⟨t, p, ⟨by rw [hb]; exact one.found, by rw [hb]; exact one.group,
      by rw [hb]; exact one.alone, one.robust, one.outsideInit, by rw [hb]; exact one.children,
      one.modeled, one.external, by rw [hb]; exact one.notifying,
      one.zombies.of_processes (by rw [hb])⟩, g, sig⟩
  · rw [sp]; exact old.low
  · intro t task ht; rw [hb] at ht; exact old.quiet t task ht

theorem kernelFacts_phase {l : Launch} {s z : KernelState} (old : KernelFacts l s)
    (cur : s.external.current = some l.tid)
    (ph : PhaseChanged s.external z.external l.tid) : KernelFacts l z := by
  have hmem := ph.memory cur
  have sp : Memory.space z.external = Memory.space s.external := congrArg (·.getD {}) hmem.1
  have hkept := Mallocng.KernelKept.of_phase ph cur
  have hnoKvm := ph.noKvm old.noKvm
  obtain ⟨task, phase, found, _, _, hz⟩ := ph
  have hback : z.external.backing = s.external.backing := by rw [hz]; rfl
  have hfs : z.external.fileSystem = s.external.fileSystem := by rw [hz]; rfl
  have hquiet : Quiet z.external := by
    have hq := old.quiet.setTask l.tid ((old.quiet l.tid task found).withPhase phase)
    rwa [← hz] at hq
  have hnoH : ∀ t a, ¬ HandlerAt z.external t a := fun t a h => old.noHandler t a (by
    obtain ⟨t', p', sig, ft', fp', rest⟩ := h
    by_cases hteq : l.tid = t
    · subst hteq
      rw [hz, task?_setTask, ite_eq_left rfl] at ft'
      cases Option.some.inj ft'
      exact ⟨task, p', sig, found, by rw [hz] at fp'; exact fp', rest⟩
    · rw [hz, task?_setTask, ite_eq_right hteq] at ft'
      exact ⟨t', p', sig, ft', by rw [hz] at fp'; exact fp', rest⟩)
  have hsys : HeapSys z.external :=
    ⟨⟨hquiet.current, hnoKvm, hnoH⟩,
     by obtain ⟨space, hsp, hok⟩ := old.space; exact ⟨space, hmem.1.trans hsp, hok⟩,
     ⟨fun p hp => hback ▸ old.allocatedFiles p (hfs ▸ hp),
      fun a p o hl => hback ▸ old.allocatedMappings a p o (sp ▸ hl)⟩,
     by simpa only [Basic.Space.FilesApart, sp, hfs] using old.filesApart,
     by obtain ⟨proc, hpr⟩ := old.process
        exact ⟨proc, hkept.currentProcess.trans hpr⟩⟩
  exact kernelAfterKept old cur hkept hsys (sp ▸ old.low)



/-- The copy branch of a read reply: the kernel kept every byte but the
    written ranges and no file page, and advanced the file offset. -/
theorem afterCopied {l : Launch} {s : KernelState} {c : Call} {buf : Ptr} {size : Nat}
    {pages : ReadFileVector.Pages} {n : Nat} {mid : KernelData}
    {file : ReadFileVector.File c s.external} {W : List Range}
    (cur : s.external.current = some l.tid)
    (fr : KeptBytes s.external mid W)
    (hfilePages : ∀ pg ∈ s.external.fileSystem.pages, ∀ off < BackingStore.pageSize,
      mid.backing.read pg off = s.external.backing.read pg off)
    (hdata : ReadFile.Data file buf size pages (BitVec.ofNat 64 n)
      (mid.setOpenFileOffset file.file.entry.openFileId file.file.openFile (file.file.openFile.offset + n)))
    (phys : Calls.AllocatorReplies.PhysicalFacts l s) (kern : KernelFacts l s) :
    Calls.AllocatorReplies.PhysicalFacts l { s with external := (mid.setOpenFileOffset file.file.entry.openFileId
        file.file.openFile (file.file.openFile.offset + n)) } ∧
      KernelFacts l { s with external := (mid.setOpenFileOffset file.file.entry.openFileId
        file.file.openFile (file.file.openFile.offset + n)) } := by
  obtain ⟨b, eqMid⟩ := fr.eq
  let outM : KernelData := mid.setOpenFileOffset file.file.entry.openFileId file.file.openFile
      (file.file.openFile.offset + n)
  let sMid : KernelState := { s with external := mid }
  let sOut : KernelState := { s with external := outM }
  have hspMid : Memory.space mid = Memory.space s.external := by rw [eqMid]; rfl
  have hfsMid : mid.fileSystem = s.external.fileSystem := by rw [eqMid]
  have hapMid : Basic.Space.FilesApart mid := by
    simpa only [Basic.Space.FilesApart, hspMid, hfsMid] using phys.apart
  have hallocMid : Basic.Space.Allocated mid :=
    ⟨fun p hp => fr.nextPage ▸ phys.space.allocated.files p (hfsMid ▸ hp),
     fun a p o hl => fr.nextPage ▸ phys.space.allocated.mapped a p o (hspMid ▸ hl)⟩
  have hMidStore : sMid.external = { s.external with backing := sMid.external.backing } := by
    change mid = { s.external with backing := mid.backing }
    have hmb : mid.backing = b := by rw [eqMid]
    rw [hmb]; exact eqMid
  have physMid : Calls.AllocatorReplies.PhysicalFacts l sMid :=
    phys.backing hMidStore ⟨hfsMid, hfilePages⟩ hallocMid hapMid
  have kernMid : KernelFacts l sMid :=
    kernelFacts_backing kern hMidStore fr.nextPage hapMid
  -- Now step from `sMid` to `sOut` via `setOpenFileOffset` on a regular file.
  have houtEq : outM = mid.setOpenFileOffset file.file.entry.openFileId file.file.openFile
      (file.file.openFile.offset + n) := rfl
  have lookupOut (id : OpenFileId) (f' : OpenFile)
      (hf' : outM.openFiles.openFiles.get? id = some f') :
      ∃ f0, mid.openFiles.openFiles.get? id = some f0 ∧ f'.target = f0.target ∧ f'.status = f0.status ∧
        (∀ p, f0.target = .pipe p → f' = f0) ∧
        (∀ st, f0.target = .timerfd st → f' = f0) := by
    rw [houtEq] at hf'
    change (mid.openFiles.openFiles.insert file.file.entry.openFileId
      { file.file.openFile with offset := file.file.openFile.offset + n }).get? id = some f' at hf'
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hf'
    split at hf'
    · rename_i heqid
      have hEqId : file.file.entry.openFileId = id := by simpa using heqid
      subst hEqId
      cases Option.some.inj hf'
      have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
        rw [eqMid]; exact file.file.openFilePresent
      exact ⟨file.file.openFile, hpres, rfl, rfl,
        fun _ hp => (by rw [file.file.targetIsFile] at hp; cases hp),
        fun _ ht => (by rw [file.file.targetIsFile] at ht; cases ht)⟩
    · have hpres : mid.openFiles.openFiles.get? id = some f' := Std.TreeMap.get?_eq_getElem?.symm ▸ hf'
      exact ⟨f', hpres, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have descOut (tid0 : Tid) (fd0 : DescriptorNumber) (f' : OpenFile)
      (hd : descriptorFile? sOut tid0 fd0 = some f') :
      ∃ f0, descriptorFile? sMid tid0 fd0 = some f0 ∧ f'.target = f0.target ∧ f'.status = f0.status ∧
        (∀ p, f0.target = .pipe p → f' = f0) ∧
        (∀ st, f0.target = .timerfd st → f' = f0) := by
    simp only [descriptorFile?, sOut, sMid, houtEq, KernelData.setOpenFileOffset,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
    obtain ⟨task, htask, tbl, htbl, ent, hent, hopen⟩ := hd
    obtain ⟨f0, hget0, rest⟩ := lookupOut ent.openFileId f' hopen
    exact ⟨f0, ⟨task, htask, tbl, htbl, ent, hent, hget0⟩, rest⟩
  have descOutPipe (tid0 : Tid) (fd0 : DescriptorNumber) (p : PipeId) (st : BitVec 32)
      (hd : descriptorFile? sMid tid0 fd0 = some (pipeFile p st)) :
      descriptorFile? sOut tid0 fd0 = some (pipeFile p st) := by
    simp only [descriptorFile?, sOut, sMid, houtEq, KernelData.setOpenFileOffset,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
    obtain ⟨task, htask, tbl, htbl, ent, hent, hopen⟩ := hd
    refine ⟨task, htask, tbl, htbl, ent, hent, ?_⟩
    have hne : file.file.entry.openFileId ≠ ent.openFileId := by
      intro heq
      have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
        rw [eqMid]; exact file.file.openFilePresent
      rw [heq] at hpres
      have := congrArg OpenFile.target (Option.some.inj (hpres.symm.trans hopen))
      rw [file.file.targetIsFile] at this; cases this
    change (mid.openFiles.openFiles.insert file.file.entry.openFileId _).get? ent.openFileId = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
    exact Std.TreeMap.get?_eq_getElem?.symm.trans hopen
  have pipeHasWriterOut (p : PipeId) : outM.pipeHasWriter p = mid.pipeHasWriter p := by
    unfold KernelData.pipeHasWriter
    rw [houtEq]
    have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
      rw [eqMid]; exact file.file.openFilePresent
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Prod.exists]
    constructor
    · rintro ⟨id, f', hmem, hpred⟩
      have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      obtain ⟨f0, hget0, htarg, _, hpipe, _⟩ := lookupOut id f' (Std.TreeMap.get?_eq_getElem?.trans hget)
      refine ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (Std.TreeMap.get?_eq_getElem?.symm.trans hget0), ?_⟩
      cases ht : f0.target with
      | pipe p0 => rw [hpipe p0 ht, ht] at hpred; exact hpred
      | _ => simp [htarg, ht, OpenTarget.testPipe] at hpred
    · rintro ⟨id, f0, hmem, hpred⟩
      have hget0 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      have hne : file.file.entry.openFileId ≠ id := by
        intro heq
        subst heq
        rw [← Std.TreeMap.get?_eq_getElem?, hpres] at hget0
        cases Option.some.inj hget0
        simp [file.file.targetIsFile, OpenTarget.testPipe] at hpred
      have hget' : (mid.openFiles.openFiles.insert file.file.entry.openFileId
          { file.file.openFile with offset := file.file.openFile.offset + n })[id]? = some f0 := by
        rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
        exact hget0
      exact ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget', hpred⟩
  have pipeHasReaderOut (p : PipeId) : outM.pipeHasReader p = mid.pipeHasReader p := by
    unfold KernelData.pipeHasReader
    rw [houtEq]
    have hpres : mid.openFiles.openFiles.get? file.file.entry.openFileId = some file.file.openFile := by
      rw [eqMid]; exact file.file.openFilePresent
    refine congr (congrArg (· || ·) ?_) (by rfl)
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Prod.exists]
    constructor
    · rintro ⟨id, f', hmem, hpred⟩
      have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      obtain ⟨f0, hget0, htarg, _, hpipe, _⟩ := lookupOut id f' (Std.TreeMap.get?_eq_getElem?.trans hget)
      refine ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (Std.TreeMap.get?_eq_getElem?.symm.trans hget0), ?_⟩
      cases ht : f0.target with
      | pipe p0 => rw [hpipe p0 ht, ht] at hpred; exact hpred
      | _ => simp [htarg, ht, OpenTarget.testPipe] at hpred
    · rintro ⟨id, f0, hmem, hpred⟩
      have hget0 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      have hne : file.file.entry.openFileId ≠ id := by
        intro heq
        subst heq
        rw [← Std.TreeMap.get?_eq_getElem?, hpres] at hget0
        cases Option.some.inj hget0
        simp [file.file.targetIsFile, OpenTarget.testPipe] at hpred
      have hget' : (mid.openFiles.openFiles.insert file.file.entry.openFileId
          { file.file.openFile with offset := file.file.openFile.offset + n })[id]? = some f0 := by
        rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using hne)]
        exact hget0
      exact ⟨id, f0, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget', hpred⟩
  have safeOut : Safe l.initial sOut l.tid l.ports := by
    refine ⟨physMid.safe.completions, physMid.safe.files, ?_, physMid.safe.mapped, physMid.safe.ttys, physMid.safe.bounded⟩
    intro fd0 f' hd
    obtain ⟨f0, hd0, htarg, hstat, _, _⟩ := descOut l.tid fd0 f' hd
    simpa only [htarg, hstat] using physMid.safe.opened fd0 f0 hd0
  have pipeOut : PipeFrame l sOut :=
    ⟨descOutPipe _ _ _ _ physMid.pipe.stdin,
     descOutPipe _ _ _ _ physMid.pipe.stdout,
     descOutPipe _ _ _ _ physMid.pipe.stderr,
     physMid.pipe.identities, physMid.pipe.source,
     (pipeHasWriterOut l.ports.source).trans physMid.pipe.closed,
     physMid.pipe.sink,
     (pipeHasReaderOut l.ports.sink).trans physMid.pipe.reader⟩
  have physOut : Calls.AllocatorReplies.PhysicalFacts l sOut :=
    ⟨safeOut, pipeOut,
     ⟨physMid.space.regions, physMid.space.ordered,
      ⟨physMid.space.allocated.files, physMid.space.allocated.mapped⟩⟩,
     physMid.apart⟩
  have armedOut : armedCount outM = armedCount s.external :=
    hdata.armedCount_eq
  have kernOut : KernelFacts l sOut := by
    have ksOut : KernelStore sOut :=
      ⟨data_noKvm hdata kern.noKvm,
       kernMid.noHandler, kernMid.space, kernMid.process,
       kernMid.allocatedFiles, kernMid.allocatedMappings, kernMid.filesApart⟩
    have stagedOut : LaunchState.Staged sOut.external l.tid := by
      obtain ⟨t, p, one, g, sig⟩ := kernMid.staged
      exact ⟨t, p, ⟨one.found, one.group, one.alone, one.robust, one.outsideInit, one.children,
        one.modeled, one.external, one.notifying, one.zombies.of_processes rfl⟩, g, sig⟩
    refine ⟨ksOut, armedOut ▸ kern.armedBound, ?_, kernMid.taskProcess, kernMid.dataLimit,
      kernMid.nofileLimit, kernMid.fsContext, kernMid.fileSystem, kernMid.idsMapped,
      kernMid.socketAbsent,
      stagedOut, kernMid.low, kernMid.quiet⟩
    intro fd0 f' st dl hd ht harmed
    obtain ⟨f0, hd0, htarg, _, _, _⟩ := descOut l.tid fd0 f' hd
    exact kernMid.timers fd0 f0 st dl hd0 (htarg.symm.trans ht) harmed
  have curOut : outM.current = some l.tid := by
    rw [houtEq, KernelData.setOpenFileOffset, eqMid]; exact cur
  exact ⟨physOut, kernOut⟩

/-- The accepted reply of the null read keeps `PhysicalFacts` and `KernelFacts`. -/
theorem nullReplyFacts {l : Launch} {c : Call} {outer : List (Frame KernelData)} {x back : State image}
    {f site cont stack regs answers tb n acc}
    (ag : Agrees instrs.lifting x) (pend : PendingCall x l.tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next back [])
    (run : Running back l.tid tb) (solo : OnlyTask back.machine l.tid)
    (suffix : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps
      (CallsEnd (K := instrs.knows) image NullRead.spec c outer l.tid ReplyHistory []) n
      (acc ++ ReplyHistory x.machine (.reply answers)) tb)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine) :
    Calls.AllocatorReplies.PhysicalFacts l back.machine ∧ KernelFacts l back.machine ∧
      Memory.space back.machine.external = Memory.space x.machine.external := by
  obtain ⟨a, env, _, _, every⟩ := nullReply_kernel ag pend facts go run solo suffix
  obtain ⟨task, e, found, phase, _, _, _⟩ := pend.entry
  obtain ⟨val, dest, execute, kr⟩ := every task e found phase
  have physical := (step_next go).1
  have q := facts.quiet.task pend.current found
  have kept := kr.spaceReturn pend.current env.right.writable
  have hcur : dest.current = x.machine.external.current := kept.current
  have htasks : dest.tasks = x.machine.external.tasks := kept.tasks
  have rawFound : dest.task? l.tid = some task := by
    simpa only [KernelData.task?, htasks] using found
  have noRestart := engine_reply_restart pend.current found phase q.filters execute rfl physical
  have actual := engine_reply_returns x.machine l.tid task task e e answers _ val
    pend.current found phase q.filters execute rfl noRestart (hcur.trans pend.current) rawFound phase
    q.signals q.notify (q.noRseq.of_tasks htasks).areasKept
  rw [physical] at actual
  have machine := (Step.Result.next.inj actual).1
  have extEq : back.machine.external = dest.setTask l.tid { task with phase := .user } := by
    rw [machine]; rfl
  have hph : PhaseChanged dest back.machine.external l.tid :=
    ⟨task, .user, rawFound, by simp [Task.heldWait, phase], rfl, extEq⟩
  have activeZ : UserOrSyscall back.machine l.tid := by
    obtain ⟨t', ft', usr'⟩ := run.user
    exact ⟨t', ft', .inl usr'⟩
  have curD : dest.current = some l.tid := hcur.trans pend.current
  have vecBacking : Llama2c.word a.caller.args 2 ≠ 1 → dest.backing = x.machine.external.backing := by
    intro one
    cases kr.vector one with
    | error _ => rfl
    | eof _ _ _ _ => rfl
  suffices mid : Calls.AllocatorReplies.PhysicalFacts l { x.machine with external := dest } ∧
      KernelFacts l { x.machine with external := dest } ∧
      Memory.space dest = Memory.space x.machine.external by
    have sp : Memory.space back.machine.external = Memory.space dest :=
      congrArg (fun a : Option AddressSpace => a.getD {}) (hph.memory curD).1
    exact ⟨mid.1.phase curD hph activeZ, kernelFacts_phase mid.2.1 curD hph, sp.trans mid.2.2⟩
  have hdata := kr.data
  cases hdata with
  | error _ => exact ⟨phys, kern, rfl⟩
  | copied n mid req avail eof fr direct buffer =>
    have hfilePages : ∀ pg ∈ x.machine.external.fileSystem.pages, ∀ off < BackingStore.pageSize,
        mid.backing.read pg off = x.machine.external.backing.read pg off := by
      by_cases one : Llama2c.word a.caller.args 2 = 1
      · intro pg hpg off hoff
        exact fr.cells pg off hoff fun w hw j hj hloc => by
          simp only [ReadFile.kernelWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp [ReadRequest.directLength, one] at hj
          · exact Mallocng.writable_noFile phys.apart env.right.writable hj hloc hpg
      · intro pg _ off _
        exact congrArg (fun b : BackingStore => b.read pg off) (vecBacking one)
    have done_ := afterCopied pend.current fr hfilePages (.copied n mid req avail eof fr direct buffer) phys kern
    exact ⟨done_.1, done_.2, fr.space⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
