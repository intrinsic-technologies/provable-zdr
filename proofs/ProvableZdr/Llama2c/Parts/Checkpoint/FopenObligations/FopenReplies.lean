import ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Closures
import ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Writes
import ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Observe
import ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.MemStep
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes
import ProvableZdr.Llama2c.Musl.Stdio.FopenVM
import ProvableZdr.Llama2c.Musl.Stdio.OpenChoice
import ProvableZdr.Llama2c.Musl.Stdio.FdopenRetained
import ProvableZdr.Llama2c.Calls.OpenReply
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerDecisions

/-! # Reply preservation, `PipeRow`, `Observed`, and `replyArmed` for `fopen`

Discharges `stepInv`, `pipes`, `observeOther`, and `replyArmed` of
`CallObligations` for `fopen` (`Fopen.timerSpec`).
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenReplies

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory.Regions
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Musl.Stdio.FopenFcloseHandoff
open ProvableZdr.Llama2c.Calls.AllocatorReplies ProvableZdr.Llama2c.Main
open ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
open ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Closures
open ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Writes
open ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.Observe
open ProvableZdr.Llama2c.ReadCheckpoint.FopenFclose.MemStep

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. Common reply helpers -/

private theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht ha _ ih => exact .expire tm hf ht ha (ih h2)

private theorem completedSyscall_extract {tid f site cont stack regs answers call task e}
    {x : VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hcomp : Ladder.completedSyscall Spec.P x.machine answers = some call) :
    call.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
      call.arguments = Engine.syscallArguments e.context := by
  have hfilt := (quiet.task pend.current found).filters
  unfold Ladder.completedSyscall at hcomp
  rw [pend.current] at hcomp
  simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
  cases hexec : Syscalls.execute x.machine.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers with
  | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
  | ok eff =>
    rw [hexec] at hcomp; dsimp only at hcomp
    cases hcs : Engine.completeSyscall Spec.P x.machine tid eff with
    | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
    | next _ _ =>
      rw [hcs] at hcomp; dsimp only at hcomp
      cases hout : eff.outcome <;>
        simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
      all_goals (subst hcomp; exact ⟨rfl, rfl⟩)

private theorem settled_phase {tid f site cont stack regs answers val dst}
    {x z : VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dst, []⟩)
    (hcur : dst.current = x.machine.external.current)
    (htasks : dst.tasks = x.machine.external.tasks) :
    PhaseChanged dst z.machine.external tid := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := pend.entry
  have execute := ran task e found phase
  have q := quiet.task pend.current found
  have physical := (step_next go).1
  have noRestart := engine_reply_restart pend.current found phase q.filters execute rfl physical
  have rawFound : dst.task? tid = some task := by simpa only [KernelData.task?, htasks] using found
  have actual := engine_reply_returns x.machine tid task task e e answers _ val pend.current found phase q.filters
    execute rfl noRestart (hcur.trans pend.current) rawFound phase q.signals q.notify (q.noRseq.of_tasks htasks).areasKept
  rw [physical] at actual
  have machine := Step.Result.next.inj actual |>.1
  exact ⟨task, .user, rawFound, by simp [Task.heldWait, phase], rfl, by rw [machine]; rfl⟩

private theorem facts_of_phase_user {l : Launch} {s z : KernelState}
    (before : Facts l s) (cur : s.external.current = some l.tid)
    (ph : PhaseChanged s.external z.external l.tid)
    (user : ∃ t, z.external.task? l.tid = some t ∧ t.phase = .user) :
    Facts l z := by
  obtain ⟨safe, pipe, kf⟩ := before
  have src := AllocatorReplies.PhysicalFacts.entry safe pipe kf.toKernelStore cur
  obtain ⟨t, ht, hu⟩ := user
  have after_ := src.phase cur ph ⟨t, ht, .inl hu⟩
  exact ⟨after_.safe, after_.pipe, KernelFacts.phase kf cur ph⟩

/-! ## 2. `open` reply step (`Fopen.TimerReply`) -/

private theorem openReady_changeMode {k : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (ready : OpenLookup.Ready k a) : OpenLookup.Ready k a' := by
  obtain ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, acc, gap⟩ := ready
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at acc gap
  refine ⟨task, proc, lim, sp, tbl, ctx, h1_, h2_, h3_, h4_, h5_, h6_, ?_⟩
  change Musl.OpenPathAccess k sp _ ∧ Musl.OpenNoGap k _ _
  rw [qEq']
  exact ⟨acc, gap⟩

private theorem openRelease_changeMode {k : KernelData} {a a' : RawArguments} {file : FileId}
    (h1 : a'.arg1 = a.arg1) (h2 : a.arg2 = Spec.Llama2c.openFlagsRO)
    (h2' : a'.arg2 = Spec.Llama2c.openFlagsRO)
    (rel : OpenLookup.Release k a file) : OpenLookup.Release k a' file := by
  intro task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  obtain ⟨f⟩ := rel task proc lim sp tbl ctx h1_ h2_ h3_ h4_ h5_ h6_
  have qEq : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h2, OpenLookup.readOnlyRequest]
  have qEq' : (Open.Arguments.decode a').toRequest = OpenLookup.readOnlyRequest a.arg1 a'.arg3 := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, h1, h2', OpenLookup.readOnlyRequest]
  rw [qEq] at f
  rw [qEq']
  exact ⟨⟨f.path, f.inode, f.prepared, f.lookup, f.opened, f.ordinary, f.noTruncate⟩⟩

private theorem expiredKernelRoom {a b : KernelData} {ptr : BitVec 64} {token : Bool}
    (h : TimersExpired a b) (room : OpenEntry.KernelRoom a ptr token) :
    Nonempty (OpenEntry.KernelRoom b ptr token) := by
  induction h with
  | refl => exact ⟨room⟩
  | expire tm found target armed rest ih =>
    exact ih { room with noKvm := noKvm_expiredKernel room.noKvm _ _ _ _ }

private theorem armedCount_installOpenFile (k : KernelData) (ft : FileTableId) (fd : DescriptorNumber)
    (inode : FileId) :
    armedCount (k.installOpenFile ft fd (OpenLookup.releaseFile inode) false) = armedCount k := by
  apply Std.TreeMap.Equiv.size_eq
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro q
  change ((k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile inode)).filter
    (fun _ file => isArmed file))[q]? = (armedTimers k)[q]?
  simp only [armedTimers, Std.TreeMap.getElem?_filter', Std.TreeMap.getElem?_insert]
  by_cases eq : k.freshOpenFile = q
  · subst q
    have fresh := OpenLookup.freshDescription k
    rw [Std.TreeMap.get?_eq_getElem?] at fresh
    simp [fresh, OpenLookup.releaseFile, isArmed]
  · have cmp : compare k.freshOpenFile q ≠ .eq := by simpa using eq
    simp [cmp]

private theorem pipeHas_installOpenFile (k : KernelData) (ft : FileTableId) (fd : DescriptorNumber)
    (inode : FileId) (p : PipeId) :
    (k.installOpenFile ft fd (OpenLookup.releaseFile inode) false).pipeHasWriter p = k.pipeHasWriter p ∧
    (k.installOpenFile ft fd (OpenLookup.releaseFile inode) false).pipeHasReader p = k.pipeHasReader p := by
  have helper (acc : OpenFile → Bool) :
      ((k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile inode)).toList.any
        fun x => match x.snd.target.testPipe with
          | .is q => q == p && acc x.snd
          | .isNot => false
          | .unknown => false) =
      (k.openFiles.openFiles.toList.any
        fun x => match x.snd.target.testPipe with
          | .is q => q == p && acc x.snd
          | .isNot => false
          | .unknown => false) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨⟨id, f⟩, hmem, hpred⟩
      have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      rw [Std.TreeMap.getElem?_insert] at hget
      by_cases heq : k.freshOpenFile = id
      · subst id; simp at hget; subst hget
        simp [OpenTarget.testPipe] at hpred
      · have cmp : compare k.freshOpenFile id ≠ .eq := by simpa using heq
        simp only [cmp, ↓reduceIte] at hget
        exact ⟨⟨id, f⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, hpred⟩
    · rintro ⟨⟨id, f⟩, hmem, hpred⟩
      have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hmem
      have hne : k.freshOpenFile ≠ id := by
        intro heq; subst heq
        have fresh := OpenLookup.freshDescription k
        rw [Std.TreeMap.get?_eq_getElem?] at fresh
        rw [fresh] at hget; cases hget
      have cmp : compare k.freshOpenFile id ≠ .eq := by simpa using hne
      have hget' : (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile inode))[id]? = some f := by
        rw [Std.TreeMap.getElem?_insert]; simp [cmp, hget]
      exact ⟨⟨id, f⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hget', hpred⟩
  simp only [KernelData.installOpenFile, KernelData.modifyFileTable,
    KernelData.pipeHasWriter, KernelData.pipeHasReader]
  exact ⟨helper (fun f => decide f.Writable), congrArg (· || _) (helper (fun f => decide f.Readable))⟩

private theorem facts_installOpenFile {l : Launch} {s : KernelState} {task : Task} {tbl : FileTable}
    {fd : Nat} {inode : FileId} {lim : Nat}
    (before : Facts l s) (cur : s.external.current = some l.tid)
    (htask : s.external.task? l.tid = some task)
    (htbl : s.external.fileTable? task.fileTable = some tbl)
    (hfree : FileTable.LowestFree tbl lim 0 fd)
    (hinode : inode = l.ports.model ∨ inode = l.ports.tokenizer) :
    let dst := s.external.installOpenFile task.fileTable fd (OpenLookup.releaseFile inode) false
    Facts l { s with external := dst } ∧ HeapMemStep s.external dst := by
  obtain ⟨safe, pipe, kf⟩ := before
  let dst := s.external.installOpenFile task.fileTable fd (OpenLookup.releaseFile inode) false
  have hfresh : s.external.openFiles.openFiles.get? s.external.freshOpenFile = none :=
    OpenLookup.freshDescription s.external
  have hfdNone : tbl.descriptors.get? fd = none := by
    simp only [FileTable.LowestFree, FileTable.lowestFree, Bool.and_eq_true,
      Option.isNone_iff_eq_none] at hfree
    exact hfree.1.2
  have htblDst : dst.fileTable? task.fileTable =
      some (tbl.insert fd { openFileId := s.external.freshOpenFile, closeOnExec := false }) := by
    have hcurT : s.external.currentTask? = some task := by
      simp [KernelData.currentTask?, cur, htask]
    have hcurF : s.external.currentFileTable? = some tbl := by
      simp [KernelData.currentFileTable?, hcurT, htbl]
    have hinst := OpenLookup.installedTable hcurT hcurF fd inode
    simpa only [dst, KernelData.currentFileTable?, KernelData.currentTask?,
      show (s.external.installOpenFile task.fileTable fd (OpenLookup.releaseFile inode) false).current = some l.tid from cur,
      Option.bind_some,
      show (s.external.installOpenFile task.fileTable fd (OpenLookup.releaseFile inode) false).task? l.tid = some task from htask] using hinst
  have hcurFtDst : dst.currentFileTable? =
      some (tbl.insert fd { openFileId := s.external.freshOpenFile, closeOnExec := false }) := by
    simp only [KernelData.currentFileTable?, KernelData.currentTask?,
      show dst.current = some l.tid from cur, Option.bind_some,
      show dst.task? l.tid = some task from htask, htblDst]
  have hcurFtOld : s.external.currentFileTable? = some tbl := by
    simp only [KernelData.currentFileTable?, KernelData.currentTask?, cur, Option.bind_some, htask, htbl]
  have hdescPreserved {d : DescriptorNumber} {f : OpenFile}
      (hold : descriptorFile? s l.tid d = some f) :
      d ≠ fd ∧
      descriptorFile? { s with external := dst } l.tid d = some f ∧
      descriptionId? { s with external := dst } l.tid d = descriptionId? s l.tid d := by
    have hne : d ≠ fd := by
      intro heq; subst heq
      simp only [descriptorFile?, Bind.bind, Option.bind, htask, htbl, hfdNone] at hold
      cases hold
    have hcmpFd : compare fd d ≠ .eq := by simpa using hne.symm
    have hget : (tbl.insert fd { openFileId := s.external.freshOpenFile, closeOnExec := false }).descriptors.get? d =
        tbl.descriptors.get? d := by
      simp only [FileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        hcmpFd, ↓reduceIte]
    simp only [descriptorFile?, Bind.bind, Option.bind, htask, htbl] at hold
    cases hslot : tbl.descriptors.get? d with
    | none => rw [hslot] at hold; cases hold
    | some e =>
      rw [hslot] at hold
      dsimp only at hold
      have hneId : s.external.freshOpenFile ≠ e.openFileId := by
        intro heq
        rw [← heq, hfresh] at hold; cases hold
      have cmpId : compare s.external.freshOpenFile e.openFileId ≠ .eq := by simpa using hneId
      refine ⟨hne, ?_, ?_⟩
      · simp only [descriptorFile?, Bind.bind, Option.bind,
          show dst.task? l.tid = some task from htask, htblDst, hget, hslot]
        change (s.external.openFiles.openFiles.insert s.external.freshOpenFile (OpenLookup.releaseFile inode)).get? e.openFileId = some f
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        simp only [cmpId, ↓reduceIte]
        simpa [Std.TreeMap.get?_eq_getElem?] using hold
      · simp only [descriptionId?, Bind.bind, Option.bind,
          show dst.task? l.tid = some task from htask, htask, htblDst, htbl, hget]
  have hdescCases {d : DescriptorNumber} {f : OpenFile}
      (hnew : descriptorFile? { s with external := dst } l.tid d = some f) :
      f = OpenLookup.releaseFile inode ∨ descriptorFile? s l.tid d = some f := by
    simp only [descriptorFile?, Bind.bind, Option.bind,
      show dst.task? l.tid = some task from htask, htblDst] at hnew
    by_cases heq : d = fd
    · subst heq
      have hget : (tbl.insert d { openFileId := s.external.freshOpenFile, closeOnExec := false }).descriptors.get? d =
          some { openFileId := s.external.freshOpenFile, closeOnExec := false } := by
        simp [FileTable.insert, Std.TreeMap.get?_eq_getElem?]
      rw [hget] at hnew
      change (s.external.openFiles.openFiles.insert s.external.freshOpenFile (OpenLookup.releaseFile inode)).get? s.external.freshOpenFile = some f at hnew
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hnew; simp at hnew
      exact .inl hnew.symm
    · have hcmpFd : compare fd d ≠ .eq := by simpa using Ne.symm heq
      have hget : (tbl.insert fd { openFileId := s.external.freshOpenFile, closeOnExec := false }).descriptors.get? d =
          tbl.descriptors.get? d := by
        simp only [FileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
          hcmpFd, ↓reduceIte]
      rw [hget] at hnew
      cases hslot : tbl.descriptors.get? d with
      | none => rw [hslot] at hnew; cases hnew
      | some e =>
        rw [hslot] at hnew
        change (s.external.openFiles.openFiles.insert s.external.freshOpenFile (OpenLookup.releaseFile inode)).get? e.openFileId = some f at hnew
        rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hnew
        by_cases hid : s.external.freshOpenFile = e.openFileId
        · rw [← hid] at hnew; simp at hnew; exact .inl hnew.symm
        · have cmpId : compare s.external.freshOpenFile e.openFileId ≠ .eq := by simpa using hid
          simp only [cmpId, ↓reduceIte] at hnew
          refine .inr ?_
          simp only [descriptorFile?, Bind.bind, Option.bind, htask, htbl, hslot]
          simpa [Std.TreeMap.get?_eq_getElem?] using hnew
  have hsafe : Safe l.initial { s with external := dst } l.tid l.ports := by
    refine ⟨safe.completions, safe.files, ?_, safe.mapped, safe.ttys, safe.bounded⟩
    intro d f hf
    rcases hdescCases hf with rfl | hold
    · exact .inr (.inr ⟨hinode.imp (fun h => by simp [h])
        (fun h => by simp [h]), by simp⟩)
    · exact safe.opened d f hold
  have hpipe : PipeFrame l { s with external := dst } := by
    have h0 := hdescPreserved pipe.stdin
    have h1 := hdescPreserved pipe.stdout
    have h2 := hdescPreserved pipe.stderr
    have hpw := pipeHas_installOpenFile s.external task.fileTable fd inode l.ports.source
    have hpr := pipeHas_installOpenFile s.external task.fileTable fd inode l.ports.sink
    refine ⟨h0.2.1, h1.2.1, h2.2.1, ?_, pipe.source, hpw.1.trans pipe.closed, pipe.sink, hpr.2.trans pipe.reader⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h0.2.2.trans (pipe.identities 0 (by decide))
    · exact h1.2.2.trans (pipe.identities 1 (by decide))
    · exact h2.2.2.trans (pipe.identities 2 (by decide))
  have hnoKvm : NoKvm dst := by
    refine ⟨?_, kf.noKvm.vms⟩
    intro id d hd
    change (s.external.openFiles.openFiles.insert s.external.freshOpenFile (OpenLookup.releaseFile inode)).get? id = some d at hd
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hd
    split at hd
    · cases hd; intro o h; simp at h
    · exact kf.noKvm.files id d (by simpa [Std.TreeMap.get?_eq_getElem?] using hd)
  have htimers : ReachableTimersQuiet { s with external := dst } l.tid := by
    intro d f st dl hfd htg
    rcases hdescCases hfd with rfl | hold
    · simp at htg
    · exact kf.timers d f st dl hold htg
  have hstaged : LaunchState.Staged dst l.tid := by
    obtain ⟨t_, p_, one, st_, sig_⟩ := kf.staged
    exact ⟨t_, p_, ⟨one.found, one.group, one.alone, one.robust, one.outsideInit, one.children,
      one.modeled, one.external, one.notifying, one.zombies⟩, st_, sig_⟩
  have hkf : KernelFacts l { s with external := dst } :=
    ⟨⟨hnoKvm, kf.noHandler, kf.space, kf.process, kf.allocatedFiles, kf.allocatedMappings, kf.filesApart⟩,
      by rw [armedCount_installOpenFile]; exact kf.armedBound,
      htimers, kf.taskProcess, kf.dataLimit, kf.nofileLimit, kf.fsContext, kf.fileSystem,
      kf.idsMapped, kf.socketAbsent, hstaged, kf.low, kf.quiet⟩
  exact ⟨⟨hsafe, hpipe, hkf⟩, HeapMemStep.of_space_eq rfl (Nat.le_refl _)⟩

theorem openReply_facts {l : Launch} {a : Fopen.Context} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y z : VM.State image}
    {answers : List Syscalls.Answer} {raw : BitVec 64} {m : KernelData} {u : Thread KernelData}
    (readyA : Fopen.TimerReady a)
    (hinode : a.inode = l.ports.model ∨ a.inode = l.ports.tokenizer)
    (pend : PendingCall y l.tid f site cont stack regs)
    (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (runZ : Running z l.tid u)
    (reply : Fopen.TimerReply a l.tid (y.machine, .reply answers) raw m) :
    Facts l z.machine ∧ HeapMemStep y.machine.external z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, hok, hnum2, harg1, _⟩ := reply.completed
  cases heqAns
  obtain ⟨_, _, vReq, _, _, _, reqV⟩ := OpenEntry.request readyA.layout []
  obtain ⟨start, expired, phBefore⟩ := reply.before
  obtain ⟨env⟩ := readyA.resources
  obtain ⟨rmExp⟩ := expiredKernelRoom expired env
  obtain ⟨rmX⟩ := Fopen.kernelPhase rmExp phBefore (phBefore.current.symm.trans reply.current)
  have fsX : y.machine.external.fileSystem = a.caller.mem.fileSystem := by
    obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
    have pfs : y.machine.external.fileSystem = start.fileSystem := by
      simpa using congrArg KernelData.fileSystem phBefore.eq_tasks
    rw [pfs, (expiredFileFrame expired).1]
    change (StackWords.save _ _ _).fileSystem = _
    rw [eqIn]
  obtain ⟨rV, relV⟩ := readyA.lookup y.machine.external vReq fsX reqV rmX
  have hflags : call.arguments.arg2 = Spec.Llama2c.openFlagsRO := by
    have ha := hok.2.1
    rw [hnum2] at ha
    simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open] using ha
  have h1Eq : call.arguments.arg1 = (callArguments vReq).arg1 := harg1.trans reqV.path.symm
  have readyCall := openReady_changeMode h1Eq reqV.flags hflags rV
  have relCall := openRelease_changeMode h1Eq reqV.flags hflags relV
  have quietY : CurrentQuiet y.machine.external := facts.2.2.quiet.current
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend quietY found0 phase0 hcomp
  have hOpenNum : (e0.context.get .rax &&& 0xffffffff) = Open.number := by
    apply BitVec.eq_of_toNat_eq; simpa [Open.number] using hnum.symm.trans hnum2
  rcases OpenLookup.every readyCall relCall facts.2.2.noKvm answers profileCpu with
    ⟨err, bad⟩ | ⟨val', dst', rep, ran'⟩
  · have hrej := pend.reply_input (K := instrs.knows) quietY
      (by rw [← hnum0, hOpenNum, ← hargs0, ← hargs]; exact bad)
    rw [go] at hrej; contradiction
  · obtain ⟨taskR, rRes, hcurT, hftT, hftId, hres⟩ := rep
    have hranAll : ∀ t e, y.machine.external.task? l.tid = some t → t.phase = .syscall e →
        Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val', dst', []⟩ := by
      intro t e ht hp
      obtain rfl := Option.some.inj (ht.symm.trans found0)
      cases hp.symm.trans phase0
      rw [hOpenNum, ← hargs]; exact ran'
    rcases hres with ⟨_, _, rfl⟩ | ⟨fd', hlow, rfl, rfl⟩
    · have ph := settled_phase pend quietY go hranAll rfl rfl
      exact ⟨facts_of_phase_user facts pend.current ph runZ.user, HeapMemStep.of_phase pend.current ph⟩
    · have htaskEq : taskR = task0 := by
        have h1 : y.machine.external.currentTask? = some task0 := by
          simp [KernelData.currentTask?, pend.current, found0]
        exact Option.some.inj (hcurT.symm.trans h1)
      subst taskR
      have htbl0 : y.machine.external.fileTable? task0.fileTable = some rRes.fileTable := by
        simpa [KernelData.currentFileTable?, KernelData.currentTask?, pend.current, found0] using hftT
      have ⟨hmidFacts, hmidMs⟩ := facts_installOpenFile facts pend.current found0 htbl0 hlow hinode
      have ph := settled_phase pend quietY go hranAll rfl rfl
      have hcurMid : (y.machine.external.installOpenFile task0.fileTable fd' (OpenLookup.releaseFile a.inode) false).current = some l.tid :=
        pend.current
      rw [hftId] at ph
      exact ⟨facts_of_phase_user hmidFacts hcurMid ph runZ.user,
        hmidMs.trans (HeapMemStep.of_phase hcurMid ph)⟩

/-! ## 3. `close` reply step (`Fopen.TimerClosed`) -/

private theorem closeOutcome_changeArgs {k dst : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (eff : CloseOutcome k a 0 dst) :
    CloseOutcome k a' 0 dst := by
  generalize hval : (0 : BitVec 64) = val at eff
  cases eff with
  | badf => contradiction
  | @closed task table entry htask htable hslot hfile hgap =>
    rw [← h1] at hslot hgap ⊢
    exact .closed htask htable hslot hfile hgap

private theorem closeRawFields {k dst args inode} (out : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (file : DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode)) :
    dst.sockets = k.sockets ∧ dst.notifyingChild = k.notifyingChild ∧
    dst.fsContexts = k.fsContexts ∧ dst.hostFacts = k.hostFacts ∧ dst.ttys = k.ttys := by
  obtain ⟨table, slot, f, selected, descriptor, opened, target⟩ := file
  cases out with
  | @closed task tab e taskAt tabAt atFd _ _ =>
    obtain rfl := Option.some.inj (tabAt.symm.trans selected)
    obtain rfl := Option.some.inj (atFd.symm.trans descriptor)
    let mid := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm mid := ⟨nk.files, nk.vms⟩
    have seen : mid.openFiles.openFiles.get? e.openFileId = some f := opened
    by_cases held : mid.openFileHeld e.openFileId = true
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held, ite_true]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held]
      change (releasedFileResources mid e.openFileId).sockets = _ ∧ _
      simp only [releasedFileResources, releaseDriver_noKvm safe e.openFileId, seen, target, OpenTarget.testPipe]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Preserve `Facts` across raw `CloseOutcome` on a regular-file fd `≥ 3`. -/
private theorem facts_closeOutcome {l : Launch} {s : KernelState} {args : RawArguments} {dst : KernelData}
    {inode : FileId}
    (before : Facts l s) (cur : s.external.current = some l.tid)
    (hge3 : 3 ≤ (args.arg1.setWidth 32).toNat)
    (file : DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file inode))
    (out : CloseOutcome s.external args 0 dst) :
    Facts l { s with external := dst } ∧ HeapMemStep s.external dst := by
  obtain ⟨safe, pipe, kf⟩ := before
  have nk := kf.noKvm
  obtain ⟨hcur, htasks, hspaces, hbacking⟩ := out.kept nk
  obtain ⟨hsocks, hnotify, hfsCtx, hhost, httys⟩ := closeRawFields out nk file
  obtain ⟨hprocs, hfs, _⟩ := close_outcome_resources nk out
  have hdesc := Cleanup.Close.descriptions nk file out
  have hselTask : dst.currentTask? = s.external.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [hcur, htasks]
  have hlookup : dst.task? = s.external.task? := by
    funext id; unfold KernelData.task?; rw [htasks]
  have hprocEq : dst.currentProcess? = s.external.currentProcess? := by
    simp only [KernelData.currentProcess?, hselTask, KernelData.process?, hprocs]
  have hmem : SameMem s.external dst := ⟨by
    unfold KernelData.currentSpace? KernelData.space?; rw [hselTask, hspaces], hbacking, hfs⟩
  have hnkDst : NoKvm dst := by
    generalize hv : (0 : BitVec 64) = val at out
    cases out with
    | badf => contradiction
    | @closed t_ tbl_ ent_ _ _ _ _ _ => exact (closeKernel_releaseKept nk t_ _ ent_.openFileId).noKvm
  have hready : Musl.CallsReady dst := by
    refine ⟨?_, hnkDst, fun t a h => kf.noHandler t a ((HandlerAt.congr (by rw [hlookup]) hprocs).mp h)⟩
    intro task htask
    rw [hselTask] at htask
    obtain ⟨tq, nr⟩ := kf.quiet.current task htask
    exact ⟨tq, nr.of_tasks htasks⟩
  have hsys0 : HeapSys s.external :=
    ⟨⟨kf.quiet.current, kf.noKvm, kf.noHandler⟩, kf.space, ⟨kf.allocatedFiles, kf.allocatedMappings⟩,
      kf.filesApart, kf.process⟩
  have hsys := hmem.heapSys hsys0 hready hprocEq
  have hquiet : Quiet dst := kf.quiet.of_tasks htasks
  have hfsCtxEq : dst.currentFsContext? = s.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?; rw [hselTask, hfsCtx]
  have htableErased : dst.currentFileTable? = s.external.currentFileTable?.map (·.erase (args.arg1.setWidth 32).toNat) :=
    Musl.Stdio.Close.erased (Musl.Stdio.Close.readyOfFile file nk) out
  obtain ⟨table0, slot0, f0, hcurFt0, _, _, _⟩ := file
  obtain ⟨task0, htask0⟩ : ∃ task0, s.external.task? l.tid = some task0 := by
    obtain ⟨t, _, one, _, _⟩ := kf.staged; exact ⟨t, one.found⟩
  have hcurTask0 : s.external.currentTask? = some task0 := by
    simp [KernelData.currentTask?, cur, htask0]
  have hft0 : s.external.fileTable? task0.fileTable = some table0 := by
    simpa [KernelData.currentFileTable?, hcurTask0] using hcurFt0
  have htaskDst : dst.task? l.tid = some task0 := by
    unfold KernelData.task?; rwa [htasks]
  have hftDst : dst.fileTable? task0.fileTable = some (table0.erase (args.arg1.setWidth 32).toNat) := by
    have h1 : dst.currentFileTable? = some (table0.erase (args.arg1.setWidth 32).toNat) := by
      rw [htableErased, hcurFt0]; rfl
    simpa [KernelData.currentFileTable?, KernelData.currentTask?, hcur, cur, htaskDst] using h1
  have hfdLt3 {d : DescriptorNumber} (hlt : d < 3) {p : PipeId} {f : OpenFile}
      (hold : descriptorFile? s l.tid d = some f) (hp : f.target = .pipe p) :
      descriptorFile? { s with external := dst } l.tid d = some f ∧
      descriptionId? { s with external := dst } l.tid d = descriptionId? s l.tid d ∧
      dst.pipe? p = s.external.pipe? p := by
    have hne : d ≠ (args.arg1.setWidth 32).toNat := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hge3)
    have hcmp : compare (args.arg1.setWidth 32).toNat d ≠ .eq := by simpa using hne.symm
    have herase : (table0.erase (args.arg1.setWidth 32).toNat).descriptors.get? d = table0.descriptors.get? d := by
      simp only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
        hcmp, ↓reduceIte]
    simp only [descriptorFile?, Bind.bind, Option.bind, htask0, hft0] at hold
    cases hslot : table0.descriptors.get? d with
    | none => rw [hslot] at hold; cases hold
    | some e =>
      rw [hslot] at hold
      have hop : s.external.openFiles.openFiles.get? e.openFileId = some f := hold
      refine ⟨?_, ?_, hdesc.queue e.openFileId f p hop hp⟩
      · simp only [descriptorFile?, Bind.bind, Option.bind, htaskDst, hftDst, herase, hslot]
        exact hdesc.pipe e.openFileId f p hop hp
      · simp only [descriptionId?, Bind.bind, Option.bind, htaskDst, htask0, hftDst, hft0, herase]
  have h0 := hfdLt3 (by decide) pipe.stdin rfl
  have h1 := hfdLt3 (by decide) pipe.stdout rfl
  have h2 := hfdLt3 (by decide) pipe.stderr rfl
  have hpipe : PipeFrame l { s with external := dst } := by
    refine ⟨h0.1, h1.1, h2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact h0.2.1.trans (pipe.identities 0 (by decide))
      · exact h1.2.1.trans (pipe.identities 1 (by decide))
      · exact h2.2.1.trans (pipe.identities 2 (by decide))
    · rw [h0.2.2]; exact pipe.source
    · rw [hdesc.writer]; exact pipe.closed
    · rw [h1.2.2]; exact pipe.sink
    · rw [hdesc.reader]; exact pipe.reader
  have hsafe : Safe l.initial { s with external := dst } l.tid l.ports := by
    refine ⟨?_, ⟨hfs.trans safe.files.1, fun p hp off hoff => by rw [hbacking]; exact safe.files.2 p hp off hoff⟩,
      ?_, ?_, ?_, ?_⟩
    · intro tid' u hu
      have hu' : s.external.task? tid' = some u := by unfold KernelData.task? at hu ⊢; rwa [htasks] at hu
      exact safe.completions tid' u hu'
    · intro d g hg
      simp only [descriptorFile?, Bind.bind, Option.bind, htaskDst, hftDst] at hg
      by_cases heq : d = (args.arg1.setWidth 32).toNat
      · have hnone : (table0.erase (args.arg1.setWidth 32).toNat).descriptors.get? d = none := by
          rw [heq]; simp [FileTable.erase, Std.TreeMap.get?_eq_getElem?]
        rw [hnone] at hg; cases hg
      · have hcmp : compare (args.arg1.setWidth 32).toNat d ≠ .eq := by simpa using Ne.symm heq
        have herase : (table0.erase (args.arg1.setWidth 32).toNat).descriptors.get? d = table0.descriptors.get? d := by
          simp only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
            hcmp, ↓reduceIte]
        rw [herase] at hg
        cases hslot : table0.descriptors.get? d with
        | none => rw [hslot] at hg; cases hg
        | some e =>
          rw [hslot] at hg
          have hg' : dst.openFiles.openFiles.get? e.openFileId = some g := hg
          obtain ⟨f, hfOld, hkeep⟩ := hdesc.before e.openFileId g hg'
          have hdescOld : descriptorFile? s l.tid d = some f := by
            simp only [descriptorFile?, Bind.bind, Option.bind, htask0, hft0, hslot]
            exact hfOld
          have hold := safe.opened d f hdescOld
          have hstatic : (∃ p, f.target = .pipe p) ∨ (∃ i, f.target = .file i) := by
            rcases hold with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hf1 | hf2, _⟩
            · exact .inl ⟨_, hp⟩
            · exact .inl ⟨_, hp⟩
            · exact .inr ⟨_, hf1⟩
            · exact .inr ⟨_, hf2⟩
          rw [hkeep hstatic]; exact hold
    · intro t sp ht hsp
      have ht' : s.external.task? l.tid = some t := by unfold KernelData.task? at ht ⊢; rwa [htasks] at ht
      have hsp' : s.external.space? t.space = some sp := by unfold KernelData.space? at hsp ⊢; rwa [hspaces] at hsp
      exact safe.mapped t sp ht' hsp'
    · intro t; unfold ttyWritten KernelData.tty?; rw [httys]; exact safe.ttys t
    · unfold pipeBytes; rw [h1.2.2]; exact safe.bounded
  have htimers : ReachableTimersQuiet { s with external := dst } l.tid := by
    intro d g st dl hg htg
    rcases hsafe.opened d g hg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h | h, _⟩ <;> rw [htg] at h <;> cases h
  have hkf : KernelFacts l { s with external := dst } := by
    refine ⟨⟨hsys.ready.kvm, hsys.ready.noHandler, hsys.space, hsys.process,
        hsys.allocated.1, hsys.allocated.2, hsys.files⟩,
      Nat.le_trans (CloseOutcome.armedCount nk out) kf.armedBound,
      htimers, ?_, kf.dataLimit.of_currentProcess hprocEq, ?_, ?_, hfs.trans kf.fileSystem,
      ?_, ?_, ?_, ?_, hquiet⟩
    · intro task hit; apply kf.taskProcess task; unfold KernelData.task? at hit ⊢; rwa [htasks] at hit
    · change ∃ group limit, dst.currentProcess? = some group ∧ _; rw [hprocEq]; exact kf.nofileLimit
    · change ∃ ctx, dst.currentFsContext? = some ctx; rw [hfsCtxEq]; exact kf.fsContext
    · change dst.hostFacts.fileIdentitiesMapped = _; rw [hhost]; exact kf.idsMapped
    · intro id; change dst.socket? id = none; unfold KernelData.socket?; rw [hsocks]; exact kf.socketAbsent id
    · obtain ⟨task, group, one, status, signal⟩ := kf.staged
      refine ⟨task, group, ⟨?_, ?_, ?_, one.robust, one.outsideInit, ?_, one.modeled, one.external,
        hnotify.trans one.notifying, one.zombies.of_processes hprocs⟩, status, signal⟩
      · change dst.tasks.get? l.tid = _; rw [htasks]; exact one.found
      · change dst.processes.get? task.process = _; rw [hprocs]; exact one.group
      · change dst.tasks.toList = _; rw [htasks]; exact one.alone
      · unfold KernelData.childrenOf; rw [hprocs]; exact one.children
    · change LaunchState.LowPages (Memory.space dst); rw [hmem.mspace]; exact kf.low
  exact ⟨⟨hsafe, hpipe, hkf⟩, HeapMemStep.of_space_eq hmem.mspace (by rw [hbacking]; exact Nat.le_refl _)⟩

theorem closeReply_facts {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y z : VM.State image}
    {answers : List Syscalls.Answer} {arg0 : RawArguments} {k0 : KernelData}
    {inode : FileId} {u : Thread KernelData}
    (pend : PendingCall y l.tid f site cont stack regs)
    (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (runZ : Running z l.tid u)
    (comp : CallRecord.Completed l.tid 3 arg0.arg1 0 (y.machine, .reply answers))
    (hge3 : 3 ≤ (arg0.arg1.setWidth 32).toNat)
    (file : DescriptorIs y.machine.external (arg0.arg1.setWidth 32).toNat (.file inode))
    (eff0 : CloseOutcome y.machine.external arg0 0 k0) :
    Facts l z.machine ∧ HeapMemStep y.machine.external z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  have quietY : CurrentQuiet y.machine.external := facts.2.2.quiet.current
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend quietY found0 phase0 hcomp
  have hCloseNum : (e0.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq; simpa [Close.number] using hnum.symm.trans hnum3
  have harg1Eq : (Engine.syscallArguments e0.context).arg1 = arg0.arg1 :=
    (congrArg RawArguments.arg1 hargs).symm.trans harg1
  have effCall : CloseOutcome y.machine.external (Engine.syscallArguments e0.context) 0 k0 :=
    closeOutcome_changeArgs harg1Eq eff0
  have hpkt := Close.packet effCall facts.2.2.noKvm answers profileCpu
  have hrun : Syscalls.execute y.machine.external Close.number (Engine.syscallArguments e0.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) quietY
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) quietY
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) quietY
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) quietY
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  have hranAll : ∀ t e, y.machine.external.task? l.tid = some t → t.phase = .syscall e →
      Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    intro t e ht hp
    obtain rfl := Option.some.inj (ht.symm.trans found0)
    cases hp.symm.trans phase0
    rw [hCloseNum]; exact hrun
  obtain ⟨hcurK0, htasksK0, _, _⟩ := eff0.kept facts.2.2.noKvm
  have ⟨hmidFacts, hmidMs⟩ := facts_closeOutcome facts pend.current hge3 file eff0
  have ph := settled_phase pend quietY go hranAll hcurK0 htasksK0
  have hcurMid : k0.current = some l.tid := hcurK0.trans pend.current
  exact ⟨facts_of_phase_user hmidFacts hcurMid ph runZ.user,
    hmidMs.trans (HeapMemStep.of_phase hcurMid ph)⟩

/-! ## 4. Lightweight `LiteFacts` + `NoNewNone` + `complete_prefix_memStep` for `LowPages.header` -/

private structure LiteFacts (s : KernelState) : Prop where
  ordered : Basic.Space.RegionsOk (Memory.space s.external)
  noKvm : NoKvm s.external
  quiet : Quiet s.external

private def NoNewNone (k dest : KernelData) : Prop :=
  ∀ page mp, (Memory.space dest).mapping? page = some mp → mp.backing = none →
    ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none

private theorem noNewNone_refl (k : KernelData) : NoNewNone k k :=
  fun _ mp h b => ⟨mp, h, b⟩

private theorem noNewNone_trans {a b c : KernelData} (ab : NoNewNone a b) (bc : NoNewNone b c) :
    NoNewNone a c :=
  fun page mp h b => let ⟨mid, hm, hb⟩ := bc page mp h b; ab page mid hm hb

private theorem noNewNone_of_space_eq {k dest : KernelData} (sp : Memory.space dest = Memory.space k) :
    NoNewNone k dest :=
  fun _ mp h b => ⟨mp, sp ▸ h, b⟩

private theorem noNewNone_split {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) :
    NoNewNone k (k.modifySpace task.space (·.splitRange first n)) := by
  have fr := Basic.Space.splitRange cur found first n ok.2
  intro page mp hm hb
  have at_ : (Memory.space (k.modifySpace task.space (·.splitRange first n))).mappingAt? (page * 4096) = some mp := by
    simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hm
  have old := (fr.mappings (page * 4096) trivial).symm.trans at_
  exact ⟨mp, by simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using old, hb⟩

private theorem noNewNone_unmap {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) :
    NoNewNone k (k.unmapPages task.space first n) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.unmapPages task.space first n) = sp.unmapPages first n :=
    (Basic.Space.space_modify cur found _).1
  intro page mp hm hb
  rw [dst, ← get?_mappings, unmapPages_mapping sp first n page ok.1 ok.2] at hm
  split at hm
  · exact ⟨mp, src.symm ▸ (get?_mappings sp page).symm.trans hm, hb⟩
  · contradiction

private theorem noNewNone_fresh {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) (perm : AddressSpace.Permissions) :
    NoNewNone k (k.mapFreshPages task.space first n perm .privateAnonymous false) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.mapFreshPages task.space first n perm .privateAnonymous false) =
      sp.mapPages first k.backing.nextPage n perm .privateAnonymous false :=
    Basic.Space.fresh_space_eq cur found first n perm
  intro page mp hm hb
  rw [dst, ← get?_mappings,
    mapPages_mapping sp first k.backing.nextPage n perm .privateAnonymous page ok.1 ok.2 false] at hm
  split at hm
  · cases Option.some.inj hm; cases hb
  · exact ⟨mp, src.symm ▸ (get?_mappings sp page).symm.trans hm, hb⟩

private theorem noNewNone_protect {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) (perm : AddressSpace.Permissions) :
    NoNewNone k (k.modifySpace task.space (·.protectPages first n perm)) := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.modifySpace task.space (·.protectPages first n perm)) =
      sp.protectPages first n perm := (Basic.Space.space_modify cur found _).1
  have rel := fun q => (Basic.Space.Regions.protectPages sp first n perm ok.2 q).2
  intro page mp hm hb
  rw [dst] at hm
  rcases rel page with eq | eq
  · exact ⟨mp, src.symm ▸ eq.symm.trans hm, hb⟩
  · rw [eq] at hm
    obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨old, src.symm ▸ hold, hb⟩

private inductive BrkEditsNN (sid : AddressSpaceId) : KernelData → KernelData → Prop where
  | same (k) : BrkEditsNN sid k k
  | split (k a n) : BrkEditsNN sid k (k.modifySpace sid (·.splitRange a n))
  | shrink (k a n) : BrkEditsNN sid k (k.unmapPages sid a n)
  | grow (k a n) : BrkEditsNN sid k (k.mapFreshPages sid a n ⟨true, true, false⟩)
  | setBreak (k br) : BrkEditsNN sid k (k.modifySpace sid fun sp => { sp with programBreak := br })
  | trans {a b c} : BrkEditsNN sid a b → BrkEditsNN sid b c → BrkEditsNN sid a c

private theorem BrkEditsNN.memOnly {sid a b} (h : BrkEditsNN sid a b) : MemoryOnly a b := by
  induction h with
  | trans _ _ ha hb => exact ha.trans hb
  | _ => rfl

private theorem BrkEditsNN.noNewNone {task k out} (path : BrkEditsNN task.space k out)
    (cur : k.currentTask? = some task) (present : ∃ sp, k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk (Memory.space k)) :
    NoNewNone k out ∧ out.currentTask? = some task ∧ (∃ sp, out.space? task.space = some sp) ∧
      Basic.Space.RegionsOk (Memory.space out) := by
  induction path with
  | same => exact ⟨noNewNone_refl _, cur, present, ok⟩
  | trans _ _ ab bc =>
    obtain ⟨m1, cur1, pres1, ok1⟩ := ab cur present ok
    obtain ⟨m2, cur2, pres2, ok2⟩ := bc cur1 pres1 ok1
    exact ⟨noNewNone_trans m1 m2, cur2, pres2, ok2⟩
  | split k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst := (Basic.Space.space_modify cur sel (·.splitRange a n)).1
    exact ⟨noNewNone_split cur sel okSp a n, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩, dst.symm ▸ okSp.splitRange a n⟩
  | shrink k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst : Memory.space (k.unmapPages task.space a n) = sp.unmapPages a n := (Basic.Space.space_modify cur sel _).1
    exact ⟨noNewNone_unmap cur sel okSp a n, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩,
      dst.symm ▸ ⟨unmapPages_regions_positive sp a n okSp.1 okSp.2, unmapPages_regions_ordered sp a n okSp.1 okSp.2⟩⟩
  | grow k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have sel' := (Musl.InitTls.mapFresh_current cur sel a n (⟨true, true, false⟩ : AddressSpace.Permissions)).1
    have cur' : (k.mapFreshPages task.space a n ⟨true, true, false⟩).currentTask? = some task := cur
    have dst := Basic.Space.fresh_space_eq cur sel a n ⟨true, true, false⟩
    exact ⟨noNewNone_fresh cur sel okSp a n ⟨true, true, false⟩, cur',
      ⟨_, by simpa only [KernelData.currentSpace?, cur', Option.bind_some] using sel'⟩,
      dst.symm ▸ ⟨mapPages_regions_positive sp a _ n _ _ okSp.1 okSp.2, mapPages_regions_ordered sp a _ n _ _ okSp.1 okSp.2⟩⟩
  | setBreak k br =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, sel]
    have dst := (Basic.Space.space_modify cur sel (fun sp => { sp with programBreak := br })).1
    refine ⟨fun page mp hm hb => ?_, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩, dst.symm ▸ okSp⟩
    rw [dst] at hm; exact ⟨mp, src.symm ▸ hm, hb⟩

private def BrkFollowsNN {α} (sid : AddressSpaceId) (body : SysM α) : Prop :=
  ∀ ctx v out, body.run ctx = .ok (v, out) → BrkEditsNN sid ctx.kernel out.kernel ∧ out.events = ctx.events

private theorem brkBindNN {α β sid} {op : SysM α} {fn : α → SysM β}
    (first : BrkFollowsNN sid op) (rest : ∀ v, BrkFollowsNN sid (fn v)) : BrkFollowsNN sid (op >>= fn) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases read : op.run ctx with
  | error e => rw [read] at ran; contradiction
  | ok pair =>
    obtain ⟨v, m⟩ := pair; rw [read] at ran
    obtain ⟨p, one⟩ := first _ _ _ read
    obtain ⟨q, two⟩ := rest _ _ _ _ ran
    exact ⟨.trans p q, two.trans one⟩

private theorem brkPureNN {α sid} (v : α) : BrkFollowsNN sid (pure v) := fun _ _ _ ran => by cases ran; exact ⟨.same _, rfl⟩
private theorem brkThrowNN {α sid} (e : Stop) : BrkFollowsNN sid (throw e : SysM α) := fun _ _ _ ran => by cases ran
private theorem brkGetNN {sid} : BrkFollowsNN sid (get : SysM Context) := fun _ _ _ ran => by cases ran; exact ⟨.same _, rfl⟩
private theorem brkAnswerNN {sid} : BrkFollowsNN sid readAnswer := by
  intro ctx _ _ ran; cases ctx; rename_i a _ _ _; cases a <;> cases ran; exact ⟨.same _, rfl⟩
private theorem brkModNN {sid} (f : KernelData → KernelData) (valid : ∀ k, BrkEditsNN sid k (f k)) :
    BrkFollowsNN sid (modifyKernel f) := fun _ _ _ ran => by cases ran; exact ⟨valid _, rfl⟩
private theorem brkIfNN {α sid} (p : Prop) [Decidable p] {a b : SysM α}
    (ha : BrkFollowsNN sid a) (hb : BrkFollowsNN sid b) : BrkFollowsNN sid (if p then a else b) := by
  split <;> assumption

private theorem brkTaskNN {α} {body : Task → SysM α} (path : ∀ t, BrkFollowsNN t.space (body t))
    {ctx t v out} (cur : ctx.kernel.currentTask? = some t)
    (ran : (getCurrentTask >>= body).run ctx = .ok (v, out)) :
    BrkEditsNN t.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  have read : getCurrentTask.run ctx = .ok (t, ctx) := by
    simp [getCurrentTask, StateT.run_bind, StateT.run_get, cur]; rfl
  rw [StateT.run_bind, read] at ran
  exact path t _ _ _ ran

set_option maxHeartbeats 2600000 in
private theorem brkEditsNNPath {ctx t v out} (a : Brk.Arguments) (cur : ctx.kernel.currentTask? = some t)
    (ran : (Brk.execute a).run ctx = .ok (v, out)) :
    BrkEditsNN t.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  unfold Brk.execute at ran
  apply brkTaskNN (ctx := ctx) (v := v) (out := out) _ cur ran
  intro task
  unfold getAddressSpace getProcess
  unfold_brk_data_checks
  repeat' first
   | apply brkIfNN
   | exact brkGetNN
   | exact brkAnswerNN
   | apply brkPureNN
   | apply brkThrowNN
   | exact brkModNN _ (fun _ => .split ..)
   | exact brkModNN _ (fun _ => .shrink ..)
   | exact brkModNN _ (fun _ => .grow ..)
   | exact brkModNN _ (fun _ => .setBreak ..)
   | (apply brkBindNN; rotate_left; intro; rotate_left)
   | dsimp (config := { failIfUnchanged := true }) only
   | split

private theorem brkNoNewNone {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk (Memory.space k))
    (ran : Syscalls.execute k Brk.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    NoNewNone k dest := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k, answers, [], none, cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu = _ at ran
  cases h : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx = .error e := by rw [StateT.run_map, h]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
  | ok pair =>
    obtain ⟨v, ⟨next, left, ev, growths, cpu'⟩⟩ := pair
    obtain ⟨path, events⟩ := brkEditsNNPath _ (ctx := ctx) cur h
    change ev = [] at events; subst ev
    have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
    obtain ⟨nn, present, _, _⟩ := path.noNewNone cur ⟨_, found⟩ ok
    have hok : (Outcome.returns <$> body).run ctx = .ok (.returns v, ⟨next, left, [], growths, cpu'⟩) := by
      rw [StateT.run_map, h]; rfl
    rcases runOutcome_release_every (fun _ u => NoNewNone k u) nn hok
      (path.memOnly.noKvm clean).allKvmReferenced (by rw [present]; rfl) with ⟨_, bad⟩ | ⟨_, _, post, good⟩
    · rw [ran] at bad; contradiction
    · rw [ran] at good; cases good; exact post

private theorem liteFacts_heapReply {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {x y : VM.State image}
    {answers : List Syscalls.Answer} {u : Thread KernelData} {sel : Option Tid}
    (ag : Agrees instrs.lifting x) (pend : PendingCall x l.tid f site cont stack regs)
    (lite : LiteFacts x.machine)
    (reply : HeapReply sel (x.machine, .reply answers))
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (runY : Running y l.tid u) :
    LiteFacts y.machine ∧ HeapMemStep x.machine.external y.machine.external ∧
      NoNewNone x.machine.external y.machine.external := by
  obtain ⟨task, sp, curTask, curSp⟩ := pending_space ag pend
  obtain ⟨saved, sys, found, pending, _⟩ := pend.entry
  have finish {num check val dest}
      (replied : Musl.CallReplied x.machine (.reply answers) num check val dest)
      (transfer : ∀ raw, check raw →
        Syscalls.execute x.machine.external num raw answers profileCpu = .ok ⟨.returns val, dest, []⟩ →
        MemoryOnly x.machine.external dest ∧
        Basic.Space.RegionsOk (Memory.space dest) ∧
        HeapMemStep x.machine.external dest ∧
        NoNewNone x.machine.external dest) :
      LiteFacts y.machine ∧ HeapMemStep x.machine.external y.machine.external ∧
        NoNewNone x.machine.external y.machine.external := by
    obtain ⟨raw, ok, execute⟩ := raw_of_record pend replied
    obtain ⟨mem, okDest, ms, nn⟩ := transfer raw ok (execute saved sys found pending).2
    obtain ⟨_, _, phase⟩ := settled_memory pend go runY lite.quiet.current (fun t e h p => (execute t e h p).1) mem
    have curDest : dest.current = some l.tid := mem.fields.1.trans pend.current
    have spEq : Memory.space y.machine.external = Memory.space dest :=
      congrArg (·.getD {}) (phase.memory curDest).1
    have nkDest : NoKvm dest := mem.noKvm lite.noKvm
    have qDest : Quiet dest := lite.quiet.of_tasks mem.fields.2.1
    have msPhase := HeapMemStep.of_phase curDest phase
    have nnPhase := noNewNone_of_space_eq spEq
    obtain ⟨task', ph', found', _, _, hz⟩ := phase
    refine ⟨⟨spEq.symm ▸ okDest, ?_, ?_⟩, ms.trans msPhase, noNewNone_trans nn nnPhase⟩
    · rw [hz]; exact ⟨nkDest.files, nkDest.vms⟩
    · rw [hz]; exact qDest.setTask l.tid ((qDest l.tid task' found').withPhase ph')
  have hfoundSp : x.machine.external.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, curTask, Option.bind_some] using curSp
  have hsrcSp : Memory.space x.machine.external = sp := by simp [Memory.space, curSp]
  have hokSp : Basic.Space.RegionsOk sp := hsrcSp ▸ lite.ordered
  obtain ⟨v, k, b | m | p | u_⟩ := reply.returnedAtSite
  · exact finish b fun _ _ ran =>
      let ⟨ms, hokD⟩ := brkMemStep curTask curSp lite.noKvm lite.ordered ran
      ⟨brkFrame curTask lite.noKvm ran, hokD, ms, brkNoNewNone curTask curSp lite.noKvm lite.ordered ran⟩
  · exact finish m fun _ args ran => by
      have ms := mmapMemStep curTask curSp lite.noKvm args lite.ordered ran
      have ⟨hokD, hnn⟩ : Basic.Space.RegionsOk (Memory.space k) ∧ NoNewNone x.machine.external k := by
        rcases Basic.Space.mmapAnon_every x.machine.external task sp _ answers profileCpu curTask curSp lite.noKvm args.2.1 with
          ⟨_, bad⟩ | ⟨ch, done_⟩
        · rw [ran] at bad; contradiction
        rw [ran] at done_; cases done_
        obtain ⟨_, _, sharing, down⟩ := Basic.Space.anon_flags args.2.1
        unfold Mmap.effect; split
        · exact ⟨lite.ordered, noNewNone_refl _⟩
        cases ch with
        | failed _ _ =>
          simp only [Mmap.Choice.resolve, Effect.returning]; split
          · exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸ hokSp.splitRange _ _,
              noNewNone_split curTask hfoundSp hokSp _ _⟩
          · exact ⟨lite.ordered, noNewNone_refl _⟩
        | failedAfterUnmap _ _ _ =>
          simp only [Mmap.Choice.resolve]; split
          · exact ⟨lite.ordered, noNewNone_refl _⟩
          · exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸
              ⟨unmapPages_regions_positive sp _ _ hokSp.1 hokSp.2, unmapPages_regions_ordered sp _ _ hokSp.1 hokSp.2⟩,
              noNewNone_unmap curTask hfoundSp hokSp _ _⟩
        | allocated addr =>
          simp only [Mmap.Choice.resolve]; split
          · exact ⟨lite.ordered, noNewNone_refl _⟩
          · simp only [Mmap.install, sharing, down, Bool.false_eq_true, ite_false, Effect.returning]
            exact ⟨(Basic.Space.fresh_space_eq curTask hfoundSp _ _ _).symm ▸
              ⟨mapPages_regions_positive sp _ _ _ _ _ hokSp.1 hokSp.2,
               mapPages_regions_ordered sp _ _ _ _ _ hokSp.1 hokSp.2⟩,
              noNewNone_fresh curTask hfoundSp hokSp _ _ _⟩
      exact ⟨anonFrame curTask curSp lite.noKvm args.2.1 ran, hokD, ms, hnn⟩
  · exact finish p fun raw page ran => by
      have ms := mprotectMemStep curTask curSp lite.noKvm page lite.ordered ran
      have ⟨hokD, hnn⟩ : Basic.Space.RegionsOk (Memory.space k) ∧ NoNewNone x.machine.external k := by
        let a := Mprotect.Arguments.decode raw
        have nx : a.permissions.execute = false := by
          change (raw.arg3 &&& PROT_EXEC != 0) = false; rw [page.protection]; decide
        by_cases supported : Mprotect.supported sp a = true
        · obtain ⟨_, bad⟩ | ⟨choice, eff, eqn, done_⟩ :=
            Basic.Space.mprotect_every x.machine.external task sp raw answers profileCpu curTask curSp lite.noKvm nx supported
          · rw [ran] at bad; contradiction
          subst eff; rw [ran] at done_; cases done_
          have positive : (a.length == 0) = false := by
            have : a.length = 4096 := page.length; rw [this]; rfl
          cases valid : Mprotect.validate a with
          | some _ =>
            change Basic.Space.RegionsOk (Memory.space (Mprotect.effect x.machine.external task.space sp a choice).kernel) ∧ _
            unfold Mprotect.effect; rw [valid]; exact ⟨lite.ordered, noNewNone_refl _⟩
          | none =>
            obtain ⟨n, split_, _, eqn', _⟩ := Basic.Space.mprotect_normal (eff := Mprotect.effect x.machine.external task.space sp a choice) rfl valid positive
            change Basic.Space.RegionsOk (Memory.space (Mprotect.effect x.machine.external task.space sp a choice).kernel) ∧ _
            rw [eqn']
            have okP : Basic.Space.RegionsOk (sp.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions) :=
              hokSp.protectPages _ _ _
            have at_ := Basic.Space.space_modify curTask hfoundSp (·.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions)
            have nnP := noNewNone_protect curTask hfoundSp hokSp (a.address.toNat / BackingStore.pageSize) n a.permissions
            cases split_ with
            | false => exact ⟨at_.1.symm ▸ okP, nnP⟩
            | true =>
              have cur' : (Mprotect.protect x.machine.external task.space a n).currentTask? = some task := curTask
              have found' : (Mprotect.protect x.machine.external task.space a n).space? task.space =
                  some (sp.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions) :=
                Musl.Mman.modify_space_some hfoundSp _
              exact ⟨(Basic.Space.space_modify cur' found' _).1.symm ▸ okP.splitRange _ _,
                noNewNone_trans nnP (noNewNone_split cur' found' okP _ _)⟩
        · have apic := Basic.Space.apicOverlaps_noKvm lite.noKvm task.space a.address.toNat (Range.byteLength a.length)
          have bad : (Outcome.returns <$> Mprotect.execute a).run ⟨x.machine.external, answers, [], none, profileCpu⟩ = .error .unsupported := by
            simp [Mprotect.execute, KernelData.driverProtects, apic, nx, supported, getCurrentTask, getAddressSpace,
              curTask, curSp, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
              Except.bind, Except.pure, Functor.map, StateT.map]; rfl
          change runOutcome x.machine.external answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) profileCpu = _ at ran
          rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
      exact ⟨protectFrame curTask curSp lite.noKvm page.protection ran, hokD, ms, hnn⟩
  · exact finish u_ fun raw _ ran => by
      have ms := munmapMemStep curTask curSp lite.noKvm lite.ordered ran
      have ⟨hokD, hnn⟩ : Basic.Space.RegionsOk (Memory.space k) ∧ NoNewNone x.machine.external k := by
        rcases Musl.Mman.Unmap.execute_every x.machine.external task sp raw profileCpu curTask curSp lite.noKvm answers with
          ⟨_, bad⟩ | ⟨ch, good⟩
        · rw [ran] at bad; contradiction
        rw [ran] at good; cases good
        let a := Munmap.Arguments.decode raw
        cases ch with
        | released =>
          change Basic.Space.RegionsOk (Memory.space (Musl.Mman.Unmap.eff x.machine.external task a .released).kernel) ∧ _
          dsimp only [Musl.Mman.Unmap.eff, Munmap.effect]
          by_cases valid : Munmap.valid a = true
          · rw [ite_eq_left valid]
            exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸
              ⟨unmapPages_regions_positive sp _ _ hokSp.1 hokSp.2, unmapPages_regions_ordered sp _ _ hokSp.1 hokSp.2⟩,
              noNewNone_unmap curTask hfoundSp hokSp _ _⟩
          · rw [ite_eq_right valid]; exact ⟨lite.ordered, noNewNone_refl _⟩
        | failed _ _ =>
          change Basic.Space.RegionsOk (Memory.space (Musl.Mman.Unmap.eff x.machine.external task a (.failed _ _)).kernel) ∧ _
          dsimp only [Musl.Mman.Unmap.eff, Munmap.effect]
          by_cases valid : Munmap.valid a = true
          · rw [ite_eq_left valid]
            exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸ hokSp.splitRange _ _,
              noNewNone_split curTask hfoundSp hokSp _ _⟩
          · rw [ite_eq_right valid]; exact ⟨lite.ordered, noNewNone_refl _⟩
      exact ⟨unmapFrame curTask curSp lite.noKvm ran, hokD, ms, hnn⟩

private theorem liteFacts_openReply {l : Launch} {a : Fopen.Context} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y z : VM.State image}
    {answers : List Syscalls.Answer} {raw : BitVec 64} {m : KernelData}
    (readyA : Fopen.TimerReady a)
    (pend : PendingCall y l.tid f site cont stack regs) (lite : LiteFacts y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (reply : Fopen.TimerReply a l.tid (y.machine, .reply answers) raw m) :
    LiteFacts z.machine ∧ HeapMemStep y.machine.external z.machine.external ∧
      NoNewNone y.machine.external z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, hok, hnum2, harg1, _⟩ := reply.completed
  cases heqAns
  obtain ⟨_, _, vReq, _, _, _, reqV⟩ := OpenEntry.request readyA.layout []
  obtain ⟨start, expired, phBefore⟩ := reply.before
  obtain ⟨env⟩ := readyA.resources
  obtain ⟨rmExp⟩ := expiredKernelRoom expired env
  obtain ⟨rmX⟩ := Fopen.kernelPhase rmExp phBefore (phBefore.current.symm.trans reply.current)
  have fsX : y.machine.external.fileSystem = a.caller.mem.fileSystem := by
    obtain ⟨_, eqIn⟩ := (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).eq
    have pfs : y.machine.external.fileSystem = start.fileSystem := by
      simpa using congrArg KernelData.fileSystem phBefore.eq_tasks
    rw [pfs, (expiredFileFrame expired).1]
    change (StackWords.save _ _ _).fileSystem = _
    rw [eqIn]
  obtain ⟨rV, relV⟩ := readyA.lookup y.machine.external vReq fsX reqV rmX
  have hflags : call.arguments.arg2 = Spec.Llama2c.openFlagsRO := by
    have ha := hok.2.1; rw [hnum2] at ha
    simpa [Spec.Llama2c.ttyArgsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open] using ha
  have h1Eq : call.arguments.arg1 = (callArguments vReq).arg1 := harg1.trans reqV.path.symm
  have readyCall := openReady_changeMode h1Eq reqV.flags hflags rV
  have relCall := openRelease_changeMode h1Eq reqV.flags hflags relV
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend lite.quiet.current found0 phase0 hcomp
  have hOpenNum : (e0.context.get .rax &&& 0xffffffff) = Open.number := by
    apply BitVec.eq_of_toNat_eq; simpa [Open.number] using hnum.symm.trans hnum2
  rcases OpenLookup.every readyCall relCall lite.noKvm answers profileCpu with
    ⟨err, bad⟩ | ⟨val', dst', rep, ran'⟩
  · have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
      (by rw [← hnum0, hOpenNum, ← hargs0, ← hargs]; exact bad)
    rw [go] at hrej; contradiction
  · obtain ⟨_, _, _, _, _, hres⟩ := rep
    have hranAll : ∀ t e, y.machine.external.task? l.tid = some t → t.phase = .syscall e →
        Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val', dst', []⟩ := by
      intro t e ht hp
      obtain rfl := Option.some.inj (ht.symm.trans found0)
      cases hp.symm.trans phase0
      rw [hOpenNum, ← hargs]; exact ran'
    have hcurD : dst'.current = y.machine.external.current := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl
    have htasksD : dst'.tasks = y.machine.external.tasks := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl
    have hnkD : NoKvm dst' := OpenLookup.Result.noKvm hres lite.noKvm
    have hspD : Memory.space dst' = Memory.space y.machine.external := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl
    have hbkD : dst'.backing = y.machine.external.backing := by
      rcases hres with ⟨_, _, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> rfl
    have ph := settled_phase pend lite.quiet.current go hranAll hcurD htasksD
    have hcurMid : dst'.current = some l.tid := hcurD.trans pend.current
    have hspZ : Memory.space z.machine.external = Memory.space dst' :=
      congrArg (·.getD {}) (ph.memory hcurMid).1
    have msPhase := HeapMemStep.of_phase hcurMid ph
    obtain ⟨task', ph', found', _, _, hz⟩ := ph
    have hqD : Quiet dst' := lite.quiet.of_tasks htasksD
    refine ⟨⟨hspZ.symm ▸ hspD.symm ▸ lite.ordered, ?_, ?_⟩,
      (HeapMemStep.of_space_eq hspD (by rw [hbkD]; exact Nat.le_refl _)).trans msPhase,
      noNewNone_of_space_eq (hspZ.trans hspD)⟩
    · rw [hz]; exact ⟨hnkD.files, hnkD.vms⟩
    · rw [hz]; exact hqD.setTask l.tid ((hqD l.tid task' found').withPhase ph')

private theorem liteFacts_closeReply {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y z : VM.State image}
    {answers : List Syscalls.Answer} {arg0 : RawArguments} {k0 : KernelData}
    (pend : PendingCall y l.tid f site cont stack regs) (lite : LiteFacts y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (comp : CallRecord.Completed l.tid 3 arg0.arg1 0 (y.machine, .reply answers))
    (eff0 : CloseOutcome y.machine.external arg0 0 k0) :
    LiteFacts z.machine ∧ HeapMemStep y.machine.external z.machine.external ∧
      NoNewNone y.machine.external z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend lite.quiet.current found0 phase0 hcomp
  have hCloseNum : (e0.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq; simpa [Close.number] using hnum.symm.trans hnum3
  have effCall := closeOutcome_changeArgs ((congrArg RawArguments.arg1 hargs).symm.trans harg1) eff0
  have hpkt := Close.packet effCall lite.noKvm answers profileCpu
  have hrun : Syscalls.execute y.machine.external Close.number (Engine.syscallArguments e0.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  have hranAll : ∀ t e, y.machine.external.task? l.tid = some t → t.phase = .syscall e →
      Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    intro t e ht hp
    obtain rfl := Option.some.inj (ht.symm.trans found0)
    cases hp.symm.trans phase0
    rw [hCloseNum]; exact hrun
  obtain ⟨hcurD, htasksD, hspacesD, hbkD⟩ := eff0.kept lite.noKvm
  have hnkD : NoKvm k0 := by
    generalize hv : (0 : BitVec 64) = val at eff0
    cases eff0 with
    | badf => contradiction
    | @closed t_ tbl_ ent_ _ _ _ _ _ => exact (closeKernel_releaseKept lite.noKvm t_ _ ent_.openFileId).noKvm
  have hspD : Memory.space k0 = Memory.space y.machine.external := by
    have hsel : k0.currentTask? = y.machine.external.currentTask? := by
      unfold KernelData.currentTask? KernelData.task?; rw [hcurD, htasksD]
    have hcs : k0.currentSpace? = y.machine.external.currentSpace? := by
      unfold KernelData.currentSpace? KernelData.space?; rw [hsel, hspacesD]
    exact congrArg (·.getD {}) hcs
  have ph := settled_phase pend lite.quiet.current go hranAll hcurD htasksD
  have hcurMid : k0.current = some l.tid := hcurD.trans pend.current
  have hspZ : Memory.space z.machine.external = Memory.space k0 :=
    congrArg (·.getD {}) (ph.memory hcurMid).1
  have msPhase := HeapMemStep.of_phase hcurMid ph
  obtain ⟨task', ph', found', _, _, hz⟩ := ph
  have hqD : Quiet k0 := lite.quiet.of_tasks htasksD
  refine ⟨⟨hspZ.symm ▸ hspD.symm ▸ lite.ordered, ?_, ?_⟩,
    (HeapMemStep.of_space_eq hspD (by rw [hbkD]; exact Nat.le_refl _)).trans msPhase,
    noNewNone_of_space_eq (hspZ.trans hspD)⟩
  · rw [hz]; exact ⟨hnkD.files, hnkD.vms⟩
  · rw [hz]; exact hqD.setTask l.tid ((hqD l.tid task' found').withPhase ph')

private theorem callsObserved_replyHistory (rs : List (KernelState × Decision)) :
    callsObserved ReplyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simpa only [callsObserved, List.flatMap_cons, ReplyHistory, List.singleton_append] using
      congrArg (List.cons r) ih

private theorem nextPageWrites (ws : List Write) (s : KernelState) :
    (applyWrites s ws).external.backing.nextPage = s.external.backing.nextPage := by
  induction ws generalizing s with
  | nil => rfl
  | cons w tail ih =>
    rw [applyWrites_cons, ih]
    rcases w with ⟨dst, v⟩
    cases dst <;> first | rfl | exact nextPage_memStore _ _ _

private theorem nextPageOp {n} (op : OpOn KernelData n) {code args old result new_}
    (ev : op.eval code args old = some (result, new_)) :
    new_.backing.nextPage = old.backing.nextPage := by
  cases op <;> simp only [OpOn.eval] at ev
  all_goals first
    | contradiction
    | (cases ev; rfl)
    | (split at ev <;> cases ev; first | rfl | exact (nextPageWrites _ _).trans (by rw [Op.state_external_kernel]))

private theorem nextPageFinish {n} (body : Body KernelData n) {code scope old new_}
    (result : transferStore (body.eval (dialect code) scope old) = some new_) :
    new_.backing.nextPage = old.backing.nextPage := by
  induction body generalizing old with
  | terminate term => rw [terminator_store _ _ _ _ _ result]
  | letOp op ops body ih =>
    simp only [Block.eval, dialect_eval] at result
    split at result
    · rename_i v k ev
      exact (ih result).trans (nextPageOp op ev)
    · contradiction

private theorem ret_heapMemStep {t : Thread KernelData} {outer : List (Frame KernelData)} {o : Fopen.Out}
    (ret : ReturnThread image outer o t) :
    HeapMemStep t.cursor.store o.store ∧ NoNewNone t.cursor.store o.store := by
  have fin : t.cursor.finish (dialect image.code) = .returned o := ret.choose_spec.2.2.2
  have htr : transferStore (t.cursor.body.eval (dialect image.code) t.cursor.scope t.cursor.store) = some o.store := by
    change transferStore (t.cursor.finish (dialect image.code)) = some o.store
    rw [fin]; rfl
  have hst := body_eval_store image.code t.cursor.body t.cursor.scope t.cursor.store o.store htr
  have hnp := nextPageFinish t.cursor.body htr
  have hsp : Memory.space o.store = Memory.space t.cursor.store := by rw [hst]; rfl
  exact ⟨HeapMemStep.of_space_eq hsp (Nat.le_of_eq hnp.symm), noNewNone_of_space_eq hsp⟩

/-- Extend any `CallSteps` to a completed return `o` while composing `HeapMemStep`
    and `NoNewNone` across every step along the suffix. -/
private theorem complete_prefix_memStep {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {outer : List (Frame KernelData)} {n : Nat} {acc : List (KernelState × Decision)}
    {t : Thread KernelData} {x : VM.State image}
    (walk : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c outer) n acc t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (lite : LiteFacts x.machine)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReply : ∀ {o rs}, S.post c o rs → ∀ {f site cont stack regs y z answers u'},
      (y.machine, Decision.reply answers) ∈ rs →
      Agrees instrs.lifting y → PendingCall y l.tid f site cont stack regs →
      LiteFacts y.machine → (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u' →
      LiteFacts z.machine ∧ HeapMemStep y.machine.external z.machine.external ∧
        NoNewNone y.machine.external z.machine.external) :
    ∃ o rs, S.post c o rs ∧ acc <+: rs ∧ HeapMemStep x.machine.external o.store ∧
      NoNewNone x.machine.external o.store := by
  induction walk generalizing x with
  | @stop _ acc_ t_ endAt =>
    rcases endAt.returnOrStop with ⟨o, rs, ret, post, hist⟩ | ⟨_, rs, exit, _⟩
    · rw [List.nil_append, callsObserved_replyHistory] at hist
      have ⟨hms, hnn⟩ : HeapMemStep x.machine.external o.store ∧ NoNewNone x.machine.external o.store := by
        rw [← (running_relation ag run).store]
        exact ret_heapMemStep ret
      exact ⟨o, rs, post, hist ▸ List.prefix_refl _, hms, hnn⟩
    · exact (noExit _ rs exit).elim
  | @step n acc_ th u next more ih =>
    obtain ⟨y, go, run', ag'⟩ := instrs.run_step next ag run {}
    rcases ag.lone_running instrs run only next (.run {}) with bad | ⟨bad, _⟩ |
      ⟨i, z, eqn, step, _, _, solo, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
    · rw [go] at bad; contradiction
    · contradiction
    · cases eqn; rw [go] at step; cases step
      have hst := thread_step_store next
      have hnp := Llama2c.Main.BuildTokenizerSampler.threadNextPage next
      rw [(running_relation ag run).store, (running_relation ag' run').store] at hst hnp
      have hsp : Memory.space y.machine.external = Memory.space x.machine.external := by rw [hst]; rfl
      have hlite' : LiteFacts y.machine := by
        refine ⟨hsp.symm ▸ lite.ordered, ?_, ?_⟩
        · rw [hst]; exact ⟨lite.noKvm.files, lite.noKvm.vms⟩
        · rw [hst]; exact fun t_ task_ h_ => lite.quiet t_ task_ h_
      obtain ⟨o, rs, post, hpre, hms, hnn⟩ := ih ag' run' solo hlite'
      exact ⟨o, rs, post, hpre, (HeapMemStep.of_space_eq hsp (Nat.le_of_eq hnp.symm)).trans hms,
        noNewNone_trans (noNewNone_of_space_eq hsp) hnn⟩
    all_goals contradiction
  | @call n acc_ th args m f F site cont stack P stable next syscall ready reply more ih =>
    obtain ⟨y, go, ag', phase, regs, pending, num, live⟩ := ag.run_call instrs run next syscall {}
    obtain ⟨task, hit, user⟩ := run.user
    have store := ((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2
    have atCall : CallAt instrs.lifting l.tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag', pending, num, live, TaskAlone.phaseChanged only phase, store ▸ ready, phase⟩
    have replies := reply _ _ _ atCall
    obtain ⟨answers, z, ok⟩ := replies.some
    rcases replies.every answers with rejected | ⟨z', u', step, hr, solo, _, _⟩
    · rw [ok] at rejected; contradiction
    · rw [ok] at step; cases step
      have hspY : Memory.space y.machine.external = Memory.space x.machine.external :=
        congrArg (·.getD {}) (phase.memory run.current).1
      have hliteY : LiteFacts y.machine := by
        obtain ⟨t0, ph0, found0, _, _, hy⟩ := phase
        exact ⟨hspY.symm ▸ lite.ordered, by rw [hy]; exact ⟨lite.noKvm.files, lite.noKvm.vms⟩,
          by rw [hy]; exact lite.quiet.setTask l.tid ((lite.quiet l.tid t0 found0).withPhase ph0)⟩
      have hmsXY : HeapMemStep x.machine.external y.machine.external := HeapMemStep.of_phase run.current phase
      have hnnXY : NoNewNone x.machine.external y.machine.external := noNewNone_of_space_eq hspY
      obtain ⟨suffix0, final0, end0⟩ := complete_prefix (more _ _ _ answers z u' atCall ok hr)
        (ag'.of_step instrs.runRule ok) hr solo
      rcases end0.returnOrStop with ⟨o0, rs0, _, post0, hist0⟩ | ⟨_, rs0, exit0, _⟩
      · rw [List.nil_append, callsObserved_replyHistory] at hist0
        have hmem0 : (y.machine, Decision.reply answers) ∈ rs0 := by
          rw [← hist0]; simp [ReplyHistory]
        have ⟨hliteZ, hmsYZ, hnnYZ⟩ := stepReply post0 hmem0 ag' pending hliteY ok hr
        obtain ⟨o, rs, post, hpre, hmsZO, hnnZO⟩ := ih _ _ _ answers z u' atCall ok hr
          (ag'.of_step instrs.runRule ok) hr solo hliteZ
        exact ⟨o, rs, post, (List.prefix_append _ _).trans hpre, (hmsXY.trans hmsYZ).trans hmsZO,
          noNewNone_trans (noNewNone_trans hnnXY hnnYZ) hnnZO⟩
      · exact (noExit _ rs0 exit0).elim

/-! ## 5. Header page `0x400` preservation across `HeapReply` via `FreshAt400` & `NoNewNone` -/

private theorem heapPost_header_eq {l : Launch} {c : HeapCall} {o : CFG.Output Value KernelData Reg.count}
    {H' : HeapState} {depth : Nat} {req : Option Nat}
    (env : c.E = heapEnv l) (old : HeapWF c.E c.H) (post : HeapPost c o H' depth req) :
    (Memory.space o.store).mapping? 0x400 = (Memory.space c.call.mem).mapping? 0x400 := by
  have header : ((0x400000 : BitVec 64), 0x190) ∈ c.E.foreign := by rw [env]; exact List.mem_cons_self
  have away : OffHeap c.H H' 0x400000 := by
    intro r hr ⟨lo, hi⟩
    have sep := (List.mem_append.mp hr).elim (fun m => old.regionsForeign r m _ header)
      (fun m => post.inv.1.regionsForeign r m _ header)
    change r.base.toNat + r.len ≤ 0x400000 ∨ 0x400000 + 0x190 ≤ r.base.toNat at sep
    omega
  simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using post.frame.mappings 0x400000 away

private theorem completed_number_eq_of_callReplied {tid n arg res num check val dst}
    {r : KernelState × Decision}
    (hc : CallRecord.Completed tid n arg res r)
    (hr : Musl.CallReplied r.1 r.2 num check val dst) :
    n = num.toNat := by
  obtain ⟨ans, call, heq, hcomp, _, hnum, _, _⟩ := hc
  obtain ⟨raw, _, ⟨tid', ref, look, hn, _⟩, ans2, heq2, _⟩ := hr
  rw [heq] at heq2; cases heq2
  unfold Ladder.completedSyscall at hcomp
  rw [ref.selected] at hcomp
  simp only [Bind.bind, Option.bind] at hcomp
  cases htask : r.1.external.task? tid' with
  | none => rw [htask] at hcomp; cases hcomp
  | some t =>
    rw [htask] at hcomp
    cases hph : t.phase with
    | syscall e =>
      simp only [hph] at hcomp
      split at hcomp
      · cases hcomp
      · cases hexec : Syscalls.execute r.1.external
            (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
            (Engine.syscallArguments e.context) ans with
        | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
        | ok eff =>
          rw [hexec] at hcomp; dsimp only at hcomp
          cases hcs : Engine.completeSyscall Spec.P r.1 tid' eff with
          | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
          | next _ _ =>
            rw [hcs] at hcomp; dsimp only at hcomp
            have hcn : call.number = (e.context.get .rax &&& 0xffffffff).toNat := by
              cases hout : eff.outcome <;>
                simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
              all_goals (subst hcomp; rfl)
            obtain ⟨r', look', _, hentry⟩ := pendingSyscall?_of ref.selected htask hph
            obtain rfl := Option.some.inj (look'.symm.trans look)
            rw [hentry, syscallNumber_eq] at hn
            rw [← hnum, hcn, hn]
    | _ => simp only [hph] at hcomp; cases hcomp

private theorem timers_current_eq {k k' : KernelData} (h : TimersExpired k k') :
    k'.current = k.current := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem descriptorIs_of_timers_phase {k mid dst : KernelData} {tid : Tid} {fd : Nat} {inode : FileId}
    (desc : DescriptorIs k fd (.file inode))
    (exp : TimersExpired k mid) (ph : PhaseChanged mid dst tid) (cur : dst.current = some tid) :
    DescriptorIs dst fd (.file inode) := by
  have curMid : mid.current = some tid := ph.current.symm.trans cur
  have htbl : dst.currentFileTable? = k.currentFileTable? :=
    (Close.phase_table ph curMid).trans (expiredSelection exp).1
  obtain ⟨table, entry, f, selected, slot, seen, target⟩ := desc
  refine ⟨table, entry, f, htbl.trans selected, slot, ?_, target⟩
  have opened : dst.openFiles = mid.openFiles := by
    have h := congrArg KernelData.openFiles ph.eq_tasks
    exact h
  rw [opened]
  exact expiredRegular exp seen target

private theorem fopen_heap_header_eq {l : Launch} {a : Fopen.Context} {o : Fopen.Out}
    {rs : List (KernelState × Decision)} {r : KernelState × Decision} {sel : Option Tid}
    (env : a.E = heapEnv l) (old : HeapWF a.E a.H)
    (post : (Fopen.timerSpec l.tid).post a o rs)
    (hmem : r ∈ rs) (hrep : HeapReply sel r) :
    (Memory.space o.store).mapping? 0x400 = (Memory.space a.caller.mem).mapping? 0x400 := by
  have openSpace {e raw m} (rep : Fopen.TimerReply a l.tid e raw m) :
      Memory.space m = Memory.space a.caller.mem ∧ m.current = some l.tid := by
    obtain ⟨start, exp, phB⟩ := rep.before
    obtain ⟨k, ret, phA⟩ := rep.result
    have curStart : start.current = some l.tid := phB.current.symm.trans rep.current
    have curK : k.current = some l.tid := (Fopen.memory ret).1.trans rep.current
    have s1 : Memory.space m = Memory.space k := congrArg (·.getD {}) (phA.memory curK).1
    have s2 : Memory.space k = Memory.space e.1.external := congrArg (·.getD {}) (Fopen.memory ret).2.2.2.2.2
    have s3 : Memory.space e.1.external = Memory.space start := congrArg (·.getD {}) (phB.memory curStart).1
    have s4 : Memory.space start = Memory.space (Fopen.input a.caller) := congrArg (·.getD {}) exp.memory.1
    have s5 : Memory.space (Fopen.input a.caller) = Memory.space a.caller.mem :=
      (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem).space
    exact ⟨s1.trans (s2.trans (s3.trans (s4.trans s5))), phA.current.trans curK⟩
  have fdopenSpace {e m v inner mid rsM} (rep : Fopen.TimerReply a l.tid e (Fopen.fd a.token) m)
      (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token)
      (fdPost : (Fdopen.timerSpec l.tid).post (a.wrap inner) mid rsM) :
      (Memory.space mid.store).mapping? 0x400 = (Memory.space a.caller.mem).mapping? 0x400 ∧
        NoKvm mid.store ∧ mid.store.current = some l.tid := by
    obtain ⟨nom, ⟨_, _, _, vM, mM, H', _, hheapM, _, _, _, failOrFin⟩, hexp, _⟩ := fdPost
    have hspMid : Memory.space mid.store = Memory.space nom.store := congrArg (·.getD {}) hexp.memory.1
    have hspNom : Memory.space nom.store = Memory.space mM.store ∧
        NoKvm nom.store ∧ nom.store.current = mM.store.current := by
      rcases failOrFin with ⟨_, _, hst⟩ | ⟨_, _, _, kMid, xs, fr1, _, ins⟩
      · rw [hst]; exact ⟨rfl, hheapM.sys.ready.kvm, rfl⟩
      · obtain ⟨ys, fr2⟩ := ins.frame
        have fr := fr1.trans fr2
        obtain ⟨_, hback⟩ := fr.eq
        exact ⟨fr.space, by rw [hback]; exact ⟨hheapM.sys.ready.kvm.files, hheapM.sys.ready.kvm.vms⟩, by rw [hback]⟩
    have hspCallMem : Memory.space ((a.wrap inner).heap vM).call.mem = Memory.space a.caller.mem := by
      have s1 : Memory.space (OpenEntry.callMem inner true) = Memory.space inner.mem :=
        (StackWords.save_kept inner (OpenEntry.callSpills inner true) inner.mem).space
      have s2 : Memory.space inner.mem = Memory.space m := by
        rw [child.mem]
        exact (KeptBytes.store _ _ _).space.trans (KeptBytes.store _ _ _).space
      exact s1.trans (s2.trans (openSpace rep).1)
    have hcurM : mM.store.current = some l.tid := by
      have hk := hheapM.frame.kernel.field_eq KernelData.current (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      have c1 : (OpenEntry.callMem inner true).current = inner.mem.current := by
        unfold OpenEntry.callMem
        obtain ⟨_, h⟩ := (StackWords.save_kept inner (OpenEntry.callSpills inner true) inner.mem).eq; rw [h]
      have c2 : inner.mem.current = m.current := by
        rw [child.mem]; unfold Fopen.childMem Fopen.spilled
        obtain ⟨_, h1⟩ := (KeptBytes.store (memStore m (Llama2c.word v 4 - 8) Fopen.normPC)
          (StackWords.slot a.caller 6) Fopen.childPC).eq
        obtain ⟨_, h2⟩ := (KeptBytes.store m (Llama2c.word v 4 - 8) Fopen.normPC).eq
        rw [h1, h2]
      exact hk.trans (c1.trans (c2.trans (openSpace rep).2))
    refine ⟨?_, expiredNoKvm hexp hspNom.2.1, ?_⟩
    · rw [hspMid, hspNom.1]
      exact (heapPost_header_eq env old hheapM).trans (by rw [hspCallMem])
    · exact (timers_current_eq hexp).trans (hspNom.2.2.trans hcurM)
  cases post.2.2 with
  | denied rep _ _ _ _ _ _ _ =>
    obtain rfl := List.mem_singleton.mp hmem
    obtain ⟨_, _, b | m | p | u⟩ := hrep.returnedAtSite
    · have h := completed_number_eq_of_callReplied rep.completed b; simp [Brk.number] at h
    · have h := completed_number_eq_of_callReplied rep.completed m; simp [Mmap.number] at h
    · have h := completed_number_eq_of_callReplied rep.completed p; simp [Mprotect.number] at h
    · have h := completed_number_eq_of_callReplied rep.completed u; simp [Munmap.number] at h
  | opened rep _ child fdPost _ _ exp =>
    have hspO : Memory.space o.store = Memory.space _ := congrArg (·.getD {}) exp.memory.1
    rw [hspO]; exact (fdopenSpace rep child fdPost).1
  | @failed _ _ _ _ _ _ close _ rep _ child fdPost _ closed _ exp =>
    have ⟨hfd400, hnkMid, hcurMid⟩ := fdopenSpace rep child fdPost
    obtain ⟨argsC, kC, _, effC, phC⟩ := closed.effect
    obtain ⟨stC, expC, phB⟩ := closed.before
    have hcurStC : stC.current = some l.tid := (timers_current_eq expC).trans hcurMid
    have hcurCl : close.1.external.current = some l.tid := phB.current.trans hcurStC
    have hnkCl : NoKvm close.1.external := phB.noKvm (expiredNoKvm expC hnkMid)
    obtain ⟨hcurK, htasksK, hspacesK, _⟩ := effC.kept hnkCl
    have hcurKC : kC.current = some l.tid := hcurK.trans hcurCl
    have hspO : Memory.space o.store = Memory.space _ := congrArg (·.getD {}) exp.memory.1
    have hspNom : Memory.space _ = Memory.space kC := congrArg (·.getD {}) (phC.memory hcurKC).1
    have hspK : Memory.space kC = Memory.space close.1.external := by
      have hsel : kC.currentTask? = close.1.external.currentTask? := by
        unfold KernelData.currentTask? KernelData.task?; rw [hcurK, htasksK]
      have hcs : kC.currentSpace? = close.1.external.currentSpace? := by
        unfold KernelData.currentSpace? KernelData.space?; rw [hsel, hspacesK]
      exact congrArg (·.getD {}) hcs
    have hspCl : Memory.space close.1.external = Memory.space stC :=
      congrArg (·.getD {}) (phB.memory hcurStC).1
    have hspSt : Memory.space stC = Memory.space _ := congrArg (·.getD {}) expC.memory.1
    rw [hspO, hspNom, hspK, hspCl, hspSt]
    exact hfd400

private theorem header_mapped_of_heapReply {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {outer : List (Frame KernelData)} {k' : Nat} {acc' : List (KernelState × Decision)}
    {y z : VM.State image} {uZ : Thread KernelData} {answers : List Syscalls.Answer}
    {entryMem : KernelData}
    (walkZ : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c outer) k' acc' uZ)
    (hmemZ : (y.machine, Decision.reply answers) ∈ acc')
    (agZ : Agrees instrs.lifting z) (runZ : Running z l.tid uZ) (onlyZ : OnlyTask z.machine l.tid)
    (liteZ : LiteFacts z.machine)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReplyLite : ∀ {o rs}, S.post c o rs → ∀ {f site cont stack regs x' z' ans' u'},
      (x'.machine, Decision.reply ans') ∈ rs →
      Agrees instrs.lifting x' → PendingCall x' l.tid f site cont stack regs →
      LiteFacts x'.machine → (linuxUserVM image instrs.knows).step x' (.reply ans') = .next z' [] →
      Running z' l.tid u' →
      LiteFacts z'.machine ∧ HeapMemStep x'.machine.external z'.machine.external ∧
        NoNewNone x'.machine.external z'.machine.external)
    (h400 : (Memory.space entryMem).mapping? 0x400 ≠ none)
    (halloc : ∀ x p off, Memory.location (Memory.space entryMem) x = some (p, off) →
      p < entryMem.backing.nextPage)
    (hnp : entryMem.backing.nextPage ≤ z.machine.external.backing.nextPage)
    (headerPost : ∀ {o rs}, S.post c o rs → (y.machine, Decision.reply answers) ∈ rs →
      (Memory.space o.store).mapping? 0x400 = (Memory.space entryMem).mapping? 0x400) :
    (Memory.space z.machine.external).mapping? 0x400 ≠ none := by
  intro hnone
  cases hmap₀ : (Memory.space entryMem).mapping? 0x400 with
  | none => exact h400 hmap₀
  | some mp₀ =>
    obtain ⟨o, rs, post, hpre, hmsZO, hnnZO⟩ :=
      complete_prefix_memStep walkZ agZ runZ onlyZ liteZ noExit stepReplyLite
    have hmapO := (headerPost post (hpre.subset hmemZ)).trans hmap₀
    cases hbk₀ : mp₀.backing with
    | none =>
      obtain ⟨old, hold, _⟩ := hnnZO 0x400 mp₀ hmapO hbk₀
      rw [hnone] at hold; cases hold
    | some p₀ =>
      have hmAt : (Memory.space entryMem).mappingAt? 0x400000 = some mp₀ := by
        simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hmap₀
      have hloc : Memory.location (Memory.space entryMem) 0x400000 = some (p₀, 0) := by
        simp [Memory.location, AddressSpace.resolve, hmAt, hbk₀, BackingStore.pageSize]
      have hlt₀ : p₀ < entryMem.backing.nextPage := halloc 0x400000 p₀ 0 hloc
      have hfreshZ : FreshAt400 p₀ z.machine.external :=
        ⟨Nat.lt_of_lt_of_le hlt₀ hnp, fun _ _ hm => by rw [hnone] at hm; cases hm⟩
      have hfreshO := hmsZO.preserves_freshAt400 hfreshZ
      have hlt := hfreshO.2 mp₀ p₀ hmapO hbk₀
      omega

private theorem heapReply_facts {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {outer : List (Frame KernelData)} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs}
    {y z : VM.State image} {answers : List Syscalls.Answer} {uZ : Thread KernelData}
    {sel : Option Tid} {k' : Nat} {acc' : List (KernelState × Decision)} {entryMem : KernelData}
    (agY : Agrees instrs.lifting y) (pend : PendingCall y l.tid f site cont stack regs)
    (facts : Facts l y.machine) (reply : HeapReply sel (y.machine, .reply answers))
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (agZ : Agrees instrs.lifting z) (runZ : Running z l.tid uZ) (onlyZ : OnlyTask z.machine l.tid)
    (walkZ : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c outer) k' acc' uZ)
    (hmemZ : (y.machine, Decision.reply answers) ∈ acc')
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReplyLite : ∀ {o rs}, S.post c o rs → ∀ {f' site' cont' stack' regs' x' z' ans' u'},
      (x'.machine, Decision.reply ans') ∈ rs →
      Agrees instrs.lifting x' → PendingCall x' l.tid f' site' cont' stack' regs' →
      LiteFacts x'.machine → (linuxUserVM image instrs.knows).step x' (.reply ans') = .next z' [] →
      Running z' l.tid u' →
      LiteFacts z'.machine ∧ HeapMemStep x'.machine.external z'.machine.external ∧
        NoNewNone x'.machine.external z'.machine.external)
    (h400 : (Memory.space entryMem).mapping? 0x400 ≠ none)
    (halloc : ∀ x p off, Memory.location (Memory.space entryMem) x = some (p, off) →
      p < entryMem.backing.nextPage)
    (hnpY : entryMem.backing.nextPage ≤ y.machine.external.backing.nextPage)
    (headerPost : ∀ {o rs}, S.post c o rs → (y.machine, Decision.reply answers) ∈ rs →
      (Memory.space o.store).mapping? 0x400 = (Memory.space entryMem).mapping? 0x400) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  have sf : SpaceFacts l.ports.model y.machine.external :=
    (AllocatorReplies.PhysicalFacts.entry safe pipe kf.toKernelStore pend.current).space
  obtain ⟨mp, upd, apart, safeZ, pipeZ, msYZ, hasSpZ⟩ :=
    heapReplyCore agY pend safe pipe sf kf.filesApart kf.quiet.current kf.noKvm reply go runZ
  have hliteZ : LiteFacts z.machine := by
    have hnoKvmZ : NoKvm z.machine.external := by
      obtain ⟨t_, ph_, _, eq_⟩ := mp
      exact ⟨fun id d hd => kf.noKvm.files id d (by
        have hopen : z.machine.external.openFiles = y.machine.external.openFiles := by
          simpa [KernelData.setTask] using congrArg KernelData.openFiles eq_
        rwa [← hopen]), by
        have hvms : z.machine.external.drivers = y.machine.external.drivers := by
          simpa [KernelData.setTask] using congrArg KernelData.drivers eq_
        rw [hvms]; exact kf.noKvm.vms⟩
    have hquietZ : Quiet z.machine.external := by
      obtain ⟨t_, ph_, found_, eq_⟩ := mp
      have htasks : z.machine.external.tasks = (y.machine.external.setTask l.tid { t_ with phase := ph_ }).tasks := by
        simpa using congrArg KernelData.tasks eq_
      exact (kf.quiet.setTask l.tid ((kf.quiet l.tid t_ found_).withPhase ph_)).of_tasks htasks
    exact ⟨upd.ordered, hnoKvmZ, hquietZ⟩
  have hhdr : (Memory.space z.machine.external).mapping? 0x400 ≠ none :=
    header_mapped_of_heapReply walkZ hmemZ agZ runZ onlyZ hliteZ noExit stepReplyLite
      h400 halloc (Nat.le_trans hnpY msYZ.nextPage) headerPost
  have hlowZ : LaunchState.LowPages (Memory.space z.machine.external) :=
    ⟨hhdr, msYZ.preserves_nonStack kf.low.nonStack⟩
  exact ⟨safeZ, pipeZ, kernelFacts_of_memoryPhase kf pend.current mp upd apart hasSpZ hlowZ⟩

private theorem interior_nextPage_mono {C : Interior.Closure} {l : Launch}
    {S : CallsSpec false} {c : S.Ctx} {ds : List Decision}
    {x : VM.State image} {outer : List (Frame KernelData)} {k0 : Nat}
    (w : Walked C l ds x outer)
    (ranked : GenericRankedReturnLogged l ds x outer S c)
    (rank0 : ScopedRank l S c outer k0 [] x)
    (lite0 : LiteFacts x.machine)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReplyLite : ∀ {o rs}, S.post c o rs → ∀ {f site cont stack regs y z answers u'},
      (y.machine, Decision.reply answers) ∈ rs →
      Agrees instrs.lifting y → PendingCall y l.tid f site cont stack regs →
      LiteFacts y.machine → (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u' →
      LiteFacts z.machine ∧ HeapMemStep y.machine.external z.machine.external ∧
        NoNewNone y.machine.external z.machine.external) :
    ∀ {now y}, AllocatorInterior l instrs ds x outer now y →
      LiteFacts y.machine ∧ HeapMemStep x.machine.external y.machine.external ∧
      ∃ k acc, NativeReplies l ds now acc ∧ ScopedRank l S c outer k acc y := by
  intro now y inside
  induction inside with
  | entryState _ _ => exact ⟨lite0, .refl _, k0, [], .start, rank0⟩
  | @step prev y0 z d prior before go ih =>
    obtain ⟨liteY, msY, k, acc, log, rank⟩ := ih
    have cfY := w.callFacts prior
    cases rank with
    | @running n _ _ u ag run only suffix =>
      cases d with
      | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
      | schedule chosen =>
        obtain ⟨task, found, user⟩ := run.user
        by_cases htid : chosen = l.tid
        · subst chosen; rw [ag.schedule_current run.current found (.inl user)] at go; cases go
          exact ⟨liteY, msY, n + 1, acc, log.step (.schedule l.tid), .running ag run only suffix⟩
        · have absent : y0.machine.external.task? chosen = none := by
            cases h : y0.machine.external.task? chosen with
            | none => rfl
            | some _ => exact (htid (only _ _ h)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; cases go
      | trigger file answers =>
        rcases ag.trigger_every file answers with reject | ⟨_, st, dl, tm, _, _, _, fired, _⟩
        · rw [reject] at go; cases go
        have go' := go
        rw [fired] at go; cases go
        exact ⟨⟨liteY.ordered, noKvm_expiredKernel liteY.noKvm file st dl tm,
            quiet_expiredKernel liteY.quiet file st dl tm⟩,
          msY.trans (HeapMemStep.of_space_eq rfl (Nat.le_refl _)),
          n + 1, acc, log.step (.trigger file answers),
          ScopedRank.expiryLogged ranked prior log (.running ag run only suffix) go'⟩
      | run input =>
        cases suffix with
        | stop endAt =>
          rcases endAt.returnOrStop with ⟨o, _, ret, _, _⟩ | ⟨_, rs, exit, _⟩
          · exact (before ⟨input, _, o, rfl, run, ret⟩).elim
          · exact (noExit _ rs exit).elim
        | step next tail =>
          obtain ⟨z', hgo, run', ag'⟩ := instrs.run_step next ag run input
          rcases ag.lone_running instrs run only next (.run input) with bad | ⟨bad, _⟩ |
            ⟨_, z'', eqn, step, hr, ha, solo, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
          · rw [hgo] at bad; cases bad
          · cases bad
          · cases eqn; rw [go] at step; cases step; rw [go] at hgo; cases hgo
            have hst := thread_step_store next
            have hnp := Llama2c.Main.BuildTokenizerSampler.threadNextPage next
            rw [(running_relation ag run).store, (running_relation ha hr).store] at hst hnp
            have hsp : Memory.space z.machine.external = Memory.space y0.machine.external := by rw [hst]; rfl
            exact ⟨⟨hsp.symm ▸ liteY.ordered,
                by rw [hst]; exact ⟨liteY.noKvm.files, liteY.noKvm.vms⟩,
                by rw [hst]; exact fun t_ task_ h_ => liteY.quiet t_ task_ h_⟩,
              msY.trans (HeapMemStep.of_space_eq hsp (Nat.le_of_eq hnp.symm)),
              _, acc, log.step (.run input), .running ha hr solo tail⟩
          all_goals cases bad
        | call P keeps next syscall ready reply tail =>
          obtain ⟨z', hgo, ag', phase, regs, pending, num, live⟩ := ag.run_call instrs run next syscall input
          rw [go] at hgo; cases hgo
          obtain ⟨task, hit, user⟩ := run.user
          have store := ((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2
          have atCall : CallAt instrs.lifting l.tid _ _ _ _ _ _ P z regs y0.machine.external :=
            ⟨ag', pending, num, live, TaskAlone.phaseChanged only phase, store ▸ ready, phase⟩
          have hspZ : Memory.space z.machine.external = Memory.space y0.machine.external :=
            congrArg (·.getD {}) (phase.memory run.current).1
          have msPhase := HeapMemStep.of_phase run.current phase
          obtain ⟨t0, ph0, found0, _, _, hz⟩ := phase
          exact ⟨⟨hspZ.symm ▸ liteY.ordered, by rw [hz]; exact ⟨liteY.noKvm.files, liteY.noKvm.vms⟩,
              by rw [hz]; exact liteY.quiet.setTask l.tid ((liteY.quiet l.tid t0 found0).withPhase ph0)⟩,
            msY.trans msPhase, _, acc, log.step (.run input), .pending keeps atCall reply tail⟩
      | reply answers =>
        obtain ⟨task, found, user⟩ := run.user
        rw [vm_reject (engine_reply_user answers run.current found user)] at go; cases go
      | resume target answers =>
        obtain ⟨task, found, user⟩ := run.user
        have hnotBl : ∀ t, y0.machine.external.task? target = some t →
            ∀ e wait, t.phase ≠ .blocked e wait := by
          intro t ht e wait hbl
          have heq := only target t ht
          subst target
          obtain rfl := Option.some.inj (ht.symm.trans found)
          rw [user] at hbl; cases hbl
        rw [vm_reject (engine_resume_notBlocked target answers hnotBl)] at go; cases go
      | reapExternal pid =>
        rw [vm_reject (engine_reap_noExternalZombie pid cfY.zombies)] at go; cases go
      | network id ev =>
        rw [vm_reject (engine_network_absent id ev (cfY.socketAbsent id))] at go; cases go
    | @pending n _ _ _ _ _ _ _ _ _ _ _ keeps call every tail =>
      rcases call.pending.any call.agrees d with rej | ⟨rfl, sched⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, _⟩
      · rw [rej] at go; cases go
      · rw [sched] at go; cases go
        exact ⟨liteY, msY, n + 2, acc, log.step (.schedule l.tid), .pending keeps call every tail⟩
      · have rankP : ScopedRank l S c outer (n + 2) acc y0 := .pending keeps call every tail
        obtain ⟨_, uZ, runZ, onlyZ, agZ, _, walkZ⟩ := rankReply rankP go
        obtain ⟨o, rs, post, hmem⟩ := rankReplyPost noExit rankP go
        have ⟨liteZ, msYZ, _⟩ := stepReplyLite post hmem call.agrees call.pending liteY go runZ
        have hlogZ : NativeReplies l ds (prev ++ [.reply answers]) (acc ++ ReplyHistory y0.machine (.reply answers)) := by
          have h := log.step (.reply answers)
          rwa [replyAfter, prior.physical.2] at h
        exact ⟨liteZ, msY.trans msYZ, _, _, hlogZ, .running agZ runZ onlyZ walkZ⟩
      · rcases call.agrees.trigger_every file answers with reject | ⟨_, st, dl, tm, _, _, _, fired, _⟩
        · rw [reject] at go; cases go
        have go' := go
        rw [fired] at go; cases go
        exact ⟨⟨liteY.ordered, noKvm_expiredKernel liteY.noKvm file st dl tm,
            quiet_expiredKernel liteY.quiet file st dl tm⟩,
          msY.trans (HeapMemStep.of_space_eq rfl (Nat.le_refl _)),
          n + 2, acc, log.step (.trigger file answers),
          ScopedRank.expiryLogged ranked prior log (.pending keeps call every tail) go'⟩
      · rw [vm_reject (engine_reap_noExternalZombie pid cfY.zombies)] at go; cases go
      · rw [vm_reject (engine_network_absent id ev (cfY.socketAbsent id))] at go; cases go
      · exact (engine_externalPipeEnd_ne_next (step_next go).1).elim

/-! ## 6. `stepInv`, `PipeRow`, `Observed`, and `replyArmed` for `fopen` -/

private theorem callOk_v5 {tid s c} (h : Spec.Llama2c.TtyCallOk tid s c) :
    Spec.Llama2c.CallOk tid s c := by
  refine ⟨h.1, ?_, h.2.2⟩
  have ha := h.2.1
  by_cases h8 : c.number = 8
  · rw [h8] at ha ⊢
    change (c.arguments.arg1 == 3 && c.arguments.arg2 == 0 &&
      (c.arguments.arg3 == 1 || c.arguments.arg3 == 2)) = true at ha
    change ((c.arguments.arg1 == 3 && c.arguments.arg2 == 0 &&
      (c.arguments.arg3 == 1 || c.arguments.arg3 == 2)) ||
      (c.arguments.arg1 == 0 && c.arguments.arg3 == 1)) = true
    rw [ha]; rfl
  · unfold Spec.Llama2c.ttyArgsOk at ha
    unfold Spec.Llama2c.argsOk
    change (if c.number = 0 then _ else if c.number = 1 then _ else if c.number = 2 then _
      else if c.number = 3 then _ else if c.number = 8 then _ else _) = true at ha
    change (if c.number = 0 then _ else if c.number = 1 then _ else if c.number = 2 then _
      else if c.number = 3 then _ else if c.number = 8 then _ else _) = true
    simp only [h8, ↓reduceIte] at ha ⊢
    exact ha

private theorem not_pipeCall_of_number {e : SyscallEntry}
    (hne : pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
      pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev) :
    ¬ PipeCall e := by
  rintro (⟨h | h, _⟩ | h | h)
  · exact hne.1 h
  · exact hne.2.1 h
  · exact hne.2.2.1 h
  · exact hne.2.2.2 h

private theorem pipeNumber_ne_of_heapReply {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y : VM.State image}
    {answers : List Syscalls.Answer} {t : Task} {e : SyscallEntry} {sel : Option Tid}
    (pend : PendingCall y l.tid f site cont stack regs)
    (ht : y.machine.external.task? l.tid = some t) (hph : t.phase = .syscall e)
    (hr : HeapReply sel (y.machine, .reply answers)) :
    pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
      pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
  obtain ⟨_, _, b | m | p | u⟩ := hr.returnedAtSite
  all_goals
    obtain ⟨_, _, ⟨tid', ref, look, hn, _⟩, _, heq, _⟩ := ‹Musl.CallReplied _ _ _ _ _ _›
    cases heq
    obtain rfl := Option.some.inj (pend.current.symm.trans ref.selected)
    obtain ⟨r, look', _, hentry⟩ := pendingSyscall?_of pend.current ht hph
    obtain rfl := Option.some.inj (look'.symm.trans look)
    rw [hentry, syscallNumber_eq] at hn
    have hpn : pipeNumber e = (e.context.get .rax &&& 0xffffffff).toNat := rfl
    rw [hpn, hn]
    decide

/-- The pending call inside `fopen` is not a `read`, `readv`, `write` or `writev`. -/
theorem fopen_pendingNumber {l : Launch} {a : Fopen.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (kf : KernelFacts l y.machine) {t : Task} {e : SyscallEntry}
    (ht : y.machine.external.task? l.tid = some t) (hph : t.phase = .syscall e) :
    pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
      pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
  cases rank with
  | running _ run _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    rw [found] at ht; cases ht; rw [user] at hph; cases hph
  | pending keeps call every tail =>
    obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
    have rankP : ScopedRank l (Fopen.timerSpec l.tid) a outer _ acc y := .pending keeps call every tail
    obtain ⟨o, rs, post, hmem⟩ := rankReplyPost (S := Fopen.timerSpec l.tid) (fun _ _ h => h.elim) rankP go
    have hnumNe : pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
        pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
      have fromComp {n arg res} (hc : CallRecord.Completed l.tid n arg res (y.machine, .reply answers))
          (hn : n ≠ SYS_read ∧ n ≠ SYS_readv ∧ n ≠ SYS_write ∧ n ≠ SYS_writev) :
          pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
          pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
        obtain ⟨_, c, heq, hcomp, _, hcn, _, _⟩ := hc; cases heq
        obtain ⟨hce, _⟩ := completedSyscall_extract call.pending kf.quiet.current ht hph hcomp
        rw [show pipeNumber e = n from hce.symm.trans hcn]; exact hn
      cases post.2.2 with
      | denied rep _ _ _ _ _ _ _ =>
        obtain rfl := List.mem_singleton.mp hmem
        exact fromComp rep.completed (by decide)
      | opened rep _ _ fdPost _ _ _ =>
        rcases List.mem_cons.mp hmem with rfl | hfd
        · exact fromComp rep.completed (by decide)
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact pipeNumber_ne_of_heapReply call.pending ht hph (actual.2.1.replies _ hfd)
      | failed rep _ _ fdPost _ closed _ _ =>
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact fromComp rep.completed (by decide)
        · rcases List.mem_append.mp hrest with hfd | hcl
          · obtain ⟨_, actual, _, _⟩ := fdPost
            exact pipeNumber_ne_of_heapReply call.pending ht hph (actual.2.1.replies _ hfd)
          · obtain rfl := List.mem_singleton.mp hcl
            exact fromComp closed.completed (by decide)
    exact hnumNe

theorem fopen_pipes {l : Launch} {a : Fopen.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (pipe : PipeFrame l y.machine) (kf : KernelFacts l y.machine) :
    PipeRow l y.machine := by
  cases rank with
  | running _ run _ _ => exact PipeRow.ofUser pipe run.user
  | pending keeps call every tail =>
    refine ⟨pipe, fun e ⟨_, ⟨t, ht, hph⟩, hpc⟩ => ?_⟩
    exact (not_pipeCall_of_number
      (fopen_pendingNumber (.pending keeps call every tail) kf ht hph) hpc).elim

/-- No pending call inside `fopen` is a `read` or `readv`. -/
theorem fopen_reads {l : Launch} {a : Fopen.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (pipe : PipeFrame l y.machine) (kf : KernelFacts l y.machine) :
    PendingReadOpen y.machine l.tid :=
  PendingReadOpen.of_pipeFrame_other pipe fun _ ⟨_, ht, hph⟩ _ =>
    have ne := fopen_pendingNumber rank kf ht hph
    ⟨ne.1, ne.2.1⟩

/-- A pending call inside `fopen` meets the rules: it is the `open`, the allocator's memory call or
    the failure path's `close`, each recorded by the contract's post. -/
theorem fopen_calls {l : Launch} {a : Fopen.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (kf : KernelFacts l y.machine) :
    PendingCallAllowed y.machine l.tid := by
  cases rank with
  | running _ run _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingCallAllowed.of_user found user
  | pending keeps call every tail =>
    obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
    obtain ⟨o, rs, post, hmem⟩ :=
      rankReplyPost (S := Fopen.timerSpec l.tid) (fun _ _ h => h.elim) (.pending keeps call every tail) go
    have record := fun {n arg res} (hc : CallRecord.Completed l.tid n arg res (y.machine, .reply answers)) =>
      pendingCallAllowed_of_record kf.quiet.current hc
    cases post.2.2 with
    | denied rep _ _ _ _ _ _ _ =>
      obtain rfl := List.mem_singleton.mp hmem
      exact record rep.completed
    | opened rep _ _ fdPost _ _ _ =>
      rcases List.mem_cons.mp hmem with rfl | hfd
      · exact record rep.completed
      · obtain ⟨_, actual, _, _⟩ := fdPost
        exact BuildTokenizerSampler.heapReplyCalls (actual.2.1.replies _ hfd)
    | failed rep _ _ fdPost _ closed _ _ =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact record rep.completed
      · rcases List.mem_append.mp hrest with hfd | hcl
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact BuildTokenizerSampler.heapReplyCalls (actual.2.1.replies _ hfd)
        · obtain rfl := List.mem_singleton.mp hcl
          exact record closed.completed

theorem fopen_stepInv {l : Launch} {a : Fopen.Context} {v : Regs} {ds : List Decision}
    {x : VM.State image} {t0 : Thread KernelData} {outer : List (Frame KernelData)} {p : List Decision}
    {y z : VM.State image} {d : Decision} {k : Nat} {acc : List (KernelState × Decision)}
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (enter : Thread.enterFn image "fopen" v x.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting x) (run0 : Running x l.tid t0) (only0 : OnlyTask x.machine l.tid)
    (w : Walked fopenClosure l ds x outer)
    (ranked : GenericRankedReturnLogged l ds x outer (Fopen.timerSpec l.tid) a)
    (env : a.E = heapEnv l) (inv0 : HeapInv (heapEnv l) x.machine.external a.H)
    (kf0 : KernelFacts l x.machine) (preEq : a.caller.mem = x.machine.external)
    (readyA : Fopen.TimerReady a)
    (hinode : a.inode = l.ports.model ∨ a.inode = l.ports.tokenizer)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (facts : Facts l y.machine)
    (retOk : ∀ {t out}, Running y l.tid t → ReturnThread image outer out t → ∃ v, Thread.ret image outer out = .next v)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  obtain ⟨k0, contractAt⟩ := fopenTimerContract l.tid 0
  obtain ⟨t', enter', body⟩ := contractAt a v x.machine.external (Nat.le_refl 0) pre outer
  obtain rfl := Option.some.inj (enter.symm.trans enter')
  obtain ⟨_, progress, _, start_⟩ := body instrs.knows instrs.lifting l.tid run0.current only0 _ ReplyHistory []
  have rank0 : ScopedRank l (Fopen.timerSpec l.tid) a outer (k0 + 1) [] x :=
    .running ag0 run0 only0 (progress.callSteps k0 [] t0 start_)
  have stepReplyLite : ∀ {o rs}, (Fopen.timerSpec l.tid).post a o rs →
      ∀ {f site cont stack regs x' z' ans' u'},
        (x'.machine, Decision.reply ans') ∈ rs →
        Agrees instrs.lifting x' → PendingCall x' l.tid f site cont stack regs →
        LiteFacts x'.machine → (linuxUserVM image instrs.knows).step x' (.reply ans') = .next z' [] →
        Running z' l.tid u' →
        LiteFacts z'.machine ∧ HeapMemStep x'.machine.external z'.machine.external ∧
          NoNewNone x'.machine.external z'.machine.external := by
    intro o rs post f site cont stack regs x' z' ans' u' hmem agX pend liteX goX runX
    cases post.2.2 with
    | denied rep _ _ _ _ _ _ _ =>
      obtain rfl := List.mem_singleton.mp hmem
      exact liteFacts_openReply readyA pend liteX goX rep
    | opened rep _ _ fdPost _ _ _ =>
      rcases List.mem_cons.mp hmem with rfl | hfd
      · exact liteFacts_openReply readyA pend liteX goX rep
      · obtain ⟨_, actual, _, _⟩ := fdPost
        exact liteFacts_heapReply agX pend liteX (actual.2.1.replies _ hfd) goX runX
    | failed rep _ _ fdPost _ closed _ _ =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact liteFacts_openReply readyA pend liteX goX rep
      · rcases List.mem_append.mp hrest with hfd | hcl
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact liteFacts_heapReply agX pend liteX (actual.2.1.replies _ hfd) goX runX
        · obtain rfl := List.mem_singleton.mp hcl
          obtain ⟨arg0, k0, harg0, heff0, _⟩ := closed.effect
          exact liteFacts_closeReply pend liteX goX (harg0.symm ▸ closed.completed) heff0
  cases d with
  | reply answers =>
    obtain ⟨_, uZ, runZ, onlyZ, agZ, _, walkZ⟩ := rankReply rank go
    obtain ⟨o, rs, post, hmem⟩ := rankReplyPost (S := Fopen.timerSpec l.tid) (fun _ _ h => h.elim) rank go
    cases rank with
    | running _ run _ _ =>
      obtain ⟨t_, f_, u_⟩ := run.user
      rw [vm_reject (engine_reply_user answers run.current f_ u_)] at go; cases go
    | pending _ call _ _ =>
      have hmemZ : (y.machine, Decision.reply answers) ∈ acc ++ ReplyHistory y.machine (.reply answers) := by
        simp [ReplyHistory]
      have lite0 : LiteFacts x.machine := by
        obtain ⟨sp, found, hok⟩ := kf0.space
        exact ⟨by simpa only [Memory.space, found, Option.getD_some, Basic.Space.RegionsOk] using hok,
          kf0.noKvm, kf0.quiet⟩
      have hnpY : x.machine.external.backing.nextPage ≤ y.machine.external.backing.nextPage :=
        (interior_nextPage_mono w ranked rank0 lite0 (fun _ _ h => h.elim) stepReplyLite inside).2.1.nextPage
      have oldWF : HeapWF a.E a.H := env.symm ▸ inv0.1
      cases post.2.2 with
      | denied rep _ _ _ _ _ _ _ =>
        obtain rfl := List.mem_singleton.mp hmem
        exact (openReply_facts readyA hinode call.pending facts go runZ rep).1
      | opened rep _ _ fdPost _ _ _ =>
        rcases List.mem_cons.mp hmem with rfl | hfd
        · exact (openReply_facts readyA hinode call.pending facts go runZ rep).1
        · obtain ⟨_, actual, _, _⟩ := fdPost
          have hrep := actual.2.1.replies _ hfd
          exact heapReply_facts call.agrees call.pending facts hrep go agZ runZ onlyZ walkZ hmemZ
            (fun _ _ h => h.elim) stepReplyLite kf0.low.header kf0.allocatedMappings hnpY (fun post' hmem' => by
              rw [← preEq]; exact fopen_heap_header_eq env oldWF post' hmem' hrep)
      | failed rep _ _ fdPost _ closed _ _ =>
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact (openReply_facts readyA hinode call.pending facts go runZ rep).1
        · rcases List.mem_append.mp hrest with hfd | hcl
          · obtain ⟨_, actual, _, _⟩ := fdPost
            have hrep := actual.2.1.replies _ hfd
            exact heapReply_facts call.agrees call.pending facts hrep go agZ runZ onlyZ walkZ hmemZ
              (fun _ _ h => h.elim) stepReplyLite kf0.low.header kf0.allocatedMappings hnpY (fun post' hmem' => by
                rw [← preEq]; exact fopen_heap_header_eq env oldWF post' hmem' hrep)
          · obtain rfl := List.mem_singleton.mp hcl
            obtain ⟨arg0, k0_, harg0, heff0, _⟩ := closed.effect
            obtain ⟨nom, hnom, hexp, _⟩ := fdPost
            obtain ⟨stC, expC, phB⟩ := closed.before
            have hdesc := descriptorIs_of_timers_phase hnom.2.2.1 (timersExpired_trans hexp expC) phB call.pending.current
            have hfd32 : (arg0.arg1.setWidth 32).toNat = a.kind.fd := by
              rw [harg0]
              cases ht : a.token <;> simp [ht, Fopen.Context.kind, Fopen.fd, FileKind.fd]
            have hge3 : 3 ≤ (arg0.arg1.setWidth 32).toNat := by
              rw [hfd32]
              cases ht : a.token <;> simp [ht, Fopen.Context.kind, FileKind.fd]
            exact (closeReply_facts call.pending facts go runZ (harg0.symm ▸ closed.completed) hge3
              (hfd32.symm ▸ hdesc) heff0).1
  | _ => exact rankStep fopenClosureWrites w inside rank (fun _ _ h => h.elim) facts retOk (by intro _ h; cases h) go

theorem fopen_replyArmed {l : Launch} {a : Fopen.Context} {outer : List (Frame KernelData)}
    {y z : VM.State image} {ans : List Syscalls.Answer} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply ans) = .next z []) :
    armedCount z.machine.external ≤ armedCount y.machine.external :=
  rankReplyArmed rank go

theorem fopen_observeOther {l : Launch} {a : Fopen.Context} {ds : List Decision}
    {x : VM.State image} {outer : List (Frame KernelData)} {p : List Decision}
    {y z : VM.State image} {d : Decision} {k : Nat} {acc : List (KernelState × Decision)}
    (walk : Walked fopenClosure l ds x outer)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (rank : ScopedRank l (Fopen.timerSpec l.tid) a outer k acc y)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Observed l y.machine d := by
  cases d with
  | run input => exact fopenRunObserved walk inside go
  | reply answers =>
    obtain ⟨o, rs, post, hmem⟩ := rankReplyPost (S := Fopen.timerSpec l.tid) (fun _ _ h => h.elim) rank go
    refine ⟨?_, by simp [Composition.decodeAt]⟩
    intro q hq
    simp only [Composition.callAt] at hq
    cases hc : Ladder.completedSyscall Spec.P y.machine answers with
    | none => rw [hc] at hq; cases hq
    | some c =>
      rw [hc] at hq
      obtain rfl := List.mem_singleton.mp hq
      cases post.2.2 with
      | denied rep _ _ _ _ _ _ _ =>
        obtain rfl := List.mem_singleton.mp hmem
        exact callOk_v5 (rep.completed.recorded answers rfl c hc).1
      | opened rep _ _ fdPost _ _ _ =>
        rcases List.mem_cons.mp hmem with rfl | hfd
        · exact callOk_v5 (rep.completed.recorded answers rfl c hc).1
        · obtain ⟨_, actual, _, _⟩ := fdPost
          exact callOk_v5 (actual.2.1.allowed _ hfd answers rfl c hc).1
      | failed rep _ _ fdPost _ closed _ _ =>
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact callOk_v5 (rep.completed.recorded answers rfl c hc).1
        · rcases List.mem_append.mp hrest with hfd | hcl
          · obtain ⟨_, actual, _, _⟩ := fdPost
            exact callOk_v5 (actual.2.1.allowed _ hfd answers rfl c hc).1
          · obtain rfl := List.mem_singleton.mp hcl
            exact callOk_v5 (closed.completed.recorded answers rfl c hc).1
  | schedule _ | trigger _ _ | resume _ _ | reapExternal _ | network _ _ | externalPipeEnd _ =>
    exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations.FopenReplies
