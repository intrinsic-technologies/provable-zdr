import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations.Walk
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.Musl.Stdio.FopenVM

namespace ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.CallLegs Composition.Concrete Img Musl.Stdio Musl.Stdio.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open CheckpointWalkStep CheckpointOffsetFacts CheckpointSeekReply CheckpointCallTrace
open Mallocng.ScratchDepth.Interior

private theorem ftCompare (a b : FileTableId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [ftCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

/-- Recover the classified `open` reply packet from the singleton reply trace. -/
theorem replyOfRank {l : Launch} {c : Regs × KernelData} {v m}
    {outer k acc y z answers}
    (pre : openSpec.pre c v m)
    (env : OpenEntry.KernelRoom c.2 (word c.1 7) false)
    (fs : c.2.fileSystem = l.initial.external.fileSystem)
    (flags : word c.1 6 = 0)
    (apart : Apart c.2 (word c.1 7) 8 (Musl.wrapperFrame c.1 Musl.openDepth).1 Musl.openDepth)
    (rank : ScopedRank l openSpec c outer k acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z []) :
    Packet l c (y.machine, .reply answers) := by
  obtain ⟨_, _, ⟨_, post, _, _⟩, mem⟩ := rankReplyPost (S := openSpec) (fun _ _ h => h) rank go
  exact classify pre post env fs flags apart mem

private theorem returnedFacts {l : Launch} {s : KernelState} {value : BitVec 64} {dst : KernelData}
    (facts : Facts l s) (cur : s.external.current = some l.tid)
    (ret : OpenEntry.Returned s.external false l.ports.model l.ports.tokenizer value dst) :
    Facts l { s with external := dst } := by
  have armed : armedCount dst = armedCount s.external := Fopen.openArmedCount ret
  rcases ret with ⟨_, _, rfl⟩ | ⟨_, _, _, task, ht, rfl⟩
  · exact facts
  · obtain ⟨safe, pipe, kf⟩ := facts
    simp only [Bool.false_eq_true, ↓reduceIte] at armed ⊢
    let dst := s.external.installOpenFile task.fileTable 3 (OpenLookup.releaseFile l.ports.model) false
    have taskFound : s.external.task? l.tid = some task := by
      simpa [KernelData.currentTask?, cur] using ht
    have tabLookup (fd : Nat) (ne : fd ≠ 3) :
        descriptionId? { s with external := dst } l.tid fd = descriptionId? s l.tid fd := by
      unfold descriptionId? KernelData.fileTable?
      have htask : dst.task? l.tid = some task := taskFound
      simp only [htask, taskFound, Bind.bind, Option.bind, Std.TreeMap.get?_eq_getElem?]
      change ((s.external.fileTables.modify task.fileTable
        (fun tbl => tbl.insert 3 ⟨s.external.freshOpenFile, false⟩))[task.fileTable]?).bind _ =
        (s.external.fileTables[task.fileTable]?).bind _
      rw [Std.TreeMap.getElem?_modify_self]
      cases htbl : s.external.fileTables[task.fileTable]? with
      | none => rfl
      | some tbl =>
        simp only [Option.map_some, Option.bind_some, FileTable.insert, Option.pure_def]
        change ((tbl.descriptors.insert 3 ⟨s.external.freshOpenFile, false⟩)[fd]?).bind _ = _
        rw [Std.TreeMap.getElem?_insert]
        split
        · rename_i heq; exact absurd (by simpa using heq) (Ne.symm ne)
        · rfl
    have descFile (fd : Nat) (ne : fd ≠ 3) {f : OpenFile}
        (old : descriptorFile? s l.tid fd = some f) :
        descriptorFile? { s with external := dst } l.tid fd = some f := by
      have idEq := tabLookup fd ne
      have unfoldK : descriptorFile? s l.tid fd =
          (descriptionId? s l.tid fd).bind (fun fid => s.external.openFiles.openFiles[fid]?) := by
        unfold descriptorFile? descriptionId?
        simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
        cases s.external.task? l.tid <;> simp
        rename_i t; cases s.external.fileTables[t.fileTable]? <;> simp
        rename_i tbl; cases tbl.descriptors[fd]? <;> simp
      have unfoldD : descriptorFile? { s with external := dst } l.tid fd =
          (descriptionId? { s with external := dst } l.tid fd).bind
            (fun fid => dst.openFiles.openFiles[fid]?) := by
        unfold descriptorFile? descriptionId?
        simp only [Bind.bind, Option.bind, Option.pure_def, KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?]
        cases dst.task? l.tid <;> simp
        rename_i t; cases dst.fileTables[t.fileTable]? <;> simp
        rename_i tbl; cases tbl.descriptors[fd]? <;> simp
      rw [unfoldK] at old
      obtain ⟨fid, hfid, hfile⟩ := Option.bind_eq_some_iff.mp old
      rw [unfoldD, idEq, hfid, Option.bind_some]
      change (s.external.openFiles.openFiles.insert s.external.freshOpenFile
        (OpenLookup.releaseFile l.ports.model))[fid]? = some f
      have freshNe : s.external.freshOpenFile ≠ fid := by
        rintro rfl
        have hnone := OpenLookup.freshDescription (k := s.external)
        rw [Std.TreeMap.get?_eq_getElem?] at hnone
        rw [hnone] at hfile; contradiction
      rw [Std.TreeMap.getElem?_insert]
      simp [freshNe, hfile]
    have descBack {fd : Nat} {f : OpenFile}
        (h : descriptorFile? { s with external := dst } l.tid fd = some f) :
        f = OpenLookup.releaseFile l.ports.model ∨ descriptorFile? s l.tid fd = some f := by
      unfold descriptorFile? at h ⊢
      have htask : dst.task? l.tid = some task := taskFound
      simp only [htask, taskFound, Bind.bind, Option.bind, KernelData.fileTable?,
        Std.TreeMap.get?_eq_getElem?] at h ⊢
      change ((s.external.fileTables.modify task.fileTable
        (fun tbl => tbl.insert 3 ⟨s.external.freshOpenFile, false⟩))[task.fileTable]?).bind _ = some f at h
      rw [Std.TreeMap.getElem?_modify_self] at h
      cases htbl : s.external.fileTables[task.fileTable]? with
      | none => simp [htbl] at h
      | some tbl =>
        simp only [htbl, Option.map_some, Option.bind_some, FileTable.insert] at h ⊢
        change ((tbl.descriptors.insert 3 ⟨s.external.freshOpenFile, false⟩)[fd]?).bind
          (fun entry => (s.external.openFiles.openFiles.insert s.external.freshOpenFile
            (OpenLookup.releaseFile l.ports.model))[entry.openFileId]?) = some f at h
        rw [Std.TreeMap.getElem?_insert] at h
        split at h
        · simp [Std.TreeMap.getElem?_insert] at h
          exact .inl h.symm
        · cases hent : tbl.descriptors[fd]? with
          | none => simp [hent] at h
          | some entry =>
            simp only [hent, Option.bind_some, Std.TreeMap.getElem?_insert] at h ⊢
            split at h
            · exact .inl (Option.some.inj h).symm
            · exact .inr h
    have pipePred (p : PipeId) (access : OpenFile → Bool) :
        dst.openFiles.openFiles.toList.any (fun (_, f) =>
          match f.target.testPipe with
          | .is pipe => pipe == p && access f
          | .isNot | .unknown => false) =
        s.external.openFiles.openFiles.toList.any (fun (_, f) =>
          match f.target.testPipe with
          | .is pipe => pipe == p && access f
          | .isNot | .unknown => false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨⟨key, g⟩, mem, yes⟩
        have hit : (s.external.openFiles.openFiles.insert s.external.freshOpenFile
            (OpenLookup.releaseFile l.ports.model))[key]? = some g :=
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
        rw [Std.TreeMap.getElem?_insert] at hit
        split at hit
        · cases hit; simp [OpenTarget.testPipe] at yes
        · exact ⟨(key, g), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit, yes⟩
      · rintro ⟨⟨key, f⟩, mem, yes⟩
        have hit : s.external.openFiles.openFiles[key]? = some f :=
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
        have ne : s.external.freshOpenFile ≠ key := by
          rintro rfl
          have hnone := OpenLookup.freshDescription (k := s.external)
          rw [Std.TreeMap.get?_eq_getElem?] at hnone
          rw [hnone] at hit; contradiction
        have hit' : (s.external.openFiles.openFiles.insert s.external.freshOpenFile
            (OpenLookup.releaseFile l.ports.model))[key]? = some f := by
          rw [Std.TreeMap.getElem?_insert]; simp [ne, hit]
        exact ⟨(key, f), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit', yes⟩
    have safe' : Spec.Llama2c.Safe l.initial { s with external := dst } l.tid l.ports := by
      refine ⟨safe.completions, safe.files, ?_, safe.mapped, safe.ttys, safe.bounded⟩
      intro fd f hf
      rcases descBack hf with rfl | old
      · exact .inr (.inr ⟨.inl rfl, by change 32768 % 4 = 0; decide⟩)
      · exact safe.opened fd f old
    have pipe' : PipeFrame l { s with external := dst } := by
      refine ⟨descFile 0 (by decide) pipe.stdin, descFile 1 (by decide) pipe.stdout,
        descFile 2 (by decide) pipe.stderr, ?_, pipe.source, ?_, pipe.sink, ?_⟩
      · intro fd hfd
        have ne : fd ≠ 3 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfd
          rcases hfd with rfl | rfl | rfl <;> decide
        exact (tabLookup fd ne).trans (pipe.identities fd hfd)
      · exact (pipePred l.ports.source (fun f => decide f.Writable)).trans pipe.closed
      · exact (congrArg (· || _) (pipePred l.ports.sink (fun f => decide f.Readable))).trans pipe.reader
    have kf' : KernelFacts l { s with external := dst } := by
      obtain ⟨t, p, hs, hge, hsig⟩ := kf.staged
      refine ⟨⟨installNoKvm kf.noKvm, kf.noHandler, kf.space, kf.process,
          kf.allocatedFiles, kf.allocatedMappings, kf.filesApart⟩,
        ?_, ?_, kf.taskProcess, kf.dataLimit, kf.nofileLimit, kf.fsContext, kf.fileSystem,
        kf.idsMapped, kf.socketAbsent,
        ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
          hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩, kf.low, kf.quiet⟩
      · change armedCount dst ≤ _
        rw [armed]; exact kf.armedBound
      · intro fd f st dl h htarget
        rcases descBack h with rfl | old
        · cases htarget
        · exact kf.timers fd f st dl old htarget
    exact ⟨safe', pipe', kf'⟩

/-- An accepted `open` reply keeps the reader's facts. -/
theorem replyFacts {l : Launch} {c : Regs × KernelData} {x z : State image}
    {f site cont stack regs answers}
    (pend : PendingCall x l.tid f site cont stack regs)
    (facts : Facts l x.machine)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (pkt : Packet l c (x.machine, .reply answers)) : Facts l z.machine := by
  obtain ⟨value, dst, ⟨raw, rfl, made, ans, eqn, exec⟩, ret, _⟩ := pkt
  cases eqn
  obtain ⟨task', e, found, phase, _⟩ := pend.entry
  obtain ⟨nr, args⟩ := madeCallAtPending pend found phase made
  have mem := Fopen.memory ret
  obtain ⟨hz, ph, _⟩ := replyState pend facts.2.2.quiet.current go found phase
    (by rw [nr, args]; exact exec) mem.1 mem.2.1
  have kept := returnedFacts facts pend.current ret
  exact factsAfterReturn kept (mem.1.trans pend.current) ph
    ⟨{ task' with phase := .user }, by rw [hz, task?_setTask, ite_eq_left rfl], rfl⟩

/-- An accepted `open` reply is observed: `open("/m", O_RDONLY | O_LARGEFILE)`. -/
theorem replyObserved {l : Launch} {c : Regs × KernelData}
    (flags : word c.1 6 = 0)
    {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count}
    {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (pkt : Packet l c (x.machine, .reply answers)) :
    Observed l x.machine (.reply answers) := by
  obtain ⟨_, _, ⟨args, rfl, hmade, _⟩, _, pathOk⟩ := pkt
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, hargEq⟩ := madeCallAtPending pend found phase hmade
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ (Option.map (fun c => (x.machine, c))
    (Ladder.completedSyscall Spec.P x.machine answers)).toList at hq
  cases hcomp : Ladder.completedSyscall Spec.P x.machine answers with
  | none => rw [hcomp] at hq; simp at hq
  | some call =>
  rw [hcomp] at hq
  simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
  subst hq
  obtain ⟨htid, hnum, hargs⟩ := completedSyscallOf pend quiet found phase hcomp
  have num2 : call.number = 2 := by rw [hnum, hnr]; rfl
  have argsEq : call.arguments = Musl.openArguments c.1 := hargs.trans hargEq
  refine ⟨htid, ?_, fun _ => ?_⟩
  · rw [num2, argsEq]
    change (BitVec.signExtend 64 ((c.1[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) ==
      Spec.Llama2c.openFlagsRO) = true
    have fl : c.1[6].get 64 = 0 := flags
    rw [fl]; decide
  · rw [argsEq]
    exact pathOk

/-- The pending call of an `open` reply is not a pipe transfer. -/
theorem notPipe {l : Launch} {c : Regs × KernelData}
    {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count}
    {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs)
    (pkt : Packet l c (x.machine, .reply answers)) (e' : SyscallEntry) :
    ¬ PendingPipe l x.machine e' := by
  obtain ⟨_, _, ⟨_, _, hmade, _⟩, _, _⟩ := pkt
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, _⟩ := madeCallAtPending pend found phase hmade
  rintro ⟨_, ⟨t, ht, hph⟩, call⟩
  rw [found] at ht
  cases ht
  rw [phase] at hph
  injection hph with hee
  subst hee
  have num : pipeNumber e = 2 := by unfold pipeNumber; rw [hnr]; rfl
  unfold PipeCall at call
  rw [num] at call
  rcases call with ⟨h | h, _⟩ | h | h <;> exact absurd h (by decide)

end ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
