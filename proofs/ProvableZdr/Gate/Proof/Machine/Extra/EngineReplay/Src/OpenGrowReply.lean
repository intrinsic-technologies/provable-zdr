import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowRound

/-! # The read-only open, through every stack growth

`open` runs its path check, its choice and its effect inside `growingStacks`. Each attempt is
paired on the two machines (`openRound`): the same path check, the same choice of the answers,
and the same errno or descriptor. A check that grows a stack grows it from a page above the
path (`checkUserString_round`), so the retry reads the same path (`OpenGrowPage.growKeepsPath`)
and makes the same choice.

* `growRetryReplyBy`: `growRetryReplyWith` with an invariant of the attempts' kernels.
* `openReplyGrowing`: the reply of a read-only open. No access fact of either machine is an
  input. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable LinuxUserProofs.EngineProjection
open WriteCopy (Step failures)

/-! ## The open on a kernel that differs only in memory -/

/-- What a read-only open consults on two kernels apart from their memory: the resources, the
file trees of one name on both, and the joint path at the call. -/
structure OpenGrowSite (j s : KernelData) (p : BitVec 64) where
  name : EngineOpenName
  letter : UInt8
  nonzero : letter ≠ 0
  bytes : name.bytes = [47,letter]
  joint : Open.Resources
  solo : Open.Resources
  jointReads : OpenReads j joint
  soloReads : OpenReads s solo
  jointTree : OpenTreeAt j.fileSystem name
  soloTree : OpenTreeAt s.fileSystem name
  jointHost : j.hostFacts.fileIdentitiesMapped = .known true
  soloHost : s.hostFacts.fileIdentitiesMapped = .known true
  limit : joint.descriptorLimit = solo.descriptorLimit
  bounded : joint.descriptorLimit ≤ Llama2c.nofileLimit
  «slots» : ∀ n < Llama2c.nofileLimit, joint.fileTable.occupied n = solo.fileTable.occupied n
  leases : Open.writersExcludeLeases s name.file = false
  path : ∃ a, j.currentSpace? = some a ∧ (a.readPrefix j.backing .read p.toNat 3).bytes = [47,letter,0]

/-- The open's resources with another address space. -/
def resourcesAt (r : Open.Resources) (x : AddressSpace) : Open.Resources := {r with space := x}

/-- The open's resources on a kernel with other memory: its own address space. -/
theorem OpenReads.reback {k k' : KernelData} {r : Open.Resources} {x : AddressSpace} (reads : OpenReads k r)
    (same : ∃ spaces backing, k' = {k with spaces,backing}) (atX : k'.currentSpace? = some x) :
    OpenReads k' (resourcesAt r x) := by
  obtain ⟨spaces,backing,rfl⟩ := same
  unfold resourcesAt
  obtain ⟨task,proc,ht,hp,hl,_,htab,hf,shape⟩ := reads.read
  refine ⟨task,proc,ht,hp,hl,atX,htab,hf,?_⟩
  obtain ⟨sp,ft,fs,cred,ftid,lim,ceil⟩ := r
  simp only [Open.Resources.mk.injEq] at shape
  obtain ⟨_,_,_,rfl,rfl,_,rfl⟩ := shape
  rfl

/-- The table of an open's resources is the current task's. -/
theorem OpenReads.tableAt {k : KernelData} {r : Open.Resources} {t : Task} (reads : OpenReads k r)
    (cur : k.currentTask? = some t) : k.fileTable? t.fileTable = some r.fileTable ∧ r.fileTableId = t.fileTable := by
  obtain ⟨task,proc,row,_,_,_,table,_,shape⟩ := reads.read
  cases Option.some.inj (cur.symm.trans row)
  exact ⟨by simpa only [KernelData.currentFileTable?,cur,Option.bind_some] using table,
    congrArg Open.Resources.fileTableId shape⟩

/-- Copy (`OpenLookupSite.prepareLiteral`, private). -/
private theorem prepareLetter {k : KernelData} {r : Open.Resources} {p mode : BitVec 64}
    {name : UInt8} (nonzero : name ≠ 0)
    (literal : (r.space.readPrefix k.backing .read p.toNat 3).bytes = [47,name,0]) :
    Open.prepare k r (openRequest p mode) = .ready [47,name] := by
  have flags : (openRequest p mode).flagsValid = true ∧ (openRequest p mode).hasUnmodeledFlags = false := by
    change (openRequest 0 0).flagsValid = true ∧ (openRequest 0 0).hasUnmodeledFlags = false
    decide +kernel
  simp only [Open.prepare,flags.1,flags.2,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    show (openRequest p mode).pathAddress = p.toNat from rfl,ChildTrack.copy_open_path nonzero literal]

private theorem okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl

/-- `openChoice_every` with any failed-growth list. -/
theorem openChoiceAny {k : KernelData} {r : Open.Resources} {p mode : BitVec 64} {file : FileId}
    (f : OpenLookupAt k r (openRequest p mode) file) (answers : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (∃ err, NotGrowth err ∧ (Open.Choice.read k r (openRequest p mode)).run ⟨k,answers,[],g,cpu⟩ = .error (.input err)) ∨
      ∃ c rest, (Open.Choice.read k r (openRequest p mode)).run ⟨k,answers,[],g,cpu⟩ = .ok (c,⟨k,rest,[],g,cpu⟩) := by
  -- lean-x86: the read-only open modifies nothing, so it reaches no ELF-interpreter gap.
  refine open_choice_every_truncation (growths := g) (cpu := cpu) k r _ ?_ ?_ ?_
    (OpenTruncateTargets.of_no_truncate f.noTruncate)
    (OpenInterpreterNoGap.of_readOnly (by change (openRequest 0 0).modifies = false; decide +kernel))
    answers []
  · intro reason bad
    cases f.prepared.symm.trans bad
  · intro path ok reason bad
    cases f.prepared.symm.trans ok
    cases f.lookup.symm.trans bad
  · intro path ok id md target reason bad
    cases f.prepared.symm.trans ok
    cases f.lookup.symm.trans target
    cases f.opened.symm.trans bad

/-- The open's body after it reads its resources: the path check, the choice, the effect. -/
theorem open_round_body {k : KernelData} {r : Open.Resources} {p mode : BitVec 64} (reads : OpenReads k r)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (Outcome.returns <$> Open.execute ⟨p,Llama2c.openFlagsRO,mode⟩).run ⟨k,answers,[],g,cpu⟩ =
      (checkUserString p.toNat pathMax >>= fun _ => Open.Choice.read k r (openRequest p mode) >>= fun c =>
        Outcome.returns <$> applyEffect (Open.effect k r (openRequest p mode) c)).run ⟨k,answers,[],g,cpu⟩ := by
  obtain ⟨task,proc,ht,hp,hl,hs,htab,hf,shape⟩ := reads.read
  have valid : ((openRequest p mode).flagsValid && !(openRequest p mode).hasUnmodeledFlags) = true := by
    change ((openRequest 0 0).flagsValid && !(openRequest 0 0).hasUnmodeledFlags) = true
    decide +kernel
  have resources := open_resources_read (growths := g) (cpu := cpu) k task proc r.space r.fileTable r.fsContext
    r.descriptorLimit ht hp hl hs htab hf answers []
  rw [← shape] at resources
  change (Outcome.returns <$> Open.Request.execute (openRequest p mode)).run _ = _
  simp only [Open.Request.execute,valid,ite_true,show (openRequest p mode).pathAddress = p.toNat from rfl,
    map_bind,StateT.run_bind,StateT.run_get,pure_bind,resources,okBind]

private theorem applyRun (eff : LinuxUser.Syscalls.Effect) (k : KernelData) (rest : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (Outcome.returns <$> applyEffect eff).run ⟨k,rest,[],g,cpu⟩ =
      .ok (.returns eff.value,⟨eff.kernel,rest,[],g,cpu⟩) := rfl

private theorem mappedOfPtes {sp : AddressSpace} {store : BackingStore} (h : PtesAllocated sp store) :
    MappedPagesAllocated sp store := by
  intro v m id hit page
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨pte,row,⟨⟨off,region⟩,_,rfl⟩⟩ := hit
  exact decide_eq_true (h v pte id row page)

/-- Copy (`OpenAbi.installNoKvm`, private). -/
private theorem installNoKvm {k : KernelData} (free : NoKvm k) (table : FileTableId) (fd : Nat) (file : FileId) :
    NoKvm (k.installOpenFile table fd ⟨.file file,0,0x8000⟩ false) := by
  refine ⟨fun id f hit obj => ?_,free.vms⟩
  rw [openFiles_installOpenFile] at hit
  split at hit
  · cases hit; exact nofun
  · exact free.files id f hit obj

/-- Copy (`OpenHandler.rows_installed`, private). -/
private theorem rowsInstalled {tid : Tid} {k : KernelData} {t : Task} (rows : ChildFdRows tid k)
    (found : k.task? tid = some t) (fd : Nat) (f : OpenFile) :
    ChildFdRows tid (k.installOpenFile t.fileTable fd f false) := by
  obtain ⟨t',table,atTask,atTable,alias⟩ := rows
  obtain rfl := Option.some.inj (atTask.symm.trans found)
  obtain ⟨next,atNext,alias'⟩ := EngineFdAliases.installOpenFile atTable alias fd f false
  exact ⟨t',next,found,atNext,alias'⟩

/-- Copy (`OpenHandler.external_installed`, private). -/
private theorem externalInstalled {tid : Tid} {left right : PipeId} {file : FileId} {j s : KernelData}
    {jt st : Task} (h : ChildExternal tid left right (LiveFiles tid file) j s) (jl : j.task? tid = some jt)
    (sl : s.task? tid = some st) (a b : Nat) (f g : OpenFile) :
    ChildExternal tid left right (LiveFiles tid file) (j.installOpenFile jt.fileTable a f false)
      (s.installOpenFile st.fileTable b g false) :=
  ⟨⟨⟨h.extra.repair.minimum,h.extra.repair.guardGap,h.extra.repair.selected⟩,
    ⟨h.extra.inode.jointAllocated,h.extra.inode.soloAllocated,h.extra.inode.aliases⟩,
    rowsInstalled h.extra.jointFds jl a f,rowsInstalled h.extra.soloFds sl b g⟩,
    h.jointSelected,h.soloSelected,h.phase,h.faultAddress,h.sink,h.pages⟩

/-! ## One attempt -/

/-- **One attempt of the read-only open on two related kernels.** Both make the same path check
and the same choice, and return the same errno or descriptor, with the relation after. A growth
starts above the path. -/
theorem openRound {run : ChildRun} {j s : KernelState} {jt st : Task} {e : SyscallEntry} {p mode : BitVec 64}
    (site : ChildSyscallSite run j s jt st e) (h : OpenGrowSite j.external s.external p)
    {kj ks : KernelData} (round : RoundSite run j.external s.external kj ks)
    (path : ∃ a, kj.currentSpace? = some a ∧ (a.readPrefix kj.backing .read p.toNat 3).bytes = [47,h.letter,0])
    (answers : List Answer) :
    OpenRound jt.space st.space (Engine.cpuInfo P) (PathBelow p.toNat)
      (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks')
      ((Outcome.returns <$> Open.execute ⟨p,Llama2c.openFlagsRO,mode⟩).run
        ⟨kj,answers,[],failures jt.space [],Engine.cpuInfo P⟩)
      ((Outcome.returns <$> Open.execute ⟨p,Llama2c.openFlagsRO,mode⟩).run
        ⟨ks,answers,[],failures st.space [],Engine.cpuInfo P⟩) := by
  obtain ⟨ext,files,jshape,sshape⟩ := round
  obtain ⟨x,y,rho,js,ss,rel⟩ := ext.pages
  obtain ⟨a,atA,literal⟩ := path
  obtain rfl : a = x := Option.some.inj (atA.symm.trans js)
  have jreads := h.jointReads.reback jshape js
  have sreads := h.soloReads.reback sshape ss
  obtain ⟨jsp,jbk,rfl⟩ := jshape
  obtain ⟨ssp,sbk,rfl⟩ := sshape
  let kj : KernelData := {j.external with spaces := jsp,backing := jbk}
  let ks : KernelData := {s.external with spaces := ssp,backing := sbk}
  have jtask : kj.currentTask? = some jt := by
    change j.external.currentTask? = _; simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  have stask : ks.currentTask? = some st := by
    change s.external.currentTask? = _; simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  have js' : kj.currentSpace? = some a := js
  have ss' : ks.currentSpace? = some y := ss
  have jspace : kj.space? jt.space = some a := by
    simpa only [KernelData.currentSpace?,jtask,Option.bind_some] using js'
  have sspace : ks.space? st.space = some y := by
    simpa only [KernelData.currentSpace?,stask,Option.bind_some] using ss'
  obtain ⟨_,jalloc,salloc,limits⟩ := ext.extra.repair.selected jt st a y site.joint.found site.solo.found
    jspace sspace
  have jno : NoKvm kj := ⟨site.joint.kvm.files,site.joint.kvm.vms⟩
  have sno : NoKvm ks := ⟨site.solo.kvm.files,site.solo.kvm.vms⟩
  rw [open_round_body jreads,open_round_body sreads]
  refine OpenRound.bind (checkUserString_round rel jspace sspace jtask stask (mappedOfPtes jalloc)
    (mappedOfPtes salloc) limits ext.extra.repair.minimum ext.extra.repair.guardGap h.nonzero literal answers [] _) ?_
  rintro _ _ _ _ «ends» rest ⟨rfl,rfl⟩
  have literalS : (y.readPrefix ks.backing .read p.toNat 3).bytes = [47,h.letter,0] := by
    rw [← rel.readPrefix]; exact literal
  have preparedJ : Open.prepare kj (resourcesAt h.joint a) (openRequest p mode) = .ready h.name.bytes := by
    rw [h.bytes]; exact prepareLetter h.nonzero literal
  have preparedS : Open.prepare ks (resourcesAt h.solo y) (openRequest p mode) = .ready h.name.bytes := by
    rw [h.bytes]; exact prepareLetter h.nonzero literalS
  obtain ⟨lj,lpj,lij⟩ := lookupOfTree (k := kj) h.jointTree h.jointHost preparedJ
  obtain ⟨ls,lps,lis⟩ := lookupOfTree (k := ks) h.soloTree h.soloHost preparedS
  have reserve := openReservationsAgree h.bounded h.slots
  have ordinary {k : KernelData} (tree : OpenTreeAt k.fileSystem h.name) :
      k.fileSystem.isDeviceNode h.name.file = false := by
    rw [FileSystem.isDeviceNode,tree.found]
    simp [tree.regular,FileKind.specialDevice?]
  have sides : OpenSides kj ks (resourcesAt h.joint a) (resourcesAt h.solo y) (openRequest p mode)
      h.name.file h.name.bytes lj.inode ls.inode := by
    refine ⟨lpj ▸ lj.prepared,lps ▸ ls.prepared,lpj ▸ lj.lookup,lps ▸ ls.lookup,lj.opened,ls.opened,
      openStarted ..,fun d low => h.limit ▸ (reserve.1 d).mp low,fun full => h.limit ▸ reserve.2.mp full,
      open_no_growth (Nat.le_trans h.bounded (by decide)),openReadOnly ..,lj.noTruncate,openOrdinary ..,?_⟩
    intro err
    rw [lij,lis,ordinary (k := kj) h.jointTree,ordinary (k := ks) h.soloTree,
      show Open.writersExcludeLeases ks h.name.file = false from h.leases]
    exact openLateRegular h.jointTree.regular h.soloTree.regular (h.jointTree.tmpfs.trans h.soloTree.tmpfs.symm)
      _ _ _ _ _ err
  rcases openChoiceAny lj rest (failures jt.space «ends») (Engine.cpuInfo P) with ⟨err,quiet,bad⟩ | ⟨cj,rest',good⟩
  · rw [StateT.run_bind,bad]
    exact .refused _ _ (fun a b c d eq => quiet a b c d (by injection eq))
  obtain ⟨cs,rest'',left,stook,same⟩ := sides.read rest (failures jt.space «ends») (failures st.space «ends») (Engine.cpuInfo P) cj _ good
  obtain rfl : rest'' = rest' := (congrArg Context.answers left).symm
  rw [StateT.run_bind,good,okBind,StateT.run_bind,stook,okBind]
  dsimp only
  rw [applyRun,applyRun]
  have ej := openEffect lj cj
  have es := openEffect ls cs
  rw [← same] at es
  cases outcome : openOutcome cj with
  | failed error =>
    rw [outcome] at ej es
    rw [ej,es]
    exact .both _ _ _ _ «ends» _ ⟨rfl,.returned _ _ _ ext files rfl rfl rfl rfl jno sno⟩
  | opened fd =>
    rw [outcome] at ej es
    rw [ej,es]
    obtain ⟨ja,jid⟩ := jreads.tableAt jtask
    obtain ⟨sb,sid⟩ := sreads.tableAt stask
    dsimp only [Effect.returning]
    rw [jid,sid]
    exact .both _ _ _ _ «ends» _ ⟨rfl,.returned _ _ _
      (externalInstalled ext site.joint.found site.solo.found fd fd _ _)
      (openInstallAgree (j := {j with external := kj}) (s := {s with external := ks}) files site.joint.found
        site.solo.found ja sb fd _ _ rfl rfl)
      rfl rfl rfl rfl (installNoKvm jno _ _ _) (installNoKvm sno _ _ _)⟩

/-- The first page of a joint growth, from an equation of the joint attempt. -/
private theorem aboveOf {α β : Type} {ji si : AddressSpaceId} {cpu : CpuInfo} {G : Nat → Prop}
    {post : α → β → KernelData → KernelData → Prop} {l : Except Stop (α × Context)} {r : Except Stop (β × Context)}
    {start count remaining : Nat} (h : OpenRound ji si cpu G post l r)
    (eq : l = .error (.input (.grewStack ji.val start count remaining))) : G start := by
  subst eq
  exact h.above

/-! ## The driver with an invariant -/

private theorem blockedRest {k k' : KernelData} {answers rest cpu} (body : SysM Outcome)
    (ran : body.run ⟨k,answers,[],none,cpu⟩ = .ok (.blocked,⟨k',rest,[],none,cpu⟩)) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      if rest = [] then .ok ⟨.blocked,k',[]⟩ else .error (.input .extra) := by
  simp only [runOutcome,withDriverReleaseOnReturn,StateT.run_bind,ran,PipePass.ok_bind]
  cases rest <;> rfl

/-- **The paired grow-and-retry step, with an invariant of the attempts' kernels.** As
`growRetryReplyWith`, for an invariant `inv` that holds at the site, gives a paired attempt, and
survives every paired growth. -/
theorem growRetryReplyBy {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (body : SysM Outcome)
    (dispatch : ∀ k answers, Syscalls.execute k (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) (Engine.cpuInfo P))
    (inv : KernelData → KernelData → Prop) (init : inv j.external s.external)
    (one : ∀ kj ks answers, inv kj ks →
      Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks')
        (body.run ⟨kj,answers,[],failures jt.space [],Engine.cpuInfo P⟩)
        (body.run ⟨ks,answers,[],failures st.space [],Engine.cpuInfo P⟩))
    (install : ∀ kj ks start count remaining answers (m : AddressSpace.Mapping), inv kj ks →
      body.run ⟨kj,answers,[],failures jt.space [],Engine.cpuInfo P⟩ =
        .error (.input (.grewStack jt.space.val start count remaining)) →
      kj.mappingAt? jt.space ((start+count)*BackingStore.pageSize) = some m →
      ∃ n, ks.mappingAt? st.space ((start+count)*BackingStore.pageSize) = some n ∧
        inv (StackGrowth.grow kj jt.space start count m.permissions m.kind)
          (StackGrowth.grow ks st.space start count n.permissions n.kind))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  obtain ⟨result,ran,guard⟩ := je.accepted actual
  have accepted := ran
  rw [dispatch] at accepted
  have finished := WriteCopy.growingStacks_pair (ji := jt.space) (si := st.space) (cpu := Engine.cpuInfo P)
    body body inv (fun x y kj ks => x = y ∧ RoundPost run e j.external s.external x kj ks)
    one install _ _ answers init
  generalize left : (growingStacks body).run ⟨j.external,answers,[],none,Engine.cpuInfo P⟩ = l at finished
  generalize right : (growingStacks body).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ = r at finished
  cases finished with
  | refused stop other =>
    rw [runOutcome_release_error _ _ _ _ left] at accepted
    contradiction
  | @soloFileEnd reason other =>
    have failure : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
          .error (.gap reason) := by
      rw [dispatch]; exact runOutcome_release_error _ _ _ _ right
    obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.solo.current site.solo.found site.solo.phase
    apply False.elim (no_gap_after_prefix safe hist live (.reply answers)
      (.feature reason) ?_)
    simp only [Engine.step,site.solo.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      pending,Engine.replySyscall,Engine.seccompVerdict,task,site.solo.filters,entry,syscallNumber_eq,failure,
      LinuxUser.Step.Result.ofStop]
  | both x y kj ks rest ok =>
    obtain ⟨rfl,post⟩ := ok
    cases post with
    | returned v kj ks ext files jcur jtasks scur stasks jno sno =>
      have jfound : kj.task? run.tid = some jt := by simpa only [KernelData.task?,jtasks] using site.joint.found
      have sfound : ks.task? run.tid = some st := by simpa only [KernelData.task?,stasks] using site.solo.found
      have jpresent : kj.currentTask?.isSome = true := by
        simp [KernelData.currentTask?,jcur,site.joint.current,jfound]
      have spresent : ks.currentTask?.isSome = true := by
        simp [KernelData.currentTask?,scur,site.solo.current,sfound]
      have lrun := runOutcome_release_rest _ _ _ rest _ v left jno.allKvmReferenced jpresent
      have rrun := runOutcome_release_rest _ _ _ rest _ v right sno.allKvmReferenced spresent
      rw [accepted] at lrun
      cases rest with
      | cons => contradiction
      | nil =>
        obtain rfl := Except.ok.inj lrun
        have sran : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
            (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok ⟨.returns v,ks,[]⟩ := by
          rw [dispatch]; simpa only [ite_true] using rrun
        have areas : Rseq.areasKept s.external ks = true := se.areasKept_of_prefix safe hist live sran
        have event := eventOfReturnedCall launch ready site hist live ran sran areas scur stasks actual
        obtain ⟨next,step,same,_,retJ,retS,afterJ,afterS⟩ := pair_returned_call site.joint site.solo ran guard
          sran areas jcur jtasks scur stasks site.related.ext.sink ext.sink actual
        refine ⟨next,step,same,?_⟩
        subst finish
        subst next
        exact returned_live site.related ext jfound sfound event files
    | waited kj ks t w cur row phase =>
      have rrun := blockedRest _ right
      have lrun := blockedRest _ left
      rw [accepted] at lrun
      cases rest with
      | cons => contradiction
      | nil =>
        exact (noSoloBlockingWrite safe hist live se
          (by rw [dispatch]; simpa only [ite_true] using rrun) cur row phase).elim

/-! ## The read-only open -/

/-- The joint path bytes at the current address space. -/
def OpenPathAt (k : KernelData) (p : Nat) (letter : UInt8) : Prop :=
  ∃ a, k.currentSpace? = some a ∧ (a.readPrefix k.backing .read p 3).bytes = [47,letter,0]

/-- A paired growth keeps the joint path bytes. -/
theorem OpenPathAt.grow {run : ChildRun} {j0 s0 kj ks : KernelData} {jt st : Task} {p : Nat} {letter : UInt8}
    (round : RoundSite run j0 s0 kj ks) (jf : j0.task? run.tid = some jt) (sf : s0.task? run.tid = some st)
    (path : OpenPathAt kj p letter) {start count : Nat} (above : PathBelow p start)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    OpenPathAt (StackGrowth.grow kj jt.space start count perms kind) p letter := by
  obtain ⟨a,atA,literal⟩ := path
  obtain ⟨x,y,rho,js,ss,rel⟩ := round.ext.pages
  obtain rfl : a = x := Option.some.inj (atA.symm.trans js)
  obtain ⟨jsp,jbk,jeq⟩ := round.left
  obtain ⟨ssp,sbk,seq⟩ := round.right
  have jf' : kj.task? run.tid = some jt := by rw [jeq]; exact jf
  have sf' : ks.task? run.tid = some st := by rw [seq]; exact sf
  have jspace : kj.space? jt.space = some a := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,round.ext.jointSelected,jf'] using atA
  have sspace : ks.space? st.space = some y := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,round.ext.soloSelected,sf'] using ss
  obtain ⟨_,jalloc,_,_⟩ := round.ext.extra.repair.selected jt st a y jf' sf' jspace sspace
  obtain ⟨grown,atGrown,keeps⟩ := OpenGrowPage.growKeepsPath (start := start) (count := count)
    (perms := perms) (kind := kind) jspace jalloc literal above
  refine ⟨grown,?_,keeps⟩
  obtain ⟨sp',bk',eq⟩ := grow_shape kj jt.space start count perms kind
  rw [eq] at atGrown ⊢
  have cur : ({kj with spaces := sp',backing := bk'} : KernelData).currentTask? = some jt := by
    have task : kj.currentTask? = some jt := by simp [KernelData.currentTask?,round.ext.jointSelected,jf']
    exact task
  rw [KernelData.currentSpace?,cur]
  exact atGrown

/-- **The reply of a read-only open, through every stack growth.** The site gives the resources,
the file trees of the name on both machines and the joint path bytes. No access fact of either
machine is an input: a path check that grows a stack grows it above the path, both machines grow
the same pages, and the retry reads the same path. -/
theorem openReplyGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open)
    (h : OpenGrowSite j.external s.external (Engine.syscallArguments e.context).arg1)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have mask : e.context.get .rax &&& 0xffffffff = Open.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have flags : (Engine.syscallArguments e.context).arg2 = Llama2c.openFlagsRO := by
    have args := site.call.args
    rw [nr] at args
    simpa [Llama2c.argsOk,Llama2c.SYS_open,Llama2c.SYS_read,Llama2c.SYS_write] using args
  have decoded : Open.Arguments.decode (Engine.syscallArguments e.context) =
      ⟨(Engine.syscallArguments e.context).arg1,Llama2c.openFlagsRO,(Engine.syscallArguments e.context).arg3⟩ := by
    simp only [Open.Arguments.decode,flags]
  refine growRetryReplyBy launch ready safe hist live site
    (Outcome.returns <$> Open.execute
      ⟨(Engine.syscallArguments e.context).arg1,Llama2c.openFlagsRO,(Engine.syscallArguments e.context).arg3⟩)
    ?_ (fun kj ks => RoundSite run j.external s.external kj ks ∧
      OpenPathAt kj (Engine.syscallArguments e.context).arg1.toNat h.letter)
    ⟨⟨site.related.ext,site.files,⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩,h.path⟩
    (fun kj ks ans mem => (openRound (mode := (Engine.syscallArguments e.context).arg3) site h mem.1 mem.2 ans).toStep)
    ?_ actual
  · intro k ans
    rw [mask]
    show runOutcome k ans (withDriverReleaseOnReturn
      (Outcome.returns <$> growingStacks (Open.execute (Open.Arguments.decode (Engine.syscallArguments e.context)))))
      (Engine.cpuInfo P) = _
    rw [decoded,map_growingStacks]
  · intro kj ks start count remaining ans m mem ran top
    have above : PathBelow (Engine.syscallArguments e.context).arg1.toNat start :=
      aboveOf (openRound (mode := (Engine.syscallArguments e.context).arg3) site h mem.1 mem.2 ans) ran
    obtain ⟨n,next,round'⟩ := mem.1.install site.joint.found site.solo.found start count top
    exact ⟨n,next,round',mem.2.grow mem.1 site.joint.found site.solo.found above _ _⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
