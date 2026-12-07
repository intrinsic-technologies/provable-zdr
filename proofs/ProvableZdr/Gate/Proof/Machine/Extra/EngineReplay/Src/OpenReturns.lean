import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedHandlers
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # The read-only open returns the same slot on both machines

`openReplyGrowing` (`Src.OpenGrowReply`) pairs the reply of an `open` through every stack growth,
and states the result as `ReplyPair`. The descriptor relation across the reply (`FilePair`) needs
more: the two result kernels themselves.

* `OpenInstalled`: each result kernel is its machine's kernel with other memory. Both are
  unchanged, or both have the same file installed at the same descriptor of the caller's table.
* `openRoundShape`: `openRound` with `OpenInstalled` in its conclusion. Copy of its proof; the
  two exits name the kernels they already have.
* `growRetryReturnsBy`: `growRetryReplyBy` up to the two accepted calls. It returns the two
  `Syscalls.execute` equations with the same value and both rseq guards, and carries a relation
  `Q` of the result kernels.
* `openReturnsGrowing`: the two together at a site with its `OpenGrowSite`.
* `openReturnsAtReached`: the same at a reached site, which supplies the `OpenGrowSite`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable LinuxUserProofs.EngineProjection
open WriteCopy (Step failures)

local macro "okBind" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.okBind)
local macro "applyRun" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.applyRun)
local macro "mappedOfPtes" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.mappedOfPtes)
local macro "installNoKvm" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.installNoKvm)
local macro "externalInstalled" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.externalInstalled)
local macro "prepareLetter" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.prepareLetter)
local macro "aboveOf" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.aboveOf)
local macro "blockedRest" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.blockedRest)

/-- The result kernels `kj`, `ks` of a read-only open on `j` and `s`. Each is its machine's kernel
with other memory (`mj`, `ms`). Both are unchanged, or both have the same regular file installed
at the same descriptor of the caller's table. -/
def OpenInstalled (j s : KernelData) (jt st : Task) (kj ks : KernelData) : Prop :=
  ∃ mj ms, (∃ spaces backing, mj = {j with spaces, backing}) ∧ (∃ spaces backing, ms = {s with spaces, backing}) ∧
    ((kj = mj ∧ ks = ms) ∨
      ∃ fd file, kj = mj.installOpenFile jt.fileTable fd ⟨.file file,0,0x8000⟩ false ∧
        ks = ms.installOpenFile st.fileTable fd ⟨.file file,0,0x8000⟩ false)

/-! ## One attempt -/

/-- **One attempt of the read-only open, with the result kernels.** a copy of `openRound`
(`Src.OpenGrowReply`) with `OpenInstalled` added to the conclusion. -/
theorem openRoundShape {run : ChildRun} {j s : KernelState} {jt st : Task} {e : SyscallEntry} {p mode : BitVec 64}
    (site : ChildSyscallSite run j s jt st e) (h : OpenGrowSite j.external s.external p)
    {kj ks : KernelData} (round : RoundSite run j.external s.external kj ks)
    (path : ∃ a, kj.currentSpace? = some a ∧ (a.readPrefix kj.backing .read p.toNat 3).bytes = [47,h.letter,0])
    (answers : List Answer) :
    OpenRound jt.space st.space (Engine.cpuInfo P) (PathBelow p.toNat)
      (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧
        OpenInstalled j.external s.external jt st kj' ks')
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
    exact .both _ _ _ _ «ends» _ ⟨rfl,.returned _ _ _ ext files rfl rfl rfl rfl jno sno,
      ⟨_,_,⟨jsp,jbk,rfl⟩,⟨ssp,sbk,rfl⟩,.inl ⟨rfl,rfl⟩⟩⟩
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
      rfl rfl rfl rfl (installNoKvm jno _ _ _) (installNoKvm sno _ _ _),
      ⟨_,_,⟨jsp,jbk,rfl⟩,⟨ssp,sbk,rfl⟩,.inr ⟨fd,_,rfl,rfl⟩⟩⟩

/-! ## The driver up to the two accepted calls -/

/-- **The paired grow-and-retry step, as the two accepted calls.** a copy of the first half of
`growRetryReplyBy` (`Src.OpenGrowReply`): an accepted joint reply and the standalone reply
return the same value, each from a kernel that passes its rseq guard, and the relation `Q` of
the attempts holds between the two kernels. -/
theorem growRetryReturnsBy {run : ChildRun} {loaded past j s jt st e answers finish events}
    (Q : KernelData → KernelData → Prop)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (body : SysM Outcome)
    (dispatch : ∀ k answers, Syscalls.execute k (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) (Engine.cpuInfo P))
    (inv : KernelData → KernelData → Prop) (init : inv j.external s.external)
    (one : ∀ kj ks answers, inv kj ks →
      Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧ Q kj' ks')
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
    ∃ v kj ks,
      Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) = .ok ⟨.returns v,kj,[]⟩ ∧
      Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) = .ok ⟨.returns v,ks,[]⟩ ∧
      Rseq.areasKept j.external kj = true ∧ Rseq.areasKept s.external ks = true ∧ Q kj ks := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  obtain ⟨result,ran,guard⟩ := je.accepted actual
  have accepted := ran
  rw [dispatch] at accepted
  have finished := WriteCopy.growingStacks_pair (ji := jt.space) (si := st.space) (cpu := Engine.cpuInfo P)
    body body inv (fun x y kj ks => x = y ∧ RoundPost run e j.external s.external x kj ks ∧ Q kj ks)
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
    obtain ⟨rfl,post,shape⟩ := ok
    cases post with
    | returned v kj ks _ _ jcur jtasks scur stasks jno sno =>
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
        exact ⟨v,kj,ks,ran,sran,guard,areas,shape⟩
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

/-- **The two accepted calls of a read-only open, through every stack growth.** Both machines
return the same value. The kernels after are `OpenInstalled`. -/
theorem openReturnsGrowing {run : ChildRun} {loaded past j s jt st e answers finish events}
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open)
    (h : OpenGrowSite j.external s.external (Engine.syscallArguments e.context).arg1)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ v kj ks,
      Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) = .ok ⟨.returns v,kj,[]⟩ ∧
      Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) = .ok ⟨.returns v,ks,[]⟩ ∧
      Rseq.areasKept j.external kj = true ∧ Rseq.areasKept s.external ks = true ∧
      OpenInstalled j.external s.external jt st kj ks := by
  have mask : e.context.get .rax &&& 0xffffffff = Open.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have flags : (Engine.syscallArguments e.context).arg2 = Llama2c.openFlagsRO := by
    have args := site.call.args
    rw [nr] at args
    simpa [Llama2c.argsOk,Llama2c.SYS_open,Llama2c.SYS_read,Llama2c.SYS_write] using args
  have decoded : Open.Arguments.decode (Engine.syscallArguments e.context) =
      ⟨(Engine.syscallArguments e.context).arg1,Llama2c.openFlagsRO,(Engine.syscallArguments e.context).arg3⟩ := by
    simp only [Open.Arguments.decode,flags]
  refine growRetryReturnsBy (OpenInstalled j.external s.external jt st) safe hist live site
    (Outcome.returns <$> Open.execute
      ⟨(Engine.syscallArguments e.context).arg1,Llama2c.openFlagsRO,(Engine.syscallArguments e.context).arg3⟩)
    ?_ (fun kj ks => RoundSite run j.external s.external kj ks ∧
      OpenPathAt kj (Engine.syscallArguments e.context).arg1.toNat h.letter)
    ⟨⟨site.related.ext,site.files,⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩,h.path⟩
    (fun kj ks ans mem =>
      (openRoundShape (mode := (Engine.syscallArguments e.context).arg3) site h mem.1 mem.2 ans).toStep)
    ?_ actual
  · intro k ans
    rw [mask]
    show runOutcome k ans (withDriverReleaseOnReturn
      (Outcome.returns <$> growingStacks (Open.execute (Open.Arguments.decode (Engine.syscallArguments e.context)))))
      (Engine.cpuInfo P) = _
    rw [decoded,map_growingStacks]
  · intro kj ks start count remaining ans m mem ran top
    have above : PathBelow (Engine.syscallArguments e.context).arg1.toNat start :=
      aboveOf (openRoundShape (mode := (Engine.syscallArguments e.context).arg3) site h mem.1 mem.2 ans) ran
    obtain ⟨n,next,round'⟩ := mem.1.install site.joint.found site.solo.found start count top
    exact ⟨n,next,round',mem.2.grow mem.1 site.joint.found site.solo.found above _ _⟩

/-- **The two accepted calls of an `open` at a reached site.** The site gives the resources of
both machines (`openKernelAtReached`, `openResourcesAtSite`). -/
theorem openReturnsAtReached (replies : SoloSiteReplies)
    {b req weights run loaded j s jt st e past answers finish events}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ v kj ks,
      Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) = .ok ⟨.returns v,kj,[]⟩ ∧
      Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context) answers
        (Engine.cpuInfo P) = .ok ⟨.returns v,ks,[]⟩ ∧
      Rseq.areasKept j.external kj = true ∧ Rseq.areasKept s.external ks = true ∧
      OpenInstalled j.external s.external jt st kj ks := by
  obtain ⟨kernel⟩ := openKernelAtReached replies launch safe site nr hist live
  have allowed := (coveredOpenPaths (savedEntryPolicy safe) launch site.toChildSyscallSite nr hist live).1
  obtain ⟨h⟩ := openResourcesAtSite launch safe site hist live allowed kernel (reachedLiveExtra site).openSlots
  exact openReturnsGrowing (safe _ _ _ _ _ _ _ _ launch.2.1) hist live site.toChildSyscallSite nr h actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
