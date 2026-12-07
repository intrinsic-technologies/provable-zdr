import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteExecute

/-! # A paired grow-and-retry step for a copying reply

A copying call (`read`, `readv`, `write`, `writev`) checks user memory before it copies. A check
that reaches the stack growth window reads one answer. On success the model extends the stack and
runs the call again with the same registers (`growingStacks`). The page relation makes both
machines read the same answer and take the same `StackGrowth.grow`.

* `liveAfterGrow`, `openAfterGrow`: the child relation and the open-file agreement survive a
  paired growth.
* `growRetryReplyInv`, `growRetryReplyWith`, `growRetryReply`: the driver, with and without a
  further invariant of the attempts and a fact of the returned kernels. From a paired attempt of
  the call's body (`WriteCopy.Step`) at every pair of related kernels, an accepted joint reply
  has its standalone reply and the relation holds after.
* `writeReplyGrowing`: the driver at `write` and `writev` to the output pipe. No access fact of
  either machine is an input. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection

/-! ## The relation after a paired growth -/

/-- A growth changes the address spaces and the backing store only. -/
theorem grow_shape (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    ∃ spaces backing, StackGrowth.grow k id start count perms kind = {k with spaces, backing} := by
  unfold StackGrowth.grow
  split <;> exact ⟨_,_,rfl⟩

/-- A private file mapping is not writable. -/
def MappingReadOnly (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) : Prop :=
  ∀ file, kind = .privateFile file → perms.write = false

/-- The mapping above a growth window inherits the read-only rule of its region. -/
theorem mappingReadOnly_of_top {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {m : AddressSpace.Mapping} {address : Nat} (found : k.space? id = some sp)
    (original : PrivateFilesReadOnly sp) (top : k.mappingAt? id address = some m) :
    MappingReadOnly m.permissions m.kind := by
  have mapping : sp.mapping? (address / BackingStore.pageSize) = some m := by
    simpa only [KernelData.mappingAt?,found,Option.bind_some,AddressSpace.mappingAt?] using top
  unfold AddressSpace.mapping? at mapping
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at mapping
  obtain ⟨page,_,⟨first,r⟩,inside,rfl⟩ := mapping
  have member := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ inside).1
  have ok : MappingReadOnly r.permissions r.kind := fun file =>
    original first r file (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  intro file atFile
  change r.kind.advance _ = .privateFile file at atFile
  change r.permissions.write = false
  cases kind : r.kind <;> rw [kind] at atFile <;> first | contradiction | exact ok _ kind

/-- The grown space: every backed PTE is allocated and private file regions stay read-only. -/
theorem spaceAfterGrow {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (found : k.space? id = some sp) (alloc : PtesAllocated sp k.backing) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (ok : MappingReadOnly perms kind) :
    ∃ grown, (StackGrowth.grow k id start count perms kind).space? id = some grown ∧
      PtesAllocated grown (StackGrowth.grow k id start count perms kind).backing ∧
      (PrivateFilesReadOnly sp → PrivateFilesReadOnly grown) := by
  by_cases zero : count = 0
  · subst count
    exact ⟨sp,by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using found,
      by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using alloc,fun h => h⟩
  · obtain ⟨atSpace,back⟩ :=
      (privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.growSpace)
        found start count perms kind zero
    refine ⟨_,atSpace,?_,fun original => ?_⟩
    · rw [back]
      exact alloc.mapFresh start count perms kind true
    · exact (privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.merge_readOnly)
        ((privconst% LinuxUserProofs.Process.StackGrowthPages LinuxUserProofs.EngineProjection.mapped_readOnly)
          original start _ count ok) start count

/-- The open-file agreement reads neither the address spaces nor the backing store. -/
theorem openAfterGrow {tid : Tid} {j s : KernelData} (h : OpenAgree tid j s)
    (ji si : AddressSpaceId) (start count : Nat) (pj ps : AddressSpace.Permissions)
    (kj ks : AddressSpace.BackingKind) :
    OpenAgree tid (StackGrowth.grow j ji start count pj kj) (StackGrowth.grow s si start count ps ks) := by
  obtain ⟨_,_,jeq⟩ := grow_shape j ji start count pj kj
  obtain ⟨_,_,seq⟩ := grow_shape s si start count ps ks
  rw [jeq,seq]
  exact h.transport (fun t h => ⟨t,h,rfl⟩) (fun t h => ⟨t,h,rfl⟩) (fun _ => rfl) (fun _ => rfl)
    (fun _ f h => ⟨f,h,rfl,rfl⟩) (fun _ f h => ⟨f,h,rfl,rfl⟩)

/-- The child relation after the same growth on both machines. The fresh pages start at each
kernel's own allocation cursor, above its inode pages. -/
theorem liveAfterGrow {tid : Tid} {left right : PipeId} {j s : KernelData} {jt st : Task}
    (h : ChildExternal tid left right (LiveFiles tid 7) j s)
    (jf : j.task? tid = some jt) (sf : s.task? tid = some st) (start count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (ok : MappingReadOnly perms kind) :
    ChildExternal tid left right (LiveFiles tid 7)
      (StackGrowth.grow j jt.space start count perms kind)
      (StackGrowth.grow s st.space start count perms kind) := by
  obtain ⟨a,b,rho,ja,sb,rel⟩ := h.pages
  have jspace : j.space? jt.space = some a := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,h.jointSelected,jf] using ja
  have sspace : s.space? st.space = some b := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,h.soloSelected,sf] using sb
  obtain ⟨readOnly,jalloc,salloc,limits⟩ := h.extra.repair.selected jt st a b jf sf jspace sspace
  obtain ⟨rho',x,y,jx,sy,now⟩ := rel.stackGrow jspace sspace jalloc salloc start count perms kind
  obtain ⟨x',jx',xalloc,_⟩ := spaceAfterGrow jspace jalloc start count perms kind ok
  obtain ⟨y',sy',yalloc,yro⟩ := spaceAfterGrow sspace salloc start count perms kind ok
  cases Option.some.inj (jx.symm.trans jx')
  cases Option.some.inj (sy.symm.trans sy')
  obtain ⟨jx2,jrow,jpages⟩ := VM.stackGrowth_pages j jt.space a jspace start count perms kind
  obtain ⟨sy2,srow,spages⟩ := VM.stackGrowth_pages s st.space b sspace start count perms kind
  cases Option.some.inj (jx.symm.trans jrow)
  cases Option.some.inj (sy.symm.trans srow)
  have jcursor := VM.stackGrowth_nextPage j jt.space start count perms kind
  have scursor := VM.stackGrowth_nextPage s st.space start count perms kind
  obtain ⟨jsp,jbk,jeq⟩ := grow_shape j jt.space start count perms kind
  obtain ⟨ssp,sbk,seq⟩ := grow_shape s st.space start count perms kind
  generalize StackGrowth.grow j jt.space start count perms kind = u at *
  generalize StackGrowth.grow s st.space start count perms kind = v at *
  subst jeq
  subst seq
  let kj : KernelData := {j with spaces := jsp,backing := jbk}
  let ks : KernelData := {s with spaces := ssp,backing := sbk}
  have jtask : kj.currentTask? = some jt := by
    change j.currentTask? = _; simp [KernelData.currentTask?,h.jointSelected,jf]
  have stask : ks.currentTask? = some st := by
    change s.currentTask? = _; simp [KernelData.currentTask?,h.soloSelected,sf]
  have jcur : kj.currentSpace? = some x := by simpa only [KernelData.currentSpace?,jtask,Option.bind_some] using jx
  have scur : ks.currentSpace? = some y := by simpa only [KernelData.currentSpace?,stask,Option.bind_some] using sy
  refine ⟨⟨⟨h.extra.repair.minimum,h.extra.repair.guardGap,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩,h.jointSelected,h.soloSelected,
    h.phase,h.faultAddress,h.sink,x,y,rho',jcur,scur,now⟩
  · intro t r ax bx ht hr ar br
    cases Option.some.inj (jf.symm.trans ht)
    cases Option.some.inj (sf.symm.trans hr)
    cases Option.some.inj (jx.symm.trans ar)
    cases Option.some.inj (sy.symm.trans br)
    exact ⟨yro readOnly,xalloc,yalloc,limits⟩
  · exact InodeAllocated.transport (u := kj) h.extra.inode.jointAllocated rfl
      (Nat.le_trans (Nat.le_add_right _ count) (Nat.le_of_eq jcursor.symm))
  · exact InodeAllocated.transport (u := ks) h.extra.inode.soloAllocated rfl
      (Nat.le_trans (Nat.le_add_right _ count) (Nat.le_of_eq scursor.symm))
  · intro t r ax bx size lp rp ht hr ar br jr sr
    cases Option.some.inj (jf.symm.trans ht)
    cases Option.some.inj (sf.symm.trans hr)
    cases Option.some.inj (jx.symm.trans ar)
    cases Option.some.inj (sy.symm.trans br)
    intro p q i fp fq hit inside li ri
    apply FileAliases.mapFresh (h.extra.inode.aliases jf sf jspace sspace jr sr)
      (h.extra.inode.jointAllocated jr) (h.extra.inode.soloAllocated sr) start count perms kind true
      (p := p) (q := q) (i := i) (fp := fp) (fq := fq) ?_ inside li ri
    simpa only [PtePair,jpages,spages] using hit
  · obtain ⟨t,table,atTask,atTable,alias⟩ := h.extra.jointFds
    exact ⟨t,table,atTask,atTable,alias⟩
  · obtain ⟨t,table,atTask,atTable,alias⟩ := h.extra.soloFds
    exact ⟨t,table,atTask,atTable,alias⟩

/-! ## The driver -/

/-- The kernels of one attempt: related, and equal to the site's kernels outside memory. -/
structure RoundSite (run : ChildRun) (j0 s0 j s : KernelData) : Prop where
  ext : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7) j s
  files : OpenAgree run.tid j s
  left : ∃ spaces backing, j = {j0 with spaces, backing}
  right : ∃ spaces backing, s = {s0 with spaces, backing}

/-- Both machines install the same stack extension, and the attempt's relation holds after. -/
theorem RoundSite.install {run : ChildRun} {j0 s0 j s : KernelData} {jt st : Task}
    (h : RoundSite run j0 s0 j s) (jf : j0.task? run.tid = some jt) (sf : s0.task? run.tid = some st)
    (start count : Nat) {m : AddressSpace.Mapping}
    (top : j.mappingAt? jt.space ((start+count)*BackingStore.pageSize) = some m) :
    ∃ n, s.mappingAt? st.space ((start+count)*BackingStore.pageSize) = some n ∧
      RoundSite run j0 s0 (StackGrowth.grow j jt.space start count m.permissions m.kind)
        (StackGrowth.grow s st.space start count n.permissions n.kind) := by
  obtain ⟨jsp,jbk,jeq⟩ := h.left
  obtain ⟨ssp,sbk,seq⟩ := h.right
  have jf' : j.task? run.tid = some jt := by rw [jeq]; exact jf
  have sf' : s.task? run.tid = some st := by rw [seq]; exact sf
  obtain ⟨a,b,rho,ja,sb,rel⟩ := h.ext.pages
  have jspace : j.space? jt.space = some a := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,h.ext.jointSelected,jf'] using ja
  have sspace : s.space? st.space = some b := by
    simpa [KernelData.currentSpace?,KernelData.currentTask?,h.ext.soloSelected,sf'] using sb
  obtain ⟨readOnly,jalloc,salloc,_⟩ := h.ext.extra.repair.selected jt st a b jf' sf' jspace sspace
  obtain ⟨n,next,perm,kind,_⟩ := WriteCopy.pairedInstallation rel jspace sspace jalloc salloc start count top
  have ok := mappingReadOnly_of_top sspace readOnly next
  refine ⟨n,next,?_⟩
  rw [perm,kind]
  refine ⟨liveAfterGrow h.ext jf' sf' start count _ _ ok,openAfterGrow h.files _ _ _ _ _ _ _ _,?_,?_⟩
  · obtain ⟨x,y,eq⟩ := grow_shape j jt.space start count n.permissions n.kind
    rw [eq,jeq]
    exact ⟨_,_,rfl⟩
  · obtain ⟨x,y,eq⟩ := grow_shape s st.space start count n.permissions n.kind
    rw [eq,seq]
    exact ⟨_,_,rfl⟩

/-- What a finished attempt leaves. A return carries the relation on the final kernels, which
keep the site's task rows. A block leaves the standalone caller blocked in the call. -/
inductive RoundPost (run : ChildRun) (e : SyscallEntry) (j s : KernelData) :
    Outcome → KernelData → KernelData → Prop where
  | returned (v : BitVec 64) (kj ks : KernelData)
      (ext : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7) kj ks)
      (files : OpenAgree run.tid kj ks) (jcur : kj.current = j.current) (jtasks : kj.tasks = j.tasks)
      (scur : ks.current = s.current) (stasks : ks.tasks = s.tasks) (jno : NoKvm kj) (sno : NoKvm ks) :
      RoundPost run e j s (.returns v) kj ks
  | waited (kj ks : KernelData) (st : Task) (sw : Wait) (sc : ks.current = some run.tid)
      (sf : ks.task? run.tid = some st) (sp : st.phase = .blocked e sw) : RoundPost run e j s .blocked kj ks

private theorem blockedRest {k k' : KernelData} {answers rest cpu} (body : SysM Outcome)
    (ran : body.run ⟨k,answers,[],none,cpu⟩ = .ok (.blocked,⟨k',rest,[],none,cpu⟩)) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      if rest = [] then .ok ⟨.blocked,k',[]⟩ else .error (.input .extra) := by
  simp only [runOutcome,withDriverReleaseOnReturn,StateT.run_bind,ran,PipePass.ok_bind]
  cases rest <;> rfl

/-- **The paired grow-and-retry step.** A call whose handler is the retry loop around `body`,
with a paired attempt of `body` at every pair of related kernels. An accepted joint reply has
its standalone reply, through the same growths and the same erased answers, and the relation
holds after. A standalone file-end gap and a standalone block contradict the prefix theorem. -/
theorem growRetryReplyInv {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (I Q : KernelData → KernelData → Prop)
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (body : SysM Outcome)
    (dispatch : ∀ k answers, Syscalls.execute k (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) (Engine.cpuInfo P))
    (start : I j.external s.external)
    (keep : ∀ kj ks first count (m n : AddressSpace.Mapping), RoundSite run j.external s.external kj ks → I kj ks →
      kj.mappingAt? jt.space ((first+count)*BackingStore.pageSize) = some m →
      ks.mappingAt? st.space ((first+count)*BackingStore.pageSize) = some n →
      I (StackGrowth.grow kj jt.space first count m.permissions m.kind)
        (StackGrowth.grow ks st.space first count n.permissions n.kind))
    (one : ∀ kj ks answers, RoundSite run j.external s.external kj ks → I kj ks →
      WriteCopy.Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧
          ∀ v, x = .returns v → Q kj' ks')
        (body.run ⟨kj,answers,[],WriteCopy.failures jt.space [],Engine.cpuInfo P⟩)
        (body.run ⟨ks,answers,[],WriteCopy.failures st.space [],Engine.cpuInfo P⟩))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩
        ⟨s,.reply answers,next,events⟩ ∧
      runSem run (engineSocketView finish) next ∧
      ∃ kj ks, Returned kj finish.external ∧ Returned ks next.external ∧ Q kj ks := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  obtain ⟨result,ran,guard⟩ := je.accepted actual
  have accepted := ran
  rw [dispatch] at accepted
  have init : RoundSite run j.external s.external j.external s.external ∧ I j.external s.external :=
    ⟨⟨site.related.ext,site.files,⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩,start⟩
  have finished := WriteCopy.growingStacks_pair (ji := jt.space) (si := st.space) (cpu := Engine.cpuInfo P)
    body body (fun kj ks => RoundSite run j.external s.external kj ks ∧ I kj ks)
    (fun x y kj ks => x = y ∧ RoundPost run e j.external s.external x kj ks ∧ ∀ v, x = .returns v → Q kj ks)
    (fun kj ks ans mem => one kj ks ans mem.1 mem.2)
    (fun kj ks first count _ _ _ mem _ found => by
      obtain ⟨n,next,round⟩ := mem.1.install site.joint.found site.solo.found first count found
      exact ⟨n,next,round,keep kj ks first count _ n mem.1 mem.2 found next⟩)
    _ _ answers init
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
      Step.Result.ofStop]
  | both x y kj ks rest ok =>
    obtain ⟨rfl,post,extra⟩ := ok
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
        refine ⟨next,step,same,?_,kj,ks,retJ,retS,extra v rfl⟩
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

/-- **Grow and retry**, with a fact `Q` of the returned kernels and no further invariant of
the attempts. -/
theorem growRetryReplyWith {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (Q : KernelData → KernelData → Prop)
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (body : SysM Outcome)
    (dispatch : ∀ k answers, Syscalls.execute k (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) (Engine.cpuInfo P))
    (one : ∀ kj ks answers, RoundSite run j.external s.external kj ks →
      WriteCopy.Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧
          ∀ v, x = .returns v → Q kj' ks')
        (body.run ⟨kj,answers,[],WriteCopy.failures jt.space [],Engine.cpuInfo P⟩)
        (body.run ⟨ks,answers,[],WriteCopy.failures st.space [],Engine.cpuInfo P⟩))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩
        ⟨s,.reply answers,next,events⟩ ∧
      runSem run (engineSocketView finish) next ∧
      ∃ kj ks, Returned kj finish.external ∧ Returned ks next.external ∧ Q kj ks :=
  growRetryReplyInv (fun _ _ => True) Q launch ready safe hist live site body dispatch trivial
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun kj ks ans mem _ => one kj ks ans mem) actual

/-- **Grow and retry**, without a fact of the returned kernels. -/
theorem growRetryReply {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e) (body : SysM Outcome)
    (dispatch : ∀ k answers, Syscalls.execute k (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) =
        runOutcome k answers (withDriverReleaseOnReturn (growingStacks body)) (Engine.cpuInfo P))
    (one : ∀ kj ks answers, RoundSite run j.external s.external kj ks →
      WriteCopy.Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks')
        (body.run ⟨kj,answers,[],WriteCopy.failures jt.space [],Engine.cpuInfo P⟩)
        (body.run ⟨ks,answers,[],WriteCopy.failures st.space [],Engine.cpuInfo P⟩))
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  obtain ⟨next,step,same,sem,_⟩ := growRetryReplyWith (fun _ _ => True) launch ready safe hist live site body
    dispatch (fun kj ks ans mem => WriteCopy.Step.mapPost (one kj ks ans mem)
      (fun _ _ _ _ h => ⟨h.1,h.2,fun _ _ => trivial⟩)) actual
  exact ⟨next,step,same,sem⟩

/-! ## `write` and `writev` to the output pipe -/

private theorem mappedOfPtes {sp : AddressSpace} {store : BackingStore} (h : PtesAllocated sp store) :
    MappedPagesAllocated sp store := by
  intro v m id hit page
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨pte,row,⟨⟨off,region⟩,_,rfl⟩⟩ := hit
  exact decide_eq_true (h v pte id row page)

private def sinkFileAfter {k : KernelData} {raw : RawArguments} {id : PipeId} (a : SinkWriteFile k raw id)
    (spaces backing) (sp : AddressSpace)
    (atSpace : ({k with spaces,backing} : KernelData).currentSpace? = some sp) :
    SinkWriteFile {k with spaces,backing} raw id where
  table := a.table
  space := sp
  desc := ⟨a.desc.descriptor,a.desc.entry,a.desc.openFile,a.desc.descriptorPresent,a.desc.openFilePresent⟩
  selectedTable := a.selectedTable
  selectedSpace := atSpace
  number := a.number
  writable := a.writable
  target := a.target

/-- The relation reads the pipes only through the output bytes, and not the open descriptions. -/
theorem liveAfterPipes {tid : Tid} {left right : PipeId} {file : FileId} {j s u v : KernelData}
    (h : ChildExternal tid left right (LiveFiles tid file) j s)
    (jframe : PipesFilesFrame j u) (sframe : PipesFilesFrame s v)
    (sink : ((u.pipe? left).map fun p => p.buffers.flatMap (·.bytes)).getD [] =
      ((v.pipe? right).map fun p => p.buffers.flatMap (·.bytes)).getD []) :
    ChildExternal tid left right (LiveFiles tid file) u v := by
  obtain ⟨pj,fj,rfl⟩ := jframe
  obtain ⟨ps,fs,rfl⟩ := sframe
  exact ⟨⟨⟨h.extra.repair.minimum,h.extra.repair.guardGap,h.extra.repair.selected⟩,
    ⟨h.extra.inode.jointAllocated,h.extra.inode.soloAllocated,h.extra.inode.aliases⟩,
    h.extra.jointFds,h.extra.soloFds⟩,h.jointSelected,h.soloSelected,h.phase,h.faultAddress,sink,h.pages⟩

private def observedFile (k : KernelData) (id : OpenFileId) :=
  (k.openFiles.openFiles.get? id).map fun f => (f.offset,f.status)

/-- Waking the readers of a pipe changes only the readiness of epoll descriptions. -/
private theorem notifyObserved (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) (fd : OpenFileId) :
    observedFile (WriteChunks.notifyQueue k id p) fd = observedFile k fd := by
  change observedFile (({k with pipes := k.pipes.insert id p} : KernelData).notifyPipeReaders id
    (Poll.readableMask.setWidth 32)) fd = observedFile k fd
  simp only [observedFile,KernelData.notifyPipeReaders,OpenFileTable.mapEpolls,
    Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases k.openFiles.openFiles[fd]? with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    split <;> rfl

private theorem preservedFile {a b : KernelData} {id f}
    (same : observedFile a id = observedFile b id) (found : a.openFiles.openFiles.get? id = some f) :
    ∃ g, b.openFiles.openFiles.get? id = some g ∧ g.offset = f.offset ∧ g.status = f.status := by
  cases dest : b.openFiles.openFiles.get? id with
  | none => simp [observedFile,found,dest, -Std.TreeMap.get?_eq_getElem?] at same
  | some g =>
    simp only [observedFile,found,dest,Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
    exact ⟨g,rfl,same.1.symm,same.2.symm⟩

/-- The open-file agreement after both machines commit a queue and wake its readers. -/
theorem openAfterNotify {tid : Tid} {j s : KernelData} (files : OpenAgree tid j s)
    (jid sid : PipeId) (p q : LinuxUser.Pipe) :
    OpenAgree tid (WriteChunks.notifyQueue j jid p) (WriteChunks.notifyQueue s sid q) :=
  files.transport (fun t h => ⟨t,h,rfl⟩) (fun t h => ⟨t,h,rfl⟩) (fun _ => rfl) (fun _ => rfl)
    (fun id _ h => preservedFile (notifyObserved j jid p id).symm h)
    (fun id _ h => preservedFile (notifyObserved s sid q id) h)

/-- **`write` and `writev` to the output pipe, through every stack growth.** No access fact of
either machine is an input: each copy check is paired by the page relation, a check that grows
the stack grows it on both machines, and the call restarts. -/
theorem writeReplyGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (call : WriteCall)
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (a : SinkWriteFile j.external (Engine.syscallArguments e.context) run.sink)
    (b : SinkWriteFile s.external (Engine.syscallArguments e.context) soloPorts.sink)
    (layout : SinkLayoutAgree run j s)
    (flags : a.desc.openFile.hasFlag OpenFlags.O_NONBLOCK = b.desc.openFile.hasFlag OpenFlags.O_NONBLOCK)
    (range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  refine growRetryReply launch ready safe hist live site (call.body (Engine.syscallArguments e.context))
    (fun k ans => by rw [number]; cases call <;> rfl) (fun kj ks ans mem => ?_) actual
  obtain ⟨ext,files,⟨jsp,jbk,rfl⟩,⟨ssp,sbk,rfl⟩⟩ := mem
  obtain ⟨p,q,jq,sq,bufs,cache,jr,sr⟩ := layout jt site.joint.found (by simp [Task.exitWork,site.joint.phase])
  let kj : KernelData := {j.external with spaces := jsp,backing := jbk}
  let ks : KernelData := {s.external with spaces := ssp,backing := sbk}
  obtain ⟨x,y,rho,js,ss,rel⟩ := ext.pages
  have jtask : kj.currentTask? = some jt := by
    change j.external.currentTask? = _; simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  have stask : ks.currentTask? = some st := by
    change s.external.currentTask? = _; simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  have js : kj.currentSpace? = some x := js
  have ss : ks.currentSpace? = some y := ss
  have jspace : kj.space? jt.space = some x := by
    simpa only [KernelData.currentSpace?,jtask,Option.bind_some] using js
  have sspace : ks.space? st.space = some y := by
    simpa only [KernelData.currentSpace?,stask,Option.bind_some] using ss
  obtain ⟨_,jalloc,salloc,limits⟩ := ext.extra.repair.selected jt st x y site.joint.found site.solo.found
    jspace sspace
  have lj : NoKvm kj := ⟨site.joint.kvm.files,site.joint.kvm.vms⟩
  have ls : NoKvm ks := ⟨site.solo.kvm.files,site.solo.kvm.vms⟩
  let src := PipePass.SourcePair.ofChildSpace rel (mappedOfPtes jalloc) (mappedOfPtes salloc) js ss
  have check : WriteCopy.Checks kj ks jt.space st.space (Engine.cpuInfo P) := fun address length answers «ends» =>
    WriteCopy.checkUserAccess_at rel jspace sspace jtask stask (mappedOfPtes jalloc) (mappedOfPtes salloc)
      limits ext.extra.repair.minimum ext.extra.repair.guardGap .read address length answers «ends» _
  have rawStep := WriteCopy.writeBody_step call (sinkFileAfter a jsp jbk x js) (sinkFileAfter b ssp sbk y ss)
    src check p q jq sq bufs cache jr sr flags site.joint.current site.solo.current site.joint.found
    site.solo.found site.joint.phase site.solo.phase site.joint.quiet site.solo.quiet range small ans []
  apply WriteCopy.Step.mapPost rawStep
  rintro out _ left right ⟨rfl,h⟩
  refine ⟨rfl,?_⟩
  cases h with
  | plain v => exact .returned v kj ks ext files rfl rfl rfl rfl lj ls
  | pass pass =>
    obtain ⟨p2,q2,jq2,sq2,bufs2,_⟩ := pass.queues
    cases pass with
    | returned v p' q' bufs' cache' =>
      have lf := (PipePass.Choice.written p' 0).kept lj run.sink
      have rf := (PipePass.Choice.written q' 0).kept ls soloPorts.sink
      refine .returned v _ _ (liveAfterPipes ext ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_)
        (openAfterNotify files _ _ _ _) rfl rfl rfl rfl lf.2.2.2.2 rf.2.2.2.2
      rw [jq2,sq2]
      simp only [Option.map_some,Option.getD_some,bufs2]
    | waited kj' ks' jt' st' jw sw jc sc jf sf jp sp queues => exact .waited _ _ st' sw sc sf sp

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
