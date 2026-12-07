import ProvableZdr.Gate.Proof.EngineProjection.BreakPlan
import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietBase

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory Extra.EngineReplay LinuxUserProofs.VM
open BreakPlan

private theorem breakFrame (op : BreakPlan.Action) (k : KernelData) (space : AddressSpaceId) (sp : AddressSpace)
    (args : Brk.Arguments) :
    let u := op.kernel k space sp args
    u.current = k.current ∧ u.tasks = k.tasks ∧ (NoKvm k → NoKvm u) := by
  intro u
  cases op with
  | keep | splitRange => exact ⟨rfl,rfl,fun h => ⟨h.files,h.vms⟩⟩
  | move =>
    dsimp only [u,BreakPlan.Action.kernel]
    split <;> first | exact ⟨rfl,rfl,fun h => ⟨h.files,h.vms⟩⟩ | (split <;> exact ⟨rfl,rfl,fun h => ⟨h.files,h.vms⟩⟩)

private theorem breakReadError {old after answers op err} (bad : Response.read op old after answers = .error err) :
    ∃ code, err = .input code := by
  cases op with
  | immediate => cases bad
  | choice unresolved =>
    cases answers with
    | nil => cases bad; exact ⟨_,rfl⟩
    | cons a rest =>
      cases a <;> simp only [Response.read] at bad <;> try (cases bad <;> exact ⟨_,rfl⟩)
      repeat' first | contradiction | (cases bad; exact ⟨_,rfl⟩) | split at bad

private theorem breakReadPrefix {r start finish answers op rest}
    (found : Response.read r start finish answers = .ok (op,rest)) :
    ∃ head, ∀ tail, Response.read r start finish (head ++ tail) = .ok (op,tail) := by
  cases r with
  | immediate a => cases found; exact ⟨[],fun _ => rfl⟩
  | choice unresolved =>
    cases answers with
    | nil => cases found
    | cons a xs =>
      refine ⟨[a],fun tail => ?_⟩
      cases a <;> simp only [List.cons_append,List.nil_append,Response.read] at found ⊢ <;> try (cases found <;> rfl)
      case error err =>
        by_cases limited : err = Errno.ENOSPC ∧ unresolved = true
        · rw [if_pos limited] at found ⊢; cases found; rfl
        · rw [if_neg limited] at found ⊢
          by_cases failed : err = Errno.ENOMEM ∧ (finish != start) = true
          · rw [if_pos failed] at found ⊢; cases found; rfl
          · rw [if_neg failed] at found ⊢; cases found

private theorem breakRaw {k t sp p raw response answers}
    (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp) (proc : k.currentProcess? = some p)
    (change_ : breakUnchanged sp raw = false)
    (decision : classify sp p.limits k.stackGuardGap k.capMmapFloor (Brk.Arguments.decode raw) = .ok response) :
    let c : Context := ⟨k,answers,[],none,profileCpu⟩
    (Brk.execute (Brk.Arguments.decode raw)).run c = response.run t.space sp (Brk.Arguments.decode raw) c := by
  intro c
  rw [BreakPlan.run _ c task vm proc]
  change (if breakUnchanged sp raw then _ else _) = _
  rw [change_,decision]; rfl

private theorem breakFailure {k t sp p raw err} (task : k.currentTask? = some t)
    (vm : k.currentSpace? = some sp) (proc : k.currentProcess? = some p) (change_ : breakUnchanged sp raw = false)
    (decision : classify sp p.limits k.stackGuardGap k.capMmapFloor (Brk.Arguments.decode raw) = .error err) (answers : List Answer) :
    Syscalls.execute k Brk.number raw answers profileCpu = .error err := by
  let c : Context := ⟨k,answers,[],none,profileCpu⟩
  apply runOutcome_release_error k answers (Outcome.returns <$> Brk.execute (Brk.Arguments.decode raw)) err
  rw [StateT.run_map,BreakPlan.run _ c task vm proc]
  change _ <$> (if breakUnchanged sp raw then _ else _) = _
  rw [change_,decision]; rfl

private theorem breakMissingProcess {k t sp raw} (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp)
    (missing : k.currentProcess? = none) (change_ : breakUnchanged sp raw = false) :
    Syscalls.execute k Brk.number raw [] profileCpu = .error (.invariant "the current task's process is missing") := by
  let c : Context := ⟨k,[],[],none,profileCpu⟩
  let args := Brk.Arguments.decode raw
  have tAt : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,c,StateT.run_bind,task]; rfl
  have spAt : getAddressSpace.run c = .ok (sp,c) := by simp [getAddressSpace,c,StateT.run_bind,vm]; rfl
  have cAt : (get : SysM Context).run c = .ok (c,c) := rfl
  have absent : getProcess.run c = .error (.invariant "the current task's process is missing") := by
    simp [c,getProcess,StateT.run_bind,missing]; rfl
  apply runOutcome_release_error k [] (Outcome.returns <$> Brk.execute args) _
  change (Outcome.returns <$> Brk.execute args).run c = _
  rw [StateT.run_map,Brk.execute,
    (privconst% ProvableZdr.Gate.Proof.EngineProjection.BreakPlan ProvableZdr.Gate.Proof.EngineProjectionCases.BreakPlan.bind_run) tAt,
    (privconst% ProvableZdr.Gate.Proof.EngineProjection.BreakPlan ProvableZdr.Gate.Proof.EngineProjectionCases.BreakPlan.bind_run) spAt,
    (privconst% ProvableZdr.Gate.Proof.EngineProjection.BreakPlan ProvableZdr.Gate.Proof.EngineProjectionCases.BreakPlan.bind_run) cAt]
  dsimp only
  have cond : ¬ ((args.address.toNat == sp.programBreak.current || args.address.toNat < sp.programBreak.start ||
      args.address.toNat > Range.taskSize) = true) := by change ¬ breakUnchanged sp raw = true; rw [change_]; decide
  rw [ite_eq_right cond,StateT.run_bind,absent]
  rfl

private def breakOverlap (act : BreakPlan.Action) (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace)
    (raw : RawArguments) : Bool :=
  (act matches .move) && shrinkProtected k id sp (Brk.Arguments.decode raw)

private theorem breakAcceptedBody {k t sp p raw response op answers rest}
    (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp) (proc : k.currentProcess? = some p)
    (change_ : breakUnchanged sp raw = false)
    (decision : classify sp p.limits k.stackGuardGap k.capMmapFloor (Brk.Arguments.decode raw) = .ok response)
    (read : response.read (BackingStore.pageCount sp.programBreak.current) (BackingStore.pageCount raw.arg1.toNat)
      answers = .ok (op,rest)) :
    (Outcome.returns <$> Brk.execute (Brk.Arguments.decode raw)).run ⟨k,answers,[],none,profileCpu⟩ =
      if breakOverlap op k t.space sp raw then .error (.gap "brk shrink over a KVM APIC-access page")
      else .ok (.returns (op.value sp (Brk.Arguments.decode raw)),
        ⟨op.kernel k t.space sp (Brk.Arguments.decode raw),rest,[],none,profileCpu⟩) := by
  rw [StateT.run_map,breakRaw task vm proc change_ decision]
  unfold Response.run
  dsimp only
  change response.read _ (BackingStore.pageCount (Brk.Arguments.decode raw).address.toNat) answers = .ok (op,rest) at read
  rw [read]
  cases op <;> simp only [bind,Except.bind,BreakPlan.Action.finish,breakOverlap,Bool.false_and,
    Bool.true_and,Bool.false_eq_true,↓reduceIte] <;> first | rfl | (split <;> rfl)

private theorem breakRejected {k t sp p raw resp answers err}
    (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp) (proc : k.currentProcess? = some p)
    (change_ : breakUnchanged sp raw = false)
    (decision : classify sp p.limits k.stackGuardGap k.capMmapFloor (Brk.Arguments.decode raw) = .ok resp)
    (bad : resp.read (BackingStore.pageCount sp.programBreak.current) (BackingStore.pageCount raw.arg1.toNat)
      answers = .error err) : Syscalls.execute k Brk.number raw answers profileCpu = .error err := by
  apply runOutcome_release_error _ _ (Outcome.returns <$> Brk.execute (Brk.Arguments.decode raw)) _
  rw [StateT.run_map,breakRaw task vm proc change_ decision]
  change resp.read _ (BackingStore.pageCount (Brk.Arguments.decode raw).address.toNat) answers = .error err at bad
  simp only [Response.run,bad,bind,Except.bind]; rfl

/-- lean-x86 `brk` refuses growth from below `KernelData.capMmapFloor`. At a
matched pending call the joint and standalone floors agree: neither engine task holds
`CAP_SYS_RAWIO` (the recorded joint site, `Src.soloCapInputs`) and both kernels carry the
deployed DAC `vm.mmap_min_addr`. -/
theorem matchedCapFloor {h s w i q run joint b req weights loaded past solo}
    (inv : Invariant installed h s w) (safe : Llama2c.PrefixConfined engineElf)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (other : KernelData.PendingSyscall solo.external run.tid) :
    s.external.capMmapFloor = solo.external.capMmapFloor := by
  obtain ⟨sel,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨sel',found',_⟩ := pendingSyscall_lookup other
  obtain ⟨_,resume⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineCredsJoint
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.resume_of_syscall) found phase
  have record : Src.RecordedReplySource run loaded s solo :=
    ⟨h,w,i,q,joint,b,req,weights,past,inv,inv.sourceFacts,rec,cur,launch,pre,source⟩
  obtain ⟨_,_,_,_,_,_,_,clear⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineCredsJoint
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.atRecord) record resume
  have jointRaw : call.task.credentials.capabilities.sysRawio = false :=
    clear call.task found (fun w bad => by rw [phase] at bad; cases bad)
  have jointDac : s.external.dacMmapMinAddr = .known 4096 :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineCredsJoint
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.dacFloor_source) inv inv.sourceFacts
  obtain ⟨soloRaw,soloDac⟩ := Src.soloCapInputs launch safe pre.history.admitted live found'
  exact LinuxLemmas.capMmapFloor_eq
    (by simp [KernelData.currentTask?,sel,found])
    (by simp [KernelData.currentTask?,sel',found'])
    (jointRaw.trans soloRaw.symm) (jointDac.trans soloDac.symm)

/-- A matched brk call has the same refusal and packet policy in both heaps.
A solo APIC stop is excluded by prefix safety. Each permitted kernel edit
keeps the pending caller and returns an ordinary value. -/
theorem breakSafe {h s w run past solo loaded answers}
    (inv : Invariant installed h s w) (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (other : KernelData.PendingSyscall solo.external run.tid)
    (pending : s.external.pendingSyscall? run.tid = some call) (soloAt : solo.external.pendingSyscall? run.tid = some other)
    (entry : other.entry = call.entry) (number : Engine.syscallNumber call.entry.context = Brk.number)
    (floor : s.external.capMmapFloor = solo.external.capMmapFloor) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let args := Brk.Arguments.decode raw
  let a := LinuxUserProofs.Memory.space s.external
  cases changed : breakUnchanged a raw with
  | true => exact breakQuerySafe inv image safe hist live source call other pending soloAt entry number changed
  | false =>
    have site := pendingSite inv image call
    have vm := pendingSpace image call
    obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
    obtain ⟨sSel,sRow,_⟩ := pendingSyscall_lookup other
    have jt : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,row]
    have st : solo.external.currentTask? = some other.task := by simp [KernelData.currentTask?,sSel,sRow]
    have mode := source.context call.task row (.inr (.inr ⟨_,phase⟩))
    obtain ⟨_,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [row,phase])
    obtain ⟨j,b,_,left,right,pages⟩ := rel.ext.pages
    obtain rfl := Option.some.inj (left.symm.trans vm)
    have heap : a.programBreak = b.programBreak := pages.programBreak
    have sChanged : breakUnchanged b raw = false := by simpa only [breakUnchanged,← heap] using changed
    have onlyInput {packet err} (failed : Syscalls.execute solo.external Brk.number raw packet profileCpu = .error err) :
        ∃ e, err = .input e := by
      apply soloInputError safe hist live other soloAt
      rw [entry,number]; exact failed
    obtain ⟨proc,pAt,_⟩ := Sub.KfFields.ChildQuiet.group_of_task inv.sourceFacts.machine row
    have jp : s.external.currentProcess? = some proc := by simp [KernelData.currentProcess?,jt,pAt]
    obtain ⟨stand,spAt⟩ : ∃ p, solo.external.currentProcess? = some p := by
      cases known : solo.external.currentProcess? with
      | some p => exact ⟨p,rfl⟩
      | none => obtain ⟨_,bad⟩ := onlyInput (breakMissingProcess st right known sChanged); cases bad
    have sGroup : solo.external.process? other.task.process = some stand := by
      simpa only [KernelData.currentProcess?,st,Option.bind_some] using spAt
    have spaceAt {k : KernelData} {t id sp} (cur : k.current = some id) (found : k.task? id = some t)
        (vm : k.currentSpace? = some sp) : k.space? t.space = some sp := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,cur,Option.bind_some,found] using vm
    have repair := rel.ext.extra.repair
    have resources := repair.selected _ _ _ _ row sRow (spaceAt sel row vm) (spaceAt sSel sRow right)
    have limits : proc.limits = stand.limits := by
      simpa only [KernelData.limits?,pAt,sGroup,Option.map_some,Option.getD_some] using resources.2.2.2
    have same : classify a proc.limits s.external.stackGuardGap s.external.capMmapFloor args =
        classify b stand.limits solo.external.stackGuardGap solo.external.capMmapFloor args := by
      rw [limits,repair.guardGap,floor]; exact classify_eq pages _ _ _ _
    have rejected {err} (failed : Syscalls.execute s.external Brk.number raw answers profileCpu = .error (.input err)) :
        Quiet.SafeResult (Engine.step P s (.reply answers)) := by
      rw [pendingResult inv call pending,number]
      change Quiet.SafeResult (match Syscalls.execute s.external Brk.number raw answers profileCpu with
        | .error err => .ofStop (.syscall Brk.number.toNat) err
        | .ok r => Engine.completeSyscall P s run.tid r)
      rw [failed]; trivial
    cases chosen : classify a proc.limits s.external.stackGuardGap s.external.capMmapFloor args with
    | error err =>
      have sErr := breakFailure st right spAt sChanged (same.symm.trans chosen) []
      obtain ⟨code,rfl⟩ := onlyInput sErr
      exact rejected (breakFailure jt vm jp changed chosen answers)
    | ok response =>
      have soloPlan := same.symm.trans chosen
      cases parse : response.read (BackingStore.pageCount a.programBreak.current)
          (BackingStore.pageCount raw.arg1.toNat) answers with
      | error err =>
        obtain ⟨code,rfl⟩ := breakReadError parse
        exact rejected (breakRejected jt vm jp changed chosen parse)
      | ok result =>
        obtain ⟨op,rest⟩ := result
        have sParse := parse
        rw [heap] at sParse
        obtain ⟨head,accept⟩ := breakReadPrefix sParse
        let body := Outcome.returns <$> Brk.execute args
        have sClear : breakOverlap op solo.external other.task.space b raw = false := by
          cases apic : breakOverlap op solo.external other.task.space b raw with
          | false => rfl
          | true =>
            have bad := breakAcceptedBody st right spAt sChanged soloPlan (accept [])
            rw [ite_eq_left apic] at bad
            have failed : Syscalls.execute solo.external Brk.number raw (head ++ []) profileCpu = .error _ :=
              runOutcome_release_error _ _ body _ bad
            obtain ⟨_,impossible⟩ := onlyInput failed; cases impossible
        have frameS := breakFrame op solo.external other.task.space b args
        have stAfter : (op.kernel solo.external other.task.space b args).currentTask? = some other.task := by
          simp only [KernelData.currentTask?,frameS.1,sSel,Option.bind_some,KernelData.task?,frameS.2.1]; exact sRow
        obtain ⟨packet,next,ran⟩ := returnPacket body head profileCpu stAfter (fun suffix => by
          have bodyAt := breakAcceptedBody st right spAt sChanged soloPlan (accept suffix)
          simpa only [sClear,Bool.false_eq_true,ite_false] using bodyAt)
        have soloExec : Syscalls.execute solo.external (Engine.syscallNumber other.entry.context)
            (Engine.syscallArguments other.entry.context) packet profileCpu =
            .ok ⟨.returns (op.value b args),next,[]⟩ := by
          rw [entry,number]; exact ran
        have normal := soloReturningNormal safe hist live other soloAt soloExec rfl
        have eqValue : op.value a args = op.value b args := by cases op <;> simp [BreakPlan.Action.value,heap]
        have jClear : breakOverlap op s.external call.task.space a raw = false := by
          simp [breakOverlap,shrinkProtected,KernelData.driverProtects,Kvm.State.apicOverlaps,site.kvm.vms]
        have jRun := breakAcceptedBody jt vm jp changed chosen parse
        rw [jClear] at jRun
        let nextJ := op.kernel s.external call.task.space a args
        have kept := breakFrame op s.external call.task.space a args
        have present : nextJ.currentTask? = some call.task := by
          simp only [nextJ,KernelData.currentTask?,kept.1,sel,Option.bind_some,KernelData.task?,kept.2.1]; exact row
        have dispatch : Syscalls.execute s.external Brk.number raw answers profileCpu =
            if rest = [] then .ok ⟨.returns (op.value a args),nextJ,[]⟩ else .error (.input .extra) :=
          runOutcome_release_rest _ _ answers rest _ _ jRun (kept.2.2 site.kvm).allKvmReferenced
            (Option.isSome_of_eq_some present)
        by_cases empty : rest = []
        · rw [ite_eq_left empty] at dispatch
          rw [pendingResult inv call pending,number]
          change Quiet.SafeResult (match Syscalls.execute s.external Brk.number raw answers profileCpu with
            | .error err => .ofStop (.syscall Brk.number.toNat) err
            | .ok r => Engine.completeSyscall P s run.tid r)
          rw [dispatch]
          have found : nextJ.task? run.tid = some call.task := by simpa only [nextJ,KernelData.task?,kept.2.1] using row
          obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of (kept.1.trans sel) found phase
          apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
            inv.sourceFacts.machine.childCalls.rseq
          exact ⟨eqValue ▸ normal,ref,atRef,task ▸ site.quiet,task ▸ site.refresh⟩
        · rw [ite_eq_right empty] at dispatch; exact rejected dispatch

end ProvableZdr.Gate.Proof.EngineProjectionCases
