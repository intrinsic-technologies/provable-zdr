import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.TraceProofs.MprotectReply
import LinuxUserProofs.Process.MmapPair

/-! Child replay for mmap's anonymous allocation and fixed replacement. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

private abbrev vm := LinuxUserProofs.Memory.space
private abbrev sid := LinuxUserProofs.Memory.spaceId

private abbrev AnonChoice (k : KernelData) (args : Mmap.Arguments) :=
  Mmap.Choice (vm k) k.placementFloor args (Mmap.Form.ofAnonymous args)

private theorem map_tables (k : KernelData) {args} (ch : AnonChoice k args) :
    let u := (Mmap.effect k (sid k) (vm k) args ch).kernel
    u = {k with spaces := u.spaces, backing := u.backing} := by
  cases off : args.offset.toNat % BackingStore.pageSize != 0
  · cases ch with
    | failed err ok =>
      cases early : args.replaces && (Mmap.validate (vm k) k.capMmapFloor args args.addressHint.toNat).isNone <;>
        simp only [Mmap.effect,off,Bool.false_eq_true,↓reduceIte,Mmap.Choice.resolve,early,Effect.returning] <;> rfl
    | allocated addr =>
      cases test : Mmap.validate (vm k) k.capMmapFloor args addr.val <;>
        simp only [Mmap.effect,off,Bool.false_eq_true,↓reduceIte,Mmap.Choice.resolve,test,Effect.returning] <;> rfl
    | failedAfterUnmap err fixed ok =>
      cases test : Mmap.validate (vm k) k.capMmapFloor args args.addressHint.toNat <;>
        simp only [Mmap.effect,off,Bool.false_eq_true,↓reduceIte,Mmap.Choice.resolve,test,Effect.returning] <;> rfl
  · simp only [Mmap.effect,off,↓reduceIte,Effect.returning]

private theorem map_apic {k : KernelData} (no : NoKvm k) (args : Mmap.Arguments) :
    (args.replaces && k.drivers.kvm.apicOverlaps (sid k) args.addressHint.toNat (Range.byteLength args.length)) = false := by
  simp [Kvm.State.apicOverlaps,no.vms]

private theorem map_dispatch {s tid t e} (site : StartupCall.Pending s tid t e) (raw : RawArguments)
    (supported : Mmap.supported (Mmap.Arguments.decode raw) = true) (answers : List Answer) :
    Syscalls.execute s.external Mmap.number raw answers profileCpu =
      Syscalls.run s.external answers (Mmap.execute (Mmap.Arguments.decode raw)) profileCpu := by
  apply LinuxUserProofs.SyscallReplies.mmap_withDriverReleaseOnReturn_run
  · exact supported
  · exact map_apic site.kvm _
  · intro choice
    have no : NoKvm (Mmap.effect s.external (sid s.external) (vm s.external) _ choice).kernel := by
      rw [map_tables s.external choice]
      exact ⟨site.kvm.files,site.kvm.vms⟩
    exact no.allKvmReferenced
  · simp [KernelData.currentTask?,site.current,site.found]

private theorem map_reply {s tid t e args answers} (site : StartupCall.Pending s tid t e)
    (number : e.context.get .rax &&& 0xffffffff = Mmap.number) (argsEq : Mmap.Arguments.decode (Engine.syscallArguments e.context) = args)
    (supported : Mmap.supported args = true) (ch : AnonChoice s.external args) (packet : answers = ch.toAnswers)
    (space : s.external.currentSpace? = some (vm s.external))
    (areas : Rseq.areasKept s.external (Mmap.effect s.external (sid s.external) (vm s.external) args ch).kernel = true) :
    let eff := Mmap.effect s.external (sid s.external) (vm s.external) args ch
    ReturningReply s tid e answers eff.kernel t e eff.value [] := by
  intro eff
  have tables := map_tables s.external ch
  refine ⟨?_,(congrArg KernelData.current tables).trans site.current,?_,site.phase,site.quiet,site.refresh,areas⟩
  · subst args
    rw [number,map_dispatch site _ supported,packet]
    exact LinuxUserProofs.Syscalls.mmap_run_answers _ _ ch supported (map_apic site.kvm _) space
  · exact (congrArg (fun k : KernelData => k.task? tid) tables).trans site.found

/-- Both anonymous flag combinations in the runq register rules select the
ordinary anonymous dispatcher. -/
theorem runq_anonymous_mmap_supported (raw : RawArguments)
    (flags : raw.arg4 = Llama2c.MAP_PRIVATE_ANON ∨ raw.arg4 = Llama2c.MAP_PRIVATE_ANON_FIXED) :
    Mmap.supported (Mmap.Arguments.decode raw) = true := by
  rcases flags with h | h <;>
    simp only [Mmap.supported,Mmap.Arguments.decode,Mmap.Arguments.hasFlag,Mmap.Arguments.mappingType,h] <;> decide

/-- Complete either mmap path after the two syscall handlers have returned.
The updated page tables and the live solo prefix supply the next repair invariant. -/
theorem paired_profile_vm_states {j s tid jt st e answers left right finish events initial ports history u v value}
    (prior : Rel (ChildExternal tid left right (RepairResources tid)) Flags.none j s)
    (event : j.Current_Event = .No_Event)
    (je : PendingEntry j tid jt e) (se : PendingEntry s tid st e)
    (jl : ReturningReply j tid e answers u jt e value []) (sl : ReturningReply s tid e answers v st e value [])
    (jsp : j.external.currentSpace? = some (LinuxUserProofs.Memory.space j.external)) (ssp : s.external.currentSpace? = some (LinuxUserProofs.Memory.space s.external))
    (update : SpaceUpdatePair j.external s.external (LinuxUserProofs.Memory.spaceId j.external) (LinuxUserProofs.Memory.spaceId s.external) u v)
    (safe : Llama2c.PrefixSafe initial tid ports) (before : AdmittedEdges initial history s)
    (live : ∀ edge ∈ history, Ladder.exitStatus? edge.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    finish = replyAfter j tid u jt e value ∧ events = [] ∧
      Engine.step P s (.reply answers) = .next (replyAfter s tid v st e value) events ∧
      SameChildStep tid left right ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,replyAfter s tid v st e value,events⟩ ∧
      ProfileEntry tid left right ⟨false,false,true⟩ (RepairResources tid) finish (replyAfter s tid v st e value) := by
  have row {k : KernelData} {t id sp} (curr : k.current = some id) (found : k.task? id = some t)
      (space : k.currentSpace? = some sp) : k.space? t.space = some sp := by
    simpa only [KernelData.currentSpace?,KernelData.currentTask?,curr,found,Option.bind_some] using space
  have tj : u = {j.external with spaces := u.spaces, backing := u.backing} := update.jointTables
  have ts : v = {s.external with spaces := v.spaces, backing := v.backing} := update.soloTables
  have queue : Llama2c.pipeBytes {j with external := u} left = Llama2c.pipeBytes {s with external := v} right := by
    rw [tj,ts]
    exact prior.ext.sink
  obtain ⟨jh,sh,same,_⟩ := pair_returning_reply je se jl sl (accepted_return_normal je jl.executed actual) prior.ext.sink queue
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (jh.symm.trans actual)
  obtain ⟨a,b,rename,jm,sm,related,jbound,sbound⟩ := update.images
  have atCurrent {u k : KernelData} {id t sp} (cur : k.current = some id) (task : k.task? id = some t)
      (tables : u = {k with spaces := u.spaces, backing := u.backing}) (image : u.space? (sid k) = some sp) :
      u.currentSpace? = some sp := by
    have curr : k.currentTask? = some t := by simp [KernelData.currentTask?,cur,task]
    have now : u.currentTask? = some t := by rw [tables]; exact curr
    simpa only [KernelData.currentSpace?,now,Option.bind_some,sid,LinuxUserProofs.Memory.spaceId,curr,Option.map_some,Option.getD_some]
      using image
  have jp := atCurrent je.current je.found tj jm
  have sp := atCurrent se.current se.found ts sm
  have files : PrivateFilesReadOnly b := by
    have allowed := safe_after_decision safe before live sh
    have task' : (replyAfter s tid v st e value).external.task? tid = some {st with phase := .user} := by
      simp only [replyAfter,VM.returned,task?_setTask,ite_true]
    have atSpace := row sl.current sl.found sp
    have permissions := (allowed.mapped _ _ task' atSpace).1
    intro start region file found kind
    exact (permissions start region file found (kind ▸ rfl)).2.2.1
  have eff := childExternal_of_vmUpdate prior.ext tj ts je.found se.found jsp ssp jp sp related ⟨jbound,sbound⟩ files
  exact ⟨rfl,rfl,sh,same,profileEntry_returned prior eff jl.found sl.found event⟩

end ProvableZdr.Gate.FrameProofs
