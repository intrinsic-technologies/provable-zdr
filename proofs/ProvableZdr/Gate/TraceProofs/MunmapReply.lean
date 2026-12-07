import ProvableZdr.Gate.TraceProofs.GeneratedSyscall
import ProvableZdr.Gate.TraceProofs.TrackedFile
import ProvableZdr.Gate.TraceProofs.CheckpointPageAliases
import ProvableZdr.Gate.TraceProofs.RegularRead
import LinuxUserProofs.Process.MunmapPair
import LinuxUserProofs.Step.SyscallReplies

/-! Replay every admitted munmap reply, including an error that splits the range. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

private abbrev selectedSpace := LinuxUserProofs.Memory.space
private abbrev selectedId := LinuxUserProofs.Memory.spaceId

private theorem unmap_tables (k : KernelData) {sp args} (ch : Munmap.Choice sp args) :
    let u := (Munmap.effect k (selectedId k) args ch).kernel
    u = {k with spaces := u.spaces} := by
  cases ch <;> by_cases valid : Munmap.valid args = true <;>
    simp [Munmap.effect, valid, KernelData.unmapPages, KernelData.modifySpace, Effect.returning]

private theorem unmap_apic {k : KernelData} (h : NoKvm k) (args : Munmap.Arguments) :
    k.drivers.kvm.apicOverlaps (selectedId k) args.address.toNat (Range.byteLength args.length) = false := by
  simp [Kvm.State.apicOverlaps, h.vms]

/-- lean-x86 stops at a gap (`Munmap.taggedAddress`) for arguments that are valid only
without their tag bits: such a call has no successful run. -/
private theorem unmap_tagged_stops {args : Munmap.Arguments} {ctx}
    (tagged : Munmap.validOnlyUntagged args = true) :
    (Munmap.execute args).run ctx = .error (.gap Munmap.taggedAddress) := by
  unfold Munmap.execute
  rw [tagged]
  rfl

/-- An accepted munmap run has arguments that are not valid only without their tag bits. -/
private theorem unmap_untagged {k : KernelData} {args : Munmap.Arguments} {answers result}
    (ran : Syscalls.run k answers (Munmap.execute args) profileCpu = .ok result) :
    Munmap.validOnlyUntagged args = false := by
  cases tagged : Munmap.validOnlyUntagged args
  · rfl
  · exfalso
    have stop : Syscalls.run k answers (Munmap.execute args) profileCpu =
        .error (.gap Munmap.taggedAddress) := by
      unfold Syscalls.run Syscalls.runOutcome Munmap.execute
      rw [tagged]
      rfl
    rw [stop] at ran
    cases ran

private theorem unmap_dispatch {s tid t e} (site : StartupCall.Pending s tid t e)
    (raw : RawArguments) (answers : List Answer) :
    Syscalls.execute s.external Munmap.number raw answers profileCpu =
      Syscalls.run s.external answers (Munmap.execute (Munmap.Arguments.decode raw)) profileCpu := by
  cases tagged : Munmap.validOnlyUntagged (Munmap.Arguments.decode raw)
  case true =>
    apply LinuxUserProofs.KvmRelease.withDriverReleaseOnReturn_run
    intro value context ran
    rw [unmap_tagged_stops tagged] at ran
    cases ran
  apply LinuxUserProofs.SyscallReplies.munmap_withDriverReleaseOnReturn_run
  · exact unmap_apic site.kvm _
  · exact tagged
  · intro ch
    have clean : NoKvm (Munmap.effect s.external (selectedId s.external) _ ch).kernel := by
      rw [unmap_tables s.external ch]
      exact ⟨site.kvm.files,site.kvm.vms⟩
    exact clean.allKvmReferenced
  · simp [KernelData.currentTask?,site.current,site.found]

private theorem unmap_reply {s tid t e args answers} (site : StartupCall.Pending s tid t e)
    (number : e.context.get .rax &&& 0xffffffff = Munmap.number)
    (decoded : Munmap.Arguments.decode (Engine.syscallArguments e.context) = args)
    (untagged : Munmap.validOnlyUntagged args = false)
    (ch : Munmap.Choice (selectedSpace s.external) args) (packet : answers = ch.toAnswers)
    (selected : s.external.currentSpace? = some (selectedSpace s.external))
    (areas : Rseq.areasKept s.external (Munmap.effect s.external (selectedId s.external) args ch).kernel = true) :
    let eff := Munmap.effect s.external (selectedId s.external) args ch
    ReturningReply s tid e answers eff.kernel t e eff.value [] := by
  intro eff
  have ht := unmap_tables s.external ch
  refine ⟨?_,(congrArg KernelData.current ht).trans site.current,?_,site.phase,site.quiet,site.refresh,areas⟩
  · rw [number,unmap_dispatch site,decoded,packet]
    exact LinuxUserProofs.Syscalls.munmap_run_answers s.external args ch (unmap_apic site.kvm args)
      untagged selected
  · exact (congrArg (fun k : KernelData => k.task? tid) ht).trans site.found

/-- Restore the selected task and repair facts after two local space-table updates.
The handler establishes the new mapped bytes and the allocation bound. -/
theorem childExternal_of_vmUpdate {tid left right j s jk sk a b u v rho} {jt st : Task}
    (prior : ChildExternal tid left right (RepairResources tid) j s)
    (tablesJ : jk = {j with spaces := jk.spaces, backing := jk.backing}) (tablesS : sk = {s with spaces := sk.spaces, backing := sk.backing})
    (foundJ : j.task? tid = some jt) (foundS : s.task? tid = some st)
    (jpre : j.currentSpace? = some a) (spre : s.currentSpace? = some b)
    (jpost : jk.currentSpace? = some u) (spost : sk.currentSpace? = some v)
    (pair : ChildSpace rho u v jk.backing sk.backing)
    (allocated : PtesAllocated u jk.backing ∧ PtesAllocated v sk.backing)
    (files : PrivateFilesReadOnly v) :
    ChildExternal tid left right (RepairResources tid) jk sk := by
  have jT : jk.task? tid = some jt := (congrArg (fun k : KernelData => k.task? tid) tablesJ).trans foundJ
  have sT : sk.task? tid = some st := (congrArg (fun k : KernelData => k.task? tid) tablesS).trans foundS
  have jC := (congrArg KernelData.current tablesJ).trans prior.jointSelected
  have sC := (congrArg KernelData.current tablesS).trans prior.soloSelected
  have selected {k : KernelData} {tid t sp} (cur : k.current = some tid) (row : k.task? tid = some t)
      (mapped : k.currentSpace? = some sp) : k.space? t.space = some sp := by
    simpa only [KernelData.currentSpace?,KernelData.currentTask?,cur,row,Option.bind_some] using mapped
  refine ⟨⟨?_,?_,?_⟩,jC,sC,?_,?_,?_,⟨u,v,rho,jpost,spost,pair⟩⟩
  · rw [tablesJ,tablesS]; exact prior.extra.minimum
  · rw [tablesJ,tablesS]; exact prior.extra.guardGap
  · intro t w x y jrow srow jm sm
    obtain rfl := Option.some.inj (jrow.symm.trans jT)
    obtain rfl := Option.some.inj (srow.symm.trans sT)
    obtain rfl := Option.some.inj (jm.symm.trans (selected jC jT jpost))
    obtain rfl := Option.some.inj (sm.symm.trans (selected sC sT spost))
    refine ⟨files,allocated.1,allocated.2,?_⟩
    rw [tablesJ,tablesS]
    exact (prior.extra.selected _ _ a b foundJ foundS
      (selected prior.jointSelected foundJ jpre) (selected prior.soloSelected foundS spre)).2.2.2
  · rw [tablesJ,tablesS]; exact prior.phase
  · rw [tablesJ,tablesS]; exact prior.faultAddress
  · rw [tablesJ,tablesS]; exact prior.sink

/-- The engine's task row and every descriptor table survive the reply: the handler changed
only address spaces, and the return changes only the caller's phase. -/
def KeepsTables (tid : Tid) (k u : KernelData) : Prop :=
  (∀ t, k.task? tid = some t → ∃ t', u.task? tid = some t' ∧ t'.fileTable = t.fileTable) ∧
    (∀ id, u.fileTable? id = k.fileTable? id) ∧ u.openFiles = k.openFiles ∧
    ∀ t', u.task? tid = some t' → ∃ t, k.task? tid = some t ∧ t.fileTable = t'.fileTable

end ProvableZdr.Gate.FrameProofs
