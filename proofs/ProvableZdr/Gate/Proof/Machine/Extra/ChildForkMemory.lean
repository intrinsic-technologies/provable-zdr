import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackPreparedRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackPost

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86 X86.Helpers

/-- The measured text and anonymous writable BSS of the child's own image. -/
def ForkMemory (s : KernelState) (tid : Tid) : Prop :=
  ∀ t, s.external.task? tid = some t → VM.CodeInSpace Img.image s.external t.space ∧
    ∀ a, Pid1BssAddress a → ∃ sp m pb, s.external.space? t.space = some sp ∧ sp.mappingAt? a = some m ∧
      m.backing = some pb ∧ m.kind = .privateAnonymous ∧ m.permissions.write = true ∧
      ∀ q, q ≠ a / BackingStore.pageSize → (sp.pages[q]?).bind (·.backing) ≠ some pb

theorem forkMemory_of_reply {h s w u answers es tid args}
    (inv : Invariant installed h s w) (mi : MachineInv s) (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : ForkMemory u tid := by
  intro t found
  refine ⟨KernelFrame.fork_child_code_of_mapping inv mi valid step seen above t found,?_⟩
  exact KernelFrame.fork_child_bss_mapping_of_valid inv mi valid step seen above t found

theorem Birth.forkMemory {pre f tid p w} (birth : Birth pre f tid p)
    (inv : Invariant installed pre f.before w) (mi : MachineInv f.before) (valid : ParentBssValid f.before.external)
    (step : Engine.step P f.before f.decision = .next f.after f.events) : ForkMemory f.after tid := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  rcases fork_observation_origin seen rfl rfl with ⟨answers,choice,call,ref,nr⟩ | ⟨_,_,_,_,_,row,wait,num⟩
  · obtain ⟨s,d,u,es⟩ := f
    cases choice
    exact forkMemory_of_reply inv mi valid step seen birth.2.1
  · exact (mi.pid1Ctx.blocked_number row wait num).elim

theorem ForkMemory.of_tables {s u : KernelState} {tid} (old : ForkMemory s tid)
    (spaces : u.external.spaces = s.external.spaces) (backing : u.external.backing = s.external.backing)
    (origin : ∀ t, u.external.task? tid = some t → ∃ before, s.external.task? tid = some before ∧ t.space = before.space) :
    ForkMemory u tid := by
  intro t found
  obtain ⟨prior,was,space⟩ := origin t found
  obtain ⟨image,bss⟩ := old prior was
  rw [space]
  refine ⟨VM.CodeInSpace.of_eq spaces backing image,?_⟩
  intro a inside
  obtain ⟨sp,m,pb,atSpace,rest⟩ := bss a inside
  exact ⟨sp,m,pb,by simpa only [KernelData.space?,spaces] using atSpace,rest⟩

theorem ForkMemory.schedule {s u : KernelState} {tid picked es} (old : ForkMemory s tid)
    (mi : MachineInv s) (step : Engine.step P s (.schedule picked) = .next u es) : ForkMemory u tid := by
  have frame := KernelFrame.schedule mi step
  have spaces := congrArg KernelData.spaces frame.stored.fields
  have backing := congrArg KernelData.backing frame.stored.fields
  apply old.of_tables spaces backing
  intro t found
  obtain ⟨prior,was,fields⟩ := frame.tasks.tasks tid t found
  exact ⟨prior,was,fields.1⟩

theorem ForkMemory.network {s u : KernelState} {tid id event es} (old : ForkMemory s tid)
    (step : Engine.step P s (.network id event) = .next u es) : ForkMemory u tid := by
  obtain ⟨tasks,spaces,backing,_⟩ := network_child_tables step
  exact old.of_tables spaces backing (fun t found => ⟨t,by simpa only [KernelData.task?,tasks] using found,rfl⟩)

/-- A fork followed by any number of switches and network events still
has its fetched instruction bytes and its private writable stack slots. -/
theorem Walk.forkMemory_of_switches {tid p start edges ph s} (walk : Walk rules tid p start edges ph s)
    (first : ForkMemory start tid) (machines : ∀ e ∈ edges, MachineInv e.before)
    (moves : ∀ e ∈ edges, (∃ t, e.decision = .schedule t) ∨ ∃ id event, e.decision = .network id event) :
    ForkMemory s tid := by
  induction walk with
  | born => exact first
  | @step tail a b e prior run change held ih =>
    have before := ih (fun x mem => machines x (List.mem_append_left _ mem))
      (fun x mem => moves x (List.mem_append_left _ mem))
    have atEnd : e ∈ tail ++ [e] := List.mem_append_right _ List.mem_cons_self
    rcases moves e atEnd with ⟨t,eq⟩ | ⟨id,event,eq⟩
    · exact before.schedule (machines e atEnd) (eq ▸ run)
    · exact before.network (eq ▸ run)

/-- The pre-exec child's BSS admits the actual linear read or write when
the current operand lies in the private segment copied at fork. -/
theorem ForkMemory.access {s : KernelState} {tid} (memory : ForkMemory s tid)
    (owner : KernelData.UserExecution s.external tid) {a : BitVec 64} {n}
    (mode : Memory_Access_Type) (data : mode = .Memory_Read ∨ mode = .Memory_Write)
    (inside : ∀ i < n, Pid1BssAddress (a.toNat+i)) : Accessible mode s.external a n := by
  intro i hi
  have found := TaskAt.lookup owner.toTaskAt
  obtain ⟨sp,m,pb,atSpace,mapped,backed,kind,write,_⟩ := (memory owner.task found).2 _ (inside i hi)
  have found : s.external.task? tid = some owner.task := found
  have atSpace : s.external.space? owner.task.space = some sp := atSpace
  have here : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,owner.selected,found,atSpace]
  refine ⟨m,here ▸ mapped,?_⟩
  rcases data with rfl | rfl <;> simp [AddressSpace.Mapping.pagePermissions,backed,kind,
    LinuxUser.Machine.Platform.access,AddressSpace.Permissions.allows,write]

/-- The target is still in the suffix of switches and network events
following its own fork. -/
def ForkSwitches (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∃ pre f tail p ph, h = pre ++ f :: tail ∧ Birth pre f tid p ∧ Walk rules tid p f.after tail ph s ∧
    ∀ e ∈ tail, (∃ t, e.decision = .schedule t) ∨ ∃ id event, e.decision = .network id event

theorem ForkSwitches.memory {h s w tid} (inv : Invariant installed h s w)
    (prior : ∀ e ∈ h, MachineInv e.before ∧ ParentBssValid e.before.external)
    (suffix : ForkSwitches h s tid) : ForkMemory s tid := by
  obtain ⟨pre,f,tail,p,ph,cut,birth,walk,moves⟩ := suffix
  have member : f ∈ h := by simp [cut]
  obtain ⟨v,archived⟩ := inv.prefix pre.length f (by simp [cut])
  have before : Invariant installed pre f.before v := by simpa [cut] using archived
  have source := prior f member
  apply walk.forkMemory_of_switches (birth.forkMemory before source.1 source.2 (last_segment (cut ▸ inv.reached)).1)
    _ moves
  exact fun e mem => (prior e (cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))).1

/-- Ordinary fork/dup instructions and prepared post-dup body rows make
progress without any reporter or marker operands. -/
theorem arm_or_post_progress {h s w tid i} (inv : Invariant installed h s w) (old : ChildTrack rules h s)
    (other : tid ≠ pid1) (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (gate : childExecutable s tid ≠ some 4) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (position : ordinaryArm s ∨ PostBodyReady s) :
    ∃ u, Engine.step P s (.run i) = .next u [] := by
  obtain ⟨_,_,_,p,ph,_,_,_,walk⟩ := incarnation old inv.endpoint.refined.lifetime.domain other (TaskAt.lookup ref.toTaskAt)
  rcases position with arm | body
  · obtain ⟨j,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackArm
      ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_of_arm) walk.last ref gate arm.1
    obtain ⟨u,_,run,_⟩ := fork_dup_run walk.last ref user image i ready
      (fun ip => (arm.2.2.1 (congrArg BitVec.toNat ip)).elim) (fun ip => (arm.2.1 (congrArg BitVec.toNat ip)).elim)
      (fun k ip => ((arm.2.2.2 k).1 (congrArg BitVec.toNat ip)).elim)
      (fun k ip negative => by rw [(arm.2.2.2 k).2 (congrArg BitVec.toNat ip)] at negative; contradiction) arm.1
    exact ⟨u,run⟩
  · obtain rfl := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackPost
      ProvableZdr.Gate.Proof.Extra.ChildTrack.stage_of_post) walk.last ref gate body.1
    obtain ⟨u,_,run,_⟩ := post_body_run walk.last ref user image i ready body.1
      ⟨body.2.2.1,body.2.2.2,fun eq => (body.2.1 eq).elim⟩
    exact ⟨u,run⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
