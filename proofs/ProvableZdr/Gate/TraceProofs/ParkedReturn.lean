import ProvableZdr.Gate.TraceProofs.ParentControls
import ProvableZdr.Gate.TraceProofs.ParkedRestore

/-! # The switch back from PID 1, from the parked observations

`preempted_view_of` and `preempted_profile_entry_of` are `preempted_view` and
`preempted_profile_entry` with the gate interval replaced by what the walk's parked mode keeps:
the parked observations at the switch-back state equal those at the switch away, and the host
controls at the switch-back state equal those at the switch away. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated
open LinuxUserProofs.TwoProcessFrame LinuxUserProofs.EngineProjection

theorem preempted_view_of_restore {before parked previous resumed : KernelState} {gate : Tid}
    {c : Child} {parent nextChild : Task} {gateContext childContext : ThreadContext}
    {outLog inLog} {f : FileContents} (source sink : PipeId)
    (_different : gate ≠ c.tid) (owned : c.At before.external)
    (away : UserSwitch before parked c.tid gate c.task parent gateContext outLog)
    (view : parkedView (engineSocketView previous) c source sink f = parkedView (engineSocketView parked) c source sink f)
    (found : previous.external.task? c.tid = some nextChild) (waiting : nextChild.phase = .parked childContext)
    (back : ParkedRestore previous resumed c.tid nextChild childContext inLog) :
    ThreadContext.capture resumed = ThreadContext.capture before ∧
      LinuxUserProofs.Memory.space resumed.external = LinuxUserProofs.Memory.space before.external ∧
      (∀ x, LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space before.external) resumed.external.backing x =
        LinuxUserProofs.Memory.byte (LinuxUserProofs.Memory.space before.external) before.external.backing x) := by
  have task : previous.external.task? c.tid = parked.external.task? c.tid :=
    congrArg (fun v => v.1.1) view
  have saved := Option.some.inj (found.symm.trans (task.trans away.parked))
  have addr : nextChild.space = c.task.space := by rw [saved]
  have atSpace : previous.external.space? c.task.space = parked.external.space? c.task.space :=
    congrArg (fun v => v.1.2.2.1) view
  have was := congrArg (fun k : KernelData => k.space? c.task.space) away.tables
  have now := congrArg (fun k : KernelData => k.space? c.task.space) back.tables
  have mapped := now.trans (atSpace.trans (was.trans owned.2.2.2.2.1))
  have selected : resumed.external.current = some c.tid := congrArg KernelData.current back.tables
  have afterSpace : LinuxUserProofs.Memory.space resumed.external = c.space := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, selected, back.active, addr, mapped]
  have beforeSpace : LinuxUserProofs.Memory.space before.external = c.space := by simp [LinuxUserProofs.Memory.space, c.jointSpace owned]
  have bytes (x : Nat) : LinuxUserProofs.Memory.byte c.space resumed.external.backing x = LinuxUserProofs.Memory.byte c.space before.external.backing x :=
    (congrArg (fun k : KernelData => LinuxUserProofs.Memory.byte c.space k.backing x) back.tables).trans
      ((congrArg (fun v => v.2.1 x) view).trans
        (congrArg (fun k : KernelData => LinuxUserProofs.Memory.byte c.space k.backing x) away.tables))
  have context := Task.Phase.parked.inj (waiting.symm.trans (congrArg Task.phase saved))
  exact ⟨(congrArg ThreadContext.capture back.installed).trans context, afterSpace.trans beforeSpace.symm,
    by simpa only [beforeSpace] using bytes⟩

theorem preempted_profile_entry_of_restore {before parked previous resumed solo : KernelState} {gate : Tid}
    {c : Child} {parent nextChild : Task} {gateContext childContext template : ThreadContext}
    {outLog inLog} {file : FileContents} (source sink soloSink : PipeId)
    {facts : KernelData → KernelData → Prop} {reads : Flags}
    (different : gate ≠ c.tid) (owned : c.At before.external) (user : c.task.phase = .user)
    (away : UserSwitch before parked c.tid gate c.task parent gateContext outLog)
    (view : parkedView (engineSocketView previous) c source sink file = parkedView (engineSocketView parked) c source sink file)
    (previousControls' : HostControls template previous parked)
    (found : previous.external.task? c.tid = some nextChild) (waiting : nextChild.phase = .parked childContext)
    (back : ParkedRestore previous resumed c.tid nextChild childContext inLog)
    (boot : HostControls template before (Machine.initialState P {})) (ring : solo.CPL = 3)
    (valid : (LinuxUserProofs.Memory.space before.external).valid = true)
    (entry : ProfileEntry c.tid sink soloSink reads facts before solo)
    (extra : parkedView (engineSocketView resumed) c source sink file =
          parkedView (engineSocketView before) c source sink file →
      facts before.external solo.external → facts resumed.external solo.external)
    (nip : reads.nip = true → childContext.RIP = solo.Next_IP)
    (cr2 : reads.cr2 = true → previous.CR2 = solo.CR2) :
    ProfileEntry c.tid sink soloSink reads facts resumed solo := by
  let visit (k : KernelData) := parkedView (engineSocketView {before with external := k}) c source sink file
  have taskEq : previous.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
  have same := Option.some.inj (found.symm.trans (taskEq.trans away.parked))
  have saved := Task.Phase.parked.inj (waiting.symm.trans (congrArg Task.phase same))
  have active : resumed.external.task? c.tid = before.external.task? c.tid := by
    rw [back.active,owned.2.1,same,← user]
  have all : visit resumed.external = visit before.external := by
    apply Prod.ext
    · apply Prod.ext active
      calc
        _ = (visit previous.external).1.2 := by
          have h := congrArg (fun k => (visit k).1.2) back.tables
          exact h
        _ = (visit parked.external).1.2 := congrArg (fun v => v.1.2) view
        _ = _ := by
          have h := congrArg (fun k => (visit k).1.2) away.tables
          exact h
    · calc
        _ = (visit previous.external).2 := by
          have h := congrArg (fun k => (visit k).2) back.tables
          exact h
        _ = (visit parked.external).2 := congrArg (fun v => v.2) view
        _ = _ := by
          have h := congrArg (fun k => (visit k).2) away.tables
          exact h
  have selected : resumed.external.current = some c.tid := congrArg KernelData.current back.tables
  have task := active.trans owned.2.1
  have spaces : resumed.external.space? c.task.space = some c.space :=
    (congrArg (fun v => v.1.2.2.1) all).trans owned.2.2.2.2.1
  have picked : resumed.external.currentSpace? = some c.space := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,selected,Option.bind_some,task,spaces]
  have pipes : resumed.external.pipe? sink = before.external.pipe? sink := congrArg (fun v => v.1.2.2.2.2.2.2.2.2.1) all
  have paired : ChildExternal c.tid sink soloSink facts resumed.external solo.external := by
    refine ⟨extra all entry.ext.extra,selected,entry.ext.soloSelected,?_,?_,?_,?_⟩
    · exact (congrArg (Option.map Task.phase) active).trans entry.ext.phase
    · exact (congrArg (Option.map fun t : Task => t.signalFault.cr2) active).trans entry.ext.faultAddress
    · exact (congrArg (fun p : Option Pipe => (p.map fun v => v.buffers.flatMap (·.bytes)).getD []) pipes).trans entry.ext.sink
    · obtain ⟨a,b,rho,ja,sb,space⟩ := entry.ext.pages
      change before.external.currentSpace? = some a at ja
      change solo.external.currentSpace? = some b at sb
      obtain rfl := Option.some.inj (ja.symm.trans (c.jointSpace owned))
      have beforeMem : LinuxUserProofs.Memory.space before.external = c.space := by simp only [LinuxUserProofs.Memory.space,ja,Option.getD_some]
      have soloMem : LinuxUserProofs.Memory.space solo.external = b := by simp only [LinuxUserProofs.Memory.space,sb,Option.getD_some]
      have afterMem : LinuxUserProofs.Memory.space resumed.external = c.space := by simp only [LinuxUserProofs.Memory.space,picked,Option.getD_some]
      have kept : ChildSpace rho (LinuxUserProofs.Memory.space resumed.external) (LinuxUserProofs.Memory.space solo.external)
          resumed.external.backing solo.external.backing := by
        obtain ⟨_, sameSpace, bytes⟩ := preempted_view_of_restore source sink different owned away view found waiting back
        rw [sameSpace]
        exact (show ChildSpace rho (LinuxUserProofs.Memory.space before.external) (LinuxUserProofs.Memory.space solo.external)
          before.external.backing solo.external.backing by simpa only [beforeMem,soloMem] using space).rebackVirtual valid _ bytes
      exact ⟨c.space,b,rho,picked,sb,by simpa only [afterMem,soloMem] using kept⟩
  have initial : HostControls template before solo := congrArg
    (fun cpu : X86.State Unit => norm (template.installUser cpu)) entry.view
  have previousControls : HostControls template previous solo :=
    previousControls'.trans ((hostControls_switch away template).trans initial)
  have regs : ThreadContext.capture before = ThreadContext.capture solo :=
    congrArg (@ThreadContext.capture Unit) entry.view
  have atBoot : HostControls template previous (Machine.initialState P {}) :=
    Eq.trans previousControls (Eq.trans initial.symm boot)
  exact back.entry (saved.trans regs) ring template previousControls paired nip cr2
    (fun _ => hostControls_no_event atBoot) (fun pending => by
    have clear : previous.Concurrent_Exception.valid = false :=
      congrArg (fun cpu : X86.State Unit => cpu.Concurrent_Exception.valid) atBoot
    exact Bool.noConfusion (clear.symm.trans pending))

end ProvableZdr.Gate.FrameProofs
