import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageFiles
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageTransfers
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageRetry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

variable {shape : BootStorage.DescriptorStorage}
local notation "Tracked" => BootStorage.DescriptorStorage.Holds shape

private theorem onlyInit {k : KernelData} (domain : ProcessDomain k none) {tid t}
    (found : k.task? tid = some t) : tid = pid1 :=
  (domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_right nofun

/-- A successful fork has a distinct child task even after the reply completes.
The pre-fork process domain therefore selects the refused-fork case. -/
private theorem noFork {s u : KernelState} {answers r} (mi : MachineInv s)
    (prior : Tracked s.external) (domain : ProcessDomain u.external none)
    (after : Completion r.kernel u.external) (c : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber c.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context) (Engine.syscallArguments c.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Tracked r.kernel := by
  cases (fork_image_result mi c nr ran).2 with
  | refused same _ => exact same ▸ prior
  | @made n t p sp ft child g _ _ _ made _ _ _ =>
    have row : r.kernel.task? ⟨n⟩ = some child := made.task?_new
    have mapped := after.rows.tasks ⟨n⟩
    rw [row,Option.map_some] at mapped
    obtain ⟨_,survives,_⟩ := Option.map_eq_some_iff.mp mapped
    have one := congrArg Tid.val (onlyInit domain survives)
    have fresh := made.fresh
    change n = 1 at one
    omega

private theorem native {h s w a r} {u : KernelState} (inv : Invariant installed h s w) (mi : MachineInv s)
    (prior : Tracked s.external) (domain : ProcessDomain u.external none) (after : Completion r.kernel u.external)
    (c : KernelData.PendingSyscall s.external pid1) (ran : Syscalls.execute s.external
      (Engine.syscallNumber c.entry.context) (Engine.syscallArguments c.entry.context) a (Engine.cpuInfo P) = .ok r) :
    Tracked r.kernel := by
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup c
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row phase
  have census : ∀ n ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318],
      n ∈ [0,1] ∨ n ∈ [2,3] ∨ n ∈ [9,16,34,41,42,228,293,318] ∨ n ∈ [61,62,230] ∨ n = 57 := by decide
  rcases census _ regs.1.allowed with io | fs | device | proc | fk
  · exact StorageTransfers.transfer mi prior c io ran
  · exact files mi prior c fs ran
  · exact devices mi prior c device ran
  · exact calls inv prior c proc ran
  · exact noFork mi prior domain after c (BitVec.eq_of_toNat_eq fk) ran

/-- A step between two childless states preserves the descriptor property.
A positive fork is excluded by the childless target domain. -/
theorem step_childless {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (noStart : ∀ id t ctx addr, s.external.task? id = some t → t.phase ≠ .starting ctx addr) (prior : Tracked s.external)
    (dom : ProcessDomain s.external none) (dst : ProcessDomain u.external none)
    (edge : Engine.step P s d = .next u es) : Tracked u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  cases d with
  | run i => exact DescriptorStorage.snapshot prior (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi edge)
  | schedule id => exact DescriptorStorage.snapshot prior (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule ready edge)
  | network sid ev =>
    have view := EngineProjection.network_view edge
    unfold DescriptorStorage.Holds at prior ⊢
    have tabs : u.external.fileTables = s.external.fileTables := congrArg (fun v => v.machine.external.fileTables) view
    rw [tabs]
    exact prior
  | resume tid a => exact resume prior mi edge
  | externalPipeEnd _ | reapExternal _ | trigger _ _ => exact (KernelFrame.accepted mi edge).elim
  | reply answers =>
    cases KernelFrame.reply mi edge with
    | exit r cur row phase _ _ _ _ _ _ _ =>
      obtain rfl := onlyInit dom row
      obtain ⟨init,found,_,noWork,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (row.symm.trans found)
      simp [Task.exitWork,phase] at noWork
    | start _ row phase => exact (noStart _ _ _ _ row phase).elim
    | syscall c r pending raw done_ _ _ ready noRestore _ _ _ _ _ _ _ _ _ _ _ _ after =>
      obtain rfl := onlyInit dom (pendingSyscall_lookup c).2.1
      exact DescriptorStorage.snapshot (native inv mi prior dst after c raw)
        (ForkHistory.Pid1FdsEq.TablesOpenEq.completeSyscall ready noRestore done_)

theorem step {h s w u v d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (noStart : ∀ id t ctx addr, s.external.task? id = some t → t.phase ≠ .starting ctx addr) (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (before : AttemptPriorForksFail h → BootStorage s.external) (edge : Engine.step P s d = .next u es)
    (still : AttemptPriorForksFail (h ++ [⟨s,d,u,es⟩])) : BootStorage u.external := by
  have earlier : AttemptPriorForksFail h := fun x mem => still x (List.mem_append_left _ mem)
  have prior := before earlier
  have dom := inv.endpoint.refined.lifetime.domain
  rw [noChild_before_fork earlier] at dom
  have dst := next.endpoint.refined.lifetime.domain
  rw [noChild_before_fork still] at dst
  exact step_childless (shape := DescriptorStorage.boot) inv mi noStart prior dom dst edge

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.BootStorage
