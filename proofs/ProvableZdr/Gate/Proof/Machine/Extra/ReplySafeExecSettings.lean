import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecInputs
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePrlimitStop
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ProcessLimits

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Sub.ExecIsolation

def loaderConfig (minor : Nat) : Loader.Configuration :=
  installed.nsm.configure minor (installed.vsock.configure (deployLaunch 0 []).toConfiguration)

private def Configuration (k : KernelData) : Prop :=
  ∃ minor, Driver.validDynamicMinor minor = true ∧ k.hostFacts.settings.configuration = .known (loaderConfig minor)

private theorem bootConfiguration {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) : Configuration s.external := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  change (Loader.loadInit Machine.Profile.platform Qemu.image _ _ _ _ b.choice).toOption = some s at loaded
  -- lean-x86: `sBoot` runs `loadInit`, which builds the static gate's image.
  obtain rfl := LinuxLemmas.loadInit_build_static (LinuxLemmas.gate_static Qemu.read_image) loaded
  exact ⟨b.minor,ok.2.1,rfl⟩

private theorem configurationHistory {h s} (reach : Reached installed h s)
    (archive : ∀ e ∈ h, ∃ pre w, Invariant installed pre e.before w ∧ MachineInv e.before) :
    Configuration s.external := by
  induction reach with
  | boot ok loaded => exact bootConfiguration ok loaded
  | @snoc pre s d u es prior step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨_,_,inv,mi⟩ := archive e (by simp [e])
    obtain ⟨n,valid,start⟩ := ih (fun x mem => archive x (List.mem_append_left _ mem))
    exact ⟨n,valid,by rw [Sub.KfFields.HostSettings.step inv mi step]; exact start⟩

theorem settingsAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∃ n, Driver.validDynamicMinor n = true ∧ s.external.hostFacts.settings.configuration = .known (loaderConfig n) := by
  apply configurationHistory inv.reached
  intro e mem
  obtain ⟨i,pos⟩ := List.getElem?_of_mem mem
  obtain ⟨w,prior⟩ := inv.prefix i e pos
  exact ⟨_,w,prior,src.prefixMachine e mem⟩

theorem hostAccepted {n} (valid : Driver.validDynamicMinor n = true) :
    Loader.hostFailure (loaderConfig n).host = none := by
  unfold Loader.hostFailure
  have minor : ((loaderConfig n).host.nsmMinor.any fun m => !Driver.validDynamicMinor m) = false := by
    change (!Driver.validDynamicMinor n) = false
    simp [valid]
  rw [minor]
  rfl

theorem resourcesAt {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (cfg : Loader.Configuration) :
    ∃ proc limit, s.external.currentProcess? = some proc ∧
      (execLaunch s.external cfg call.task proc).keptStackLimit = .known limit := by
  obtain ⟨sel,row,ph⟩ := pendingSyscall_lookup call
  obtain ⟨⟨proc,atProc⟩,_⟩ := KernelFrame.task_resources src.machine.procs.choose_spec.tasks row
    (by simp [Task.holdsResources,Task.exitWork,ph])
  have complete := ProcessLimits.of_source inv src _ _ atProc
  obtain ⟨lim,known⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePrlimitStop
    ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.PrlimitStop.knownPair) complete RLIMIT_STACK (by decide)
  let l := execLaunch s.external cfg call.task proc
  refine ⟨proc,{lim with soft := BitVec.ofNat 64 l.execStackLimit},?_,?_⟩
  · simp [KernelData.currentProcess?,KernelData.currentTask?,sel,row,atProc]
  · change (proc.limits.limit RLIMIT_STACK).map _ = _
    rw [known]; rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
