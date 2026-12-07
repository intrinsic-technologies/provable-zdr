import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInitHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import ProvableZdr.Gate.Contracts.Boot.Resources

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs

private def HostReady (host : KernelData.HostFacts) : Prop :=
  host.descriptorCeiling = .known linuxNrOpen

private theorem bootHost {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    HostReady s.external.hostFacts := by
  have fromLoad {arg cfg ch s} (load : Loader.load P Qemu.image arg cfg ch pid1 = .ok s)
      (host : HostReady (Loader.build P Qemu.image arg cfg ch pid1).external.hostFacts) :
      HostReady s.external.hostFacts := by
    rwa [VM.load_ok_eq_build load Qemu.image_static]
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact fromLoad (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)) (congrArg Recorded.known ok.2.2.1)

private theorem host_history {h s} (reach : Reached installed h s)
    (stable : ∀ e ∈ h, e.after.external.hostFacts = e.before.external.hostFacts) :
    HostReady s.external.hostFacts := by
  induction reach with
  | boot ok loaded => exact bootHost ok loaded
  | @snoc h s d u es earlier edge ih =>
    rw [show u.external.hostFacts = s.external.hostFacts from stable ⟨s,d,u,es⟩ (by simp)]
    exact ih (fun e mem => stable e (List.mem_append_left _ mem))

private theorem host_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    HostReady s.external.hostFacts := by
  apply host_history inv.reached
  intro e mem
  obtain ⟨n, idx⟩ := List.getElem?_of_mem mem
  obtain ⟨_, prior⟩ := inv.prefix n e idx
  exact Sub.KfFields.HostSettings.step prior (src.prefixMachine e mem) (reached_edge_step inv.reached mem)

theorem descriptorCeiling_at {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    s.external.hostFacts.descriptorCeiling = .known linuxNrOpen := host_at inv src

theorem pid1_nofile {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {p : Process} (found : s.external.process? .namespaceInit = some p) :
    ∃ limit, p.limits.limit RLIMIT_NOFILE = .known limit := by
  have origin {g t} (reach : Reached installed g t) : ∃ b, Extra.EngineReplay.Origin g t b := by
    induction reach with
    | boot ok loaded => exact ⟨_,ok,loaded⟩
    | @snoc g _ _ _ _ _ _ ih =>
      obtain ⟨b, ok, loaded⟩ := ih
      refine ⟨b,ok,?_⟩
      cases g <;> exact loaded
  obtain ⟨b, atBoot⟩ := origin inv.reached
  rw [Sub.KfFields.ExecLimits.init_at inv atBoot src.prefixMachine p found]
  have complete := (boot_resources atBoot.1).1
  have has := List.all_eq_true.mp complete RLIMIT_NOFILE (by decide)
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at has
  obtain ⟨lim, present⟩ := Option.isSome_iff_exists.mp has
  exact ⟨lim, by simp [ResourceLimits.limit, Std.TreeMap.get?_eq_getElem?, present, Recorded.ofOption, Recorded.known]⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
