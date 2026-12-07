import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.Process.SocketProjection
import LinuxUserProofs.VM.Decisions
import ProvableZdr.Gate.LinuxLemmas.LoadInit
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace Timerfd

/-- Absence of timer descriptions also rules out rearming an expired periodic
timer by reading it. Merely excluding timerfd_settime on the current edge
does not rule out that case. -/
def NoTimerfd (k : KernelData) : Prop :=
  ∀ id file state, k.openFiles.openFiles.get? id = some file → file.target ≠ .timerfd state

theorem NoTimerfd.unarmed {k} (free : NoTimerfd k) : VM.NoArmedTimer k := by
  intro id f state deadline found target
  exact (free id f state found target).elim

private theorem loader_no_timerfd {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) :
    NoTimerfd s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  intro id file state found
  contradiction

theorem loaded_no_timerfd {b s} (loaded : sBoot installed gateElf b = some s) :
    NoTimerfd s.external := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact loader_no_timerfd loaded ⟨rfl, rfl, rfl⟩

theorem NoTimerfd.of_files {k u : KernelData} (free : NoTimerfd k)
    (files : u.openFiles = k.openFiles) : NoTimerfd u := by
  intro id f timer found
  rw [files] at found
  exact free id f timer found

/-- Read the timer state through the network projection. The projection erases
epoll payloads but keeps every timerfd payload, including its armed deadline. -/
theorem network_no_timerfd {p s u id event es} (old : NoTimerfd s.external)
    (step : Engine.step p s (.network id event) = .next u es) : NoTimerfd u.external := by
  intro fd f timer found target
  have same := congrArg (fun v : EngineProjection.EngineSocketView => v.file fd)
    (EngineProjection.network_view step)
  let frame (x : OpenFile) : OpenFile := match x.target.testEpoll with
    | .is _ => {x with target := .epoll {}}
    | .isNot | .unknown => x
  change (u.external.openFiles.openFiles.get? fd).map frame =
    (s.external.openFiles.openFiles.get? fd).map frame at same
  cases prior : s.external.openFiles.openFiles.get? fd with
  | none =>
    simp only [found,prior,Option.map_some,Option.map_none] at same
    contradiction
  | some g =>
    have eq : frame f = frame g := Option.some.inj (by simpa only [found,prior,Option.map_some] using same)
    have left : (frame f).target = .timerfd timer := by simp only [frame,target]; exact target
    have right := (congrArg OpenFile.target eq).symm.trans left
    unfold frame at right
    split at right <;> first | contradiction | exact old fd g timer prior right

theorem reap_no_timerfd {p s u pid es} (old : NoTimerfd s.external)
    (step : Engine.step p s (.reapExternal pid) = .next u es) : NoTimerfd u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next got
  cases step
  unfold KernelData.reapExternal at got
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
  obtain ⟨_,_,_,_,rfl⟩ := got
  exact old

end Timerfd

open Timerfd

end ProvableZdr.Gate.Proof
