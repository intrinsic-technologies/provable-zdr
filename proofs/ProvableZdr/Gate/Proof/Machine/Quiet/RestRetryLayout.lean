import ProvableZdr.Gate.Proof.Machine.Quiet.RestHandlerLayout
import ProvableZdr.Gate.Proof.Machine.PrefixResume
import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationResume

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- The retry driver validates each proposed stack growth, runs the blocked
task's saved operation, and sweeps unreferenced driver state. The hook sees
the kernel and row at the successful attempt. -/
theorem retry_layout_of_trace {h s w a u es task en reason} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (row : s.external.task? pid1 = some task) (phase : task.phase = .blocked en reason)
    (storage : ∀ {k mid}, PrefixData k → KernelFrame.ParentIsolation k → Files.DeliveryReady k → k.task? pid1 = some task →
      Resume.RetryTrace k mid pid1 task en reason → ImageStorage k mid) :
    ReturnLayout h ⟨s,.resume pid1 a,u,es⟩ := by
  have pk := src.extra.prefixData src.machine
  obtain ⟨r,ran,endState⟩ := Resume.resume_cases step
  obtain ⟨_,last,wrapped,same⟩ := Resume.run_value ran
  let I (k : KernelData) := k.tasks = s.external.tasks ∧ Files.DeliveryReady k ∧ KernelFrame.ParentIsolation k
  have initial : I s.external := ⟨rfl,Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions,src.extra.parentIsolation⟩
  have lookup {k : KernelData} (i : I k) : k.task? pid1 = s.external.task? pid1 := by
    simp only [KernelData.task?,i.1]
  have quiet {k : KernelData} (i : I k) :
      ∀ t, pid1 = pid1 → k.task? pid1 = some t → t.signalPending = false :=
    fun _ _ hit => inv.endpoint.pid1Quiet.not_pending (lookup i ▸ hit)
  have bounds {k : KernelData} (i : I k) :
      ∀ t e w, k.task? pid1 = some t → t.phase = .blocked e w → PrefixResume.WaitWriteDisjoint (Extra.ProtByte h) pid1 w :=
    fun t e w hit => src.extra.pid1Writes.resume t e w (lookup i ▸ hit)
  have frame := ImageStorage.growing_checked (ctx := ⟨s.external,a,[],none,Engine.cpuInfo P⟩)
    (op := withDriverReleaseOnCompletion pid1 (resumeStep pid1)) s.external.current rfl initial
    (fun k id start count stack data _ upper i => ⟨(Quiet.grow k ⟨id⟩ start count stack.permissions stack.kind).tasks.trans i.1,
      (SideKept.grow k ⟨id⟩ start count stack.permissions stack.kind).ready i.2.1,
      ((Sub.ExecIsolation.IsolationProof.retryGrow_keeps upper).apply ⟨i.2.2,data.peerPages.2⟩).1⟩)
    (fun data _ i failed => (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
      ProvableZdr.Gate.Proof.PrefixResume.withDriverRelease_grew) data i.2.1 (quiet i) (bounds i) failed)
    (fun {ctx next val} data _ i accepted => by
      unfold withDriverReleaseOnCompletion at accepted
      have tail := Transfers.run_get_bind accepted
      split at tail
      rotate_left
      · cases tail
      obtain ⟨_,mid,actual,tail⟩ := Contracts.Attempt.run_bind_ok tail
      obtain ⟨t,e,w,found,blocked,_,_,trace⟩ := Resume.resumeStep_trace i.2.1 data.sockets (data.waits pid1) actual
      have hit := (lookup i).trans row
      cases Option.some.inj (hit.symm.trans found)
      obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans blocked)
      have native := storage data i.2.2 i.2.1 hit trace
      have clean := (((privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
        ProvableZdr.Gate.Proof.PrefixResume.resumeStep_ok) data i.2.1 (quiet i) (bounds i) actual).1.prefixData data).noKvm
      have tail := Transfers.run_get_bind tail
      split at tail
      · obtain ⟨_,_,sweep,fin⟩ := Contracts.Attempt.run_bind_ok tail
        cases fin
        have skip (space) : (Driver.releaseUnheld space).run mid = .ok ((),mid) :=
          VM.releaseUnheld_run_of_allKvmReferenced space mid clean.allKvmReferenced
        rw [skip] at sweep
        cases sweep
        exact ⟨native,clean⟩
      · cases tail; exact ⟨native,clean⟩) pk wrapped
  have result : ImageStorage s.external u.external := by rw [endState,same]; exact frame.1
  exact result.layout inv (InvariantExtra.prefixRest_step inv src target step).1.bssValid

theorem retry_layout {h s w a u es task en reason} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (row : s.external.task? pid1 = some task) (phase : task.phase = .blocked en reason)
    (storage : ∀ {k mid}, PrefixData k → k.task? pid1 = some task →
      Resume.RetryTrace k mid pid1 task en reason → ImageStorage k mid) :
    ReturnLayout h ⟨s,.resume pid1 a,u,es⟩ :=
  retry_layout_of_trace inv src target step row phase fun data _ _ found taken => storage data found taken

end ProvableZdr.Gate.Proof.QuietRest
