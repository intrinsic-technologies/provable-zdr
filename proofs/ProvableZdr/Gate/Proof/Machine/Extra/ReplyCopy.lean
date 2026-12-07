import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.ProcessMemory

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCopy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem cow_pages_other (k : KernelData) {sid peer : AddressSpaceId} (apart : sid ≠ peer)
    (address len : Nat) : (k.copyFilePages sid address len).space? peer = k.space? peer := by
  have one (k : KernelData) (page : Nat) : ((k.copyFilePage sid page).getD k).space? peer = k.space? peer := by
    cases copied : k.copyFilePage sid page with
    | none => rfl
    | some u =>
      unfold KernelData.copyFilePage at copied
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
      simp [KernelData.modifySpace,KernelData.space?,Std.TreeMap.getElem?_modify,apart]
  have go (k : KernelData) (page n : Nat) :
      (KernelData.copyFilePages.go sid k page n).space? peer = k.space? peer := by
    induction n generalizing k page with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (one _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

/-- The bookkeeping touched by byte-copy handlers, together with the address-space rows used by a saved wait. -/
structure Frame (k u : KernelData) (sid : AddressSpaceId) : Prop where
  kernel : u = {k with
    spaces := u.spaces
    backing := u.backing
    time := u.time
    randomReady := u.randomReady
    drivers.nsmRequests := u.drivers.nsmRequests}
  exe : ∀ id, (u.space? id).bind (·.executable) = (k.space? id).bind (·.executable)
  peers : ∀ peer, sid ≠ peer → u.space? peer = k.space? peer

theorem Frame.refl (k : KernelData) (sid : AddressSpaceId) : Frame k k sid :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem Frame.copy {k u next addr bytes} {task : Task} (old : Frame k u task.space)
    (active : k.currentTask? = some task) (copied : KernelData.copyToUser u addr bytes = some next) :
    Frame k next task.space := by
  have current : u.currentTask? = some task := by rw [old.kernel]; exact active
  refine ⟨?_,fun id => ((Quiet.copy copied).exe id).trans (old.exe id),?_⟩
  · cases Procs.MemoryFrame.copy copied
    rw [old.kernel]
  · intro id different
    unfold KernelData.copyToUser at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨t,found,_,_,_,_,rfl⟩ := copied
    cases Option.some.inj (found.symm.trans current)
    exact (cow_pages_other u different addr bytes.length).trans (old.peers id different)

theorem Frame.noKvm {k grown after sid} (copied : Frame grown after sid)
    (growth : KernelFrame.Grows k grown) (clean : VM.NoKvm k) : VM.NoKvm after := by
  rw [copied.kernel, CopyGrowth.kernel_after_growth growth]
  exact ⟨clean.files,clean.vms⟩

theorem current_of_growth {k grown tid} (growth : KernelFrame.Grows k grown)
    (call : KernelData.PendingSyscall k tid) : grown.currentTask? = some call.task := by
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  rw [CopyGrowth.kernel_after_growth growth]
  simpa only [KernelData.currentTask?,KernelData.task?,cur,Option.bind_some] using found

theorem Frame.finish {h s u w tid answers es r value grown} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (returned : r.outcome = Outcome.returns value) (growth : KernelFrame.Grows s.external grown)
    (copied : Frame grown r.kernel call.task.space)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have grownEq := CopyGrowth.kernel_after_growth growth
  apply return_files_across_spaces stop mi noStart call returned growth _ _ _ _ finish
  · rw [copied.kernel]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact copied.exe
  · intro id t e wait hit blocked
    have ne : tid ≠ id := by
      rintro rfl
      have same := Option.some.inj (found.symm.trans hit)
      exact Task.Phase.noConfusion (phase.symm.trans ((congrArg Task.phase same).trans blocked))
    exact copied.peers _ (separate_spaces inv mi ne found hit)
  · rw [copied.kernel,grownEq]
    exact stop

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCopy
