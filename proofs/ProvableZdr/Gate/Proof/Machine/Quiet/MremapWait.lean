import ProvableZdr.Gate.Proof.Machine.Quiet.CounterWaits

namespace ProvableZdr.Gate.Proof.Quiet.Retry.Remap
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Files.WriteActions Counter
open scoped Counter

private theorem sync (k : KernelData) (file) : (k.syncFile file).ttys = k.ttys := by
  have fill (indices) : (k.fillHoles file indices).ttys = k.ttys := by
    unfold KernelData.fillHoles
    apply List.foldlRecOn (motive := fun u : KernelData => u.ttys = k.ttys) _ _ rfl
    intro u ih _ _
    repeat first | exact ih | split
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill _

private theorem resize {k u : KernelData} {sid sp a addr}
    (run : Memory.Mremap.resize k sid sp a addr = some u) : u.ttys = k.ttys := by
  unfold Memory.Mremap.resize at run
  dsimp +zetaHave only at run
  split at run
  · cases run; rfl
  · cases h : sp.region? (a.address.toNat / BackingStore.pageSize) with
    | none => simp [h] at run
    | some p =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at run
      have kept (f : Option FileId) (g : AddressSpace → AddressSpace) :
          let alloc := (if f.isNone then k.allocateZeroed (a.newBytes / BackingStore.pageSize - a.oldBytes / BackingStore.pageSize) else (0,k)).2
          let next := (alloc.unmapPages sid (a.address.toNat / BackingStore.pageSize) (a.oldBytes / BackingStore.pageSize)).modifySpace sid g
          (match f with | some file => next.syncFile file | none => next).ttys = k.ttys := by
        cases f with
        | none => rfl
        | some file => exact sync _ file
      split at run
      · split at run <;> first | (cases run; exact kept _ _) | contradiction
      · cases run; exact kept _ _

private theorem effect {k : KernelData} {sid sp a b} {choice : Memory.Mremap.Choice sp a b} {result}
    (run : Memory.Mremap.effect k sid sp a choice = some result) : result.kernel.ttys = k.ttys := by
  have resized {address} (eq : Memory.Mremap.resizedEffect k sid sp a b address = some result) :
      result.kernel.ttys = k.ttys := by
    unfold Memory.Mremap.resizedEffect at eq
    repeat' first
      | (dsimp +zetaHave only at eq)
      | (cases eq; rfl)
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at eq;
         obtain ⟨u, hu, rfl⟩ := eq; exact resize hu)
      | (split at eq)
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at eq; obtain ⟨_,_,eq⟩ := eq)
  unfold Memory.Mremap.effect at run
  split at run
  · cases run; rfl
  · cases choice with
    | resized => exact resized run
    | failed =>
      dsimp only at run
      split at run
      · cases run; unfold Memory.Munmap.effect; split <;> split <;> rfl
      · cases run; rfl

private theorem retry (base : KernelData) (a : Memory.Mremap.Arguments) :
    Keeps base (Memory.Mremap.resume a) := by
  have space : Keeps base getAddressSpace := by unfold getAddressSpace; repeat' counter_step
  have modeled (ref) : Keeps base (Memory.Mremap.checkModeled a ref) := by
    unfold Memory.Mremap.checkModeled
    repeat' first | with_reducible exact space | counter_step
  have bounds : Keeps base Memory.Mremap.getBounds := by
    unfold Memory.Mremap.getBounds
    repeat' first | with_reducible exact KernelKeeps.process | counter_step
  have check (fs sp b) : Keeps base (Memory.Mremap.checkInterruptible a fs sp b) := by
    unfold Memory.Mremap.checkInterruptible
    repeat' counter_step
  have choice (fs sp b) : Keeps base (Memory.Mremap.Choice.read fs sp a b) := by
    unfold Memory.Mremap.Choice.read
    repeat' first | with_reducible apply check | counter_step
  have complete : Keeps base (Memory.Mremap.complete a) := by
    unfold Memory.Mremap.complete
    apply KernelKeeps.seq (base := Table base) KernelKeeps.task; intro task
    apply KernelKeeps.seq (base := Table base) space; intro sp
    intro c last v prior ran
    have r := Transfers.run_get_bind ran
    suffices h : Keeps base _ from h prior r
    apply KernelKeeps.seq (base := Table base) bounds; intro b
    apply KernelKeeps.seq (base := Table base) (choice _ _ _); intro ch
    cases h : Memory.Mremap.effect c.kernel task.space sp a ch with
    | none => exact KernelKeeps.stop (base := Table base) _
    | some eff =>
      dsimp only
      refine KernelKeeps.seq (base := Table base) (KernelKeeps.effect ((effect h).trans prior)) fun _ => KernelKeeps.ret _
  have next (ans) : Keeps base (readIfNext ans) := by
    unfold readIfNext peekAnswer?; repeat' counter_step
  unfold Memory.Mremap.resume Memory.Mremap.resumeInterrupted
  repeat' first
    | with_reducible apply next
    | with_reducible exact complete
    | with_reducible apply modeled
    | with_reducible apply check
    | with_reducible exact bounds
    | with_reducible exact space
    | counter_step

theorem frames (tid t e a ol nl fl na) : WaitFrames TtyKept tid t e (.mremap a ol nl fl na) := by
  refine ⟨Counter.act (fun b => retry b _), ?_, ?_⟩
  · intro op h; cases h
  · rintro out _ _ _ ⟨⟩; exact .refl _

end ProvableZdr.Gate.Proof.Quiet.Retry.Remap
