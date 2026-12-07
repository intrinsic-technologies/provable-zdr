import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedPipe2
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
import ProvableZdr.Gate.Proof.Machine.ChildInstall
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields
open SinkRead (from_run)
set_option maxRecDepth 8000

/-- Handles every originally unused pipe, including the newly allocated row on successful pipe2. -/
theorem dispatchRow {k nr raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k,answers := answers,cpu := cpu} = .ok (out,last) →
      KeepsUnused k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : KeepsUnused k result.kernel :=
  (SinkDispatch.dispatch (post := fun _ => True) which (fun ran => ⟨body ran,trivial⟩)
    (fun kept same _ => kept.trans (KeepsUnused.ofEq same)) done).1

def Covered (n : Nat) : Prop :=
  ((footprint n).pipes = false ∧ n ∉ pipesPending) ∨ n ∈ [2,3,9,33,42,62,293]

/-- Catalog rows used before the exec that preserve an unused sink. Close and dup2
can remove an unreferenced pipe, and pipe2 can install a new empty one. -/
theorem handler {s : KernelState} {nr : BitVec 64} {raw answers cpu result}
    (mi : MachineInv s) (covered : Covered nr.toNat)
    (done : Syscalls.execute s.external nr raw answers cpu = .ok result) :
    KeepsUnused s.external result.kernel := by
  rcases covered with ⟨unchanged,regular⟩ | other
  · cases which : catalog.lookup nr with
    | none => unfold Syscalls.execute at done; rw [which] at done; cases done
    | some op =>
      apply dispatchRow which _ done
      exact fun ran => KeepsUnused.ofEq (catalog_pipes nr op which regular raw ran unchanged)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with h|h|h|h|h|h|h
  · obtain rfl : nr = 2 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 2 = some _) _ done
    intro last out ran
    obtain ⟨_,inner,_⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact KeepsUnused.ofEq (pipes_growing (SinkMiscRows.open_act _) inner)
  · obtain rfl : nr = 3 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 3 = some _) _ done
    intro last out ran
    obtain ⟨_,inner,_⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact KeepsUnused.ofSub (SinkWalk.close_sub _ inner)
  · obtain rfl : nr = 9 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 9 = some _) _ done
    intro last out ran
    obtain ⟨_,inner,_⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact KeepsUnused.ofEq ((kept_mmapExecute _ inner).pipes (by decide))
  · obtain rfl : nr = 33 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 33 = some _) _ done
    intro last out ran
    obtain ⟨_,inner,_⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    rcases Installs.dup2_run _ inner with same | ⟨_,_,_,_,_,_,same | ⟨_,_,rel⟩⟩
    · rw [same]; exact .refl _
    · rw [same]; exact .ofEq rfl
    · have sub := SinkRelease.releaseOpenFileChecked rel
      exact fun id old p found => old p (sub id p found)
  · obtain rfl : nr = 42 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 42 = some _) _ done
    exact fun ran => KeepsUnused.ofEq ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
      ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.growing)
      ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.connect_body) _)
        mi.sockets ran)
  · obtain rfl : nr = 62 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 62 = some _) _ done
    intro last out ran
    exact KeepsUnused.ofEq (((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
      ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.KillRow.raw_keeps) (k0 := s.external) _
      ⟨rfl,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩ ran).1)
  · obtain rfl : nr = 293 := BitVec.eq_of_toNat_eq h
    apply dispatchRow (rfl : catalog.lookup 293 = some _) _ done
    intro last out ran
    obtain ⟨_,inner,_⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact creation _ inner

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
