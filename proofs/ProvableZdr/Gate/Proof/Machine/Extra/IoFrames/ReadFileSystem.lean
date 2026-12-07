import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.Cases
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.IoDispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Sub.CatalogFrames

/-- Stack growth changes the backing store and the caller's mappings. It keeps both
inode tables, so it can precede a read without imposing a page-seal premise. -/
private theorem growing_tree {body : SysM Outcome} (read : Walk.Act ReadTree.Same body) :
    Walk.Act ReadTree.Same (growingStacks body) := by
  intro ctx last out ran
  exact act_growingAt (R := ReadTree.Same) (body := body) (fun k id first count a stack hit => by
    unfold ReadTree.Same StackGrowth.grow
    split <;> rfl) read ran

private theorem read_dispatch {nr : BitVec 64}
    {handler : RawArguments → SysM Outcome}
    (which : catalog.lookup nr = some (fun raw => growingStacks (handler raw)))
    (tree : ∀ raw, Walk.Act ReadTree.Same (handler raw))
    (clean : ∀ raw, Walk.Act SN (handler raw))
    {k raw answers cpu r} (free : VM.NoKvm k)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.kernel.fileSystem = k.fileSystem := by
  obtain ⟨last, body, result⟩ := execute_handler which
    (fun body => (sn_growing (clean _) body).2 free) ran
  rw [result]
  exact growing_tree (tree _) body

theorem readFileSystem : ForNumber 0 FileSystemAway := by
  intro h s w tid answers r call inv _mi _sites _pending number ran
  have nr : Engine.syscallNumber call.entry.context = 0 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  have tree := read_dispatch (nr := 0)
    (handler := fun raw => Files.Read.execute (.decode raw)) rfl
    (fun _ => ReadTree.read _) (fun _ => sn_read _) inv.endpoint.noKvm ran
  intro ino away
  rw [tree]
  exact ⟨rfl, rfl⟩

theorem readvFileSystem : ForNumber 19 FileSystemAway := by
  intro h s w tid answers r call inv _mi _sites _pending number ran
  have nr : Engine.syscallNumber call.entry.context = 19 := BitVec.eq_of_toNat_eq number
  rw [nr] at ran
  have tree := read_dispatch (nr := 19)
    (handler := fun raw => Files.Readv.execute (.decode raw)) rfl
    (fun _ => ReadTree.readv _) (fun _ => sn_readv _) inv.endpoint.noKvm ran
  intro ino away
  rw [tree]
  exact ⟨rfl, rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
