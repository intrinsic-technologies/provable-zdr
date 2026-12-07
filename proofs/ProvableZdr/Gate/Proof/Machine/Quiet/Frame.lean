import ProvableZdr.Gate.Proof.Files.WeightsSpace
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ResumeSend
import ProvableZdr.Llama2c.Basic.Space
import X86Proofs.Refine.Regions

/-! # The tty and file frame of an edge

`TtyKept k u` says every tty's output is as it was. `EdgeFrame k u` adds the file system tree and
every byte of every page a file holds (`Files.InodeFrame`). An accepted edge whose kernel data
keeps `EdgeFrame` writes nothing to a tty (`ttyWritten_nil`) and satisfies the only-model-file
clause (`EdgeFrame.onlyModelFile`). The root's shape at the source comes from the history
(`shape_of_invariant`), or from the boot image when the history is empty (`boot_shape`). -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-! ## Tty output -/

/-- Every tty's output is as it was. -/
def TtyKept (k u : KernelData) : Prop :=
  ∀ id, (u.tty? id).map Tty.output = (k.tty? id).map Tty.output

namespace TtyKept

theorem refl (k : KernelData) : TtyKept k k := fun _ => rfl

theorem trans {a b c : KernelData} (ab : TtyKept a b) (bc : TtyKept b c) : TtyKept a c :=
  fun id => (bc id).trans (ab id)

theorem of_ttys {k u : KernelData} (same : u.ttys = k.ttys) : TtyKept k u := by
  intro id
  simp only [KernelData.tty?, same]

end TtyKept

/-- An edge that keeps every tty's output writes nothing to a tty. -/
theorem ttyWritten_nil {s u : KernelState} (kept : TtyKept s.external u.external) :
    ∀ t, ttyWritten s u t = [] := by
  intro t
  have same := kept t
  unfold ttyWritten
  cases hs : s.external.tty? t with
  | none =>
    cases hu : u.external.tty? t with
    | none => rfl
    | some x => rw [hs, hu] at same; cases same
  | some a =>
    cases hu : u.external.tty? t with
    | none => rw [hs, hu] at same; cases same
    | some b =>
      rw [hs, hu] at same
      simp only [Option.map_some, Option.some.injEq] at same
      simp [same]

/-! ## Files -/

/-- Ttys and files as an edge that writes neither leaves them. -/
structure EdgeFrame (k u : KernelData) : Prop where
  tty : TtyKept k u
  files : Files.InodeFrame k u

namespace EdgeFrame

/-- A change outside the ttys, the file system and the backing. -/
theorem same {k u : KernelData} (ttys : u.ttys = k.ttys := by rfl)
    (fileSystem : u.fileSystem = k.fileSystem := by rfl) (backing : u.backing = k.backing := by rfl) :
    EdgeFrame k u :=
  ⟨.of_ttys ttys, ⟨fileSystem, fun _ _ _ _ => by rw [backing]⟩⟩

end EdgeFrame

/-- The boot root has the model file's shape: no inode 7 and no `/m` yet. -/
theorem boot_shape (minor : Nat) : ModelFileShape (bootRoot gateElf minor).tree := by
  have absent : (bootRoot gateElf minor).tree.contents.get? 7 = none := rfl
  have noMeta : (bootRoot gateElf minor).tree.metadata.get? 7 = none := rfl
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro md found
    rw [noMeta] at found
    cases found
  · exact Files.weights_root_capacity (fun _ _ => rfl) (fun c found => by rw [absent] at found; cases found)
  · intro dir found entry hit
    have root : (bootRoot gateElf minor).tree.directories.get? 0 =
        (bootRoot gateElf 0).tree.directories.get? 0 := rfl
    have unnamed : ((bootRoot gateElf 0).tree.directories.get? 0).bind
        (fun d => d.entries.get? Llama2c.ckptName) = none := by decide +kernel
    rw [root.symm.trans found] at unnamed
    change dir.entries.get? Llama2c.ckptName = none at unnamed
    rw [unnamed] at hit
    cases hit

/-- The root's shape at a reached state whose edges kept the only-model-file clause. -/
theorem shape_of_reached {h s} (reached : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) : ModelFileShape s.external.fileSystem := by
  cases reached with
  | boot _ loaded => rw [(Files.boot_files loaded).1]; exact boot_shape _
  | @snoc pre before d _ es _ _ => exact shape_after (files ⟨before,d,s,es⟩ (by simp))

theorem shape_of_invariant {h s w} (inv : Invariant installed h s w) :
    ModelFileShape s.external.fileSystem :=
  shape_of_reached inv.reached (fun e mem => (inv.edges e mem).files)

end ProvableZdr.Gate.Proof.Quiet
