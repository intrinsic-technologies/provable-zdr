import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SnRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KvmLeaves
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PathWalk
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesCatalog
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptSlow

/-! # ioctl (row 16): the relations and leaves of its walks

The relation of the files and no-KVM walk, `SNk k u := NoKvm k → SealedFrame k u ∧ NoKvm u`, a
preorder, and the steps both walks share (`IoctlFrame` explains them):

- `from_kvmDescriptor`, `from_kvmDriver`: a description whose target is a KVM driver file cannot
  exist in a kernel with no KVM object, so the `SNk` walk ends there;
- `from_tcsets`: `TCSETS`'s update of the tty value it read at its start keeps every tty's output.

The hooks whose premises are not fixed by the goal (the reached kernel, the descriptor) take them
`by assumption` inside `exact`, so the elaborator assigns them from the hypotheses. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-! ## The files and no KVM object, under the no-KVM premise -/

def SNk (k u : KernelData) : Prop := VM.NoKvm k → SealedFrame k u ∧ VM.NoKvm u

namespace SNk

theorem refl (k : KernelData) : SNk k k := fun free => ⟨.refl k, free⟩

theorem trans {a b c : KernelData} (ab : SNk a b) (bc : SNk b c) : SNk a c := fun free =>
  let ⟨s1, f1⟩ := ab free
  let ⟨s2, f2⟩ := bc f1
  ⟨s1.trans s2, f2⟩

instance : Pre SNk := ⟨refl, trans⟩

theorem of_sn {k u : KernelData} (h : SN k u) : SNk k u := fun free => ⟨h.1, h.2 free⟩

theorem act {α : Type} {op : SysM α} (h : Walk.Act SN op) : Walk.Act SNk op :=
  fun ran => of_sn (h ran)

end SNk

theorem SN.notifyTty (k : KernelData) (tty : TtyId) (ev : BitVec 32) : SN k (k.notifyTty tty ev) :=
  SN.of_files rfl rfl rfl fun free => VM.noKvm_mapEpolls free _

theorem SN.modifyTty (k : KernelData) (id : TtyId) (f : Tty → Tty) : SN k (k.modifyTty id f) :=
  SN.of_fields rfl rfl rfl rfl rfl

theorem SN.ttyNotify (k : KernelData) (id : TtyId) (f : Tty → Tty) (tty : TtyId) (ev : BitVec 32) :
    SN k ((k.modifyTty id f).notifyTty tty ev) :=
  ⟨(SN.modifyTty k id f).1.trans (SN.notifyTty _ tty ev).1,
    fun free => (SN.notifyTty _ tty ev).2 ((SN.modifyTty k id f).2 free)⟩

/-- A KVM driver description in a kernel with no KVM object: no run gets past it. -/
theorem from_kvmDescriptor {k c : KernelData} {table : FileTable}
    {d : Files.DescriptorContext c table} {o} {α : Type} {op : SysM α}
    (t : d.openFile.target = .driver (.kvm o)) (prior : SNk k c) : From SNk k op := by
  intro _ _ _ _ _ free
  exact absurd t ((prior free).2.files _ _ d.openFilePresent o)

theorem from_kvmDriver {k c : KernelData} {table : FileTable}
    {d : Files.DescriptorContext c table} {f : DriverFile} {o} {α : Type} {op : SysM α}
    (t : d.openFile.target = .driver f) (hf : f = .kvm o) (prior : SNk k c) : From SNk k op :=
  from_kvmDescriptor (hf ▸ t) prior

macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| (with_reducible exact from_kvmDescriptor (by assumption) (by assumption)))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| (with_reducible exact from_kvmDriver (by assumption) (by assumption) (by assumption)))

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show SNk _ _); refine SNk.of_sn ?_; first
        | exact SN.ttyNotify _ _ _ _ _
        | exact SN.notifyTty _ _ _
        | (sn_leaf; done)))

theorem snk_from_growing {k : KernelData} {α : Type} {body : SysM α} (hb : From SNk k body) :
    From SNk k (growingStacks body) :=
  from_growingAt (fun _ _ _ _ _ _ hit => SNk.of_sn (SN.growAt _ _ _ _ _ _ hit)) hb

macro_rules | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine snk_from_growing ?_)
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (SNk.act (sn_writeUserScalar _ _ _)))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (SNk.act (sn_writeUserBytesWithCount _ _ _ _)))

/-! ## `TCSETS` in the tty walk -/

/-- `TCSETS`'s update, with the tty value read from `s`: it keeps every tty's output. -/
theorem from_tcsets {k s : KernelData} {id : TtyId} {tty : Tty} (found : s.tty? id = some tty)
    (ps : TtyKept k s) (old termios : Tty.Termios) (ev : BitVec 32) :
    From TtyKept k (modifyKernel fun kernel =>
      (kernel.modifyTty id fun _ => tty.setTermios old termios).notifyTty id ev) := by
  rintro ctx _ _ prior ⟨⟩
  intro t
  have hk := ps id
  rw [found] at hk
  have hc := prior id
  rw [← hk] at hc
  simp only [KernelData.tty?, Std.TreeMap.get?_eq_getElem?] at hk hc
  simp only [KernelData.tty?, KernelData.notifyTty, KernelData.modifyTty,
    Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
  by_cases he : id = t
  · subst t
    simp only [Nat.compare_eq_eq.mpr rfl, ite_true]
    rw [← hk]
    cases h : ctx.kernel.ttys[id]? with
    | none => rw [h] at hc; cases hc
    | some _ => rfl
  · have hne : compare id t ≠ .eq := fun hc => he (Nat.compare_eq_eq.mp hc)
    simp only [hne, ↓reduceIte]
    have := prior t
    simpa only [KernelData.tty?, Std.TreeMap.get?_eq_getElem?] using this

macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| (with_reducible exact from_tcsets (by assumption) (by assumption) _ _ _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
