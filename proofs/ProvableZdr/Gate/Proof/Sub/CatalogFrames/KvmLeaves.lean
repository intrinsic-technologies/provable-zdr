import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SealedNoKvm
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KvmReads

/-! # `KVM_RUN`'s guest stores in the files, KVM and tty walks

A guest store writes the VM's space (`Kvm.writeSpace`): private file pages are copied, then the
backing store is written in place where no page shows its file. `sealed_backingAt` is
`sealed_backing` for a space found by its identifier rather than the current one. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-- A kernel write in place into a space of the kernel keeps the tree and the file bytes, and the
pages sealed. -/
theorem sealed_backingAt {k : KernelData} {b : BackingStore} {space : AddressSpace} {addr : Nat}
    {bytes : List UInt8} {id : AddressSpaceId} (found : k.space? id = some space)
    (written : space.writeBytes k.backing addr bytes = some b) :
    SealedFrame k { k with backing := b } := by
  intro sealed
  have next := VM.writeBytes_nextPage written
  refine ⟨⟨rfl, ?_⟩, sealed.same rfl (by first | exact next | exact next.symm) rfl⟩
  intro p hp off hoff
  unfold AddressSpace.writeBytes at written
  simp only [Option.bind_eq_bind, guard] at written
  split at written
  · rename_i ok
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at written
    subst written
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at ok
    by_cases empty : bytes.length = 0
    · rw [List.length_eq_zero_iff.mp empty]
      rfl
    have clean := noFilePages_of_showsFileIn ok.2 empty
    have fold : ∀ (l : List (UInt8 × Nat)) (acc : BackingStore), (∀ e ∈ l, e.2 < bytes.length) →
        (l.foldl (fun backing (byte, offset) => space.writeByte backing (addr + offset) byte)
          acc).read p off = acc.read p off := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons e rest ih =>
        intro acc inside
        rw [List.foldl_cons, ih _ (fun e' he' => inside e' (List.mem_cons_of_mem _ he'))]
        have lt := inside e List.mem_cons_self
        apply (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Sealed ProvableZdr.Gate.Proof.Quiet.Handlers.writeByte_keeps) found sealed _ acc e.1 hp hoff
        intro m hm
        exact clean _ (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega)) m hm
    exact fold _ k.backing (fun e he => by have := List.snd_lt_of_mem_zipIdx he; omega)
  · simp [failure] at written

theorem SN.writeSpace {k u : KernelData} {sid : AddressSpaceId} {addr : Nat} {bytes : List UInt8}
    (h : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) k sid addr bytes = some u) :
    SN k u := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeSpace))))
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  rintro ⟨sp, found, b, written, rfl⟩
  refine SN.trans (SN.copyFilePages _ _ _ _) ⟨sealed_backingAt found written, fun free => ?_⟩
  exact ⟨free.files, free.vms⟩

theorem TtyKept.writeSpace {k u : KernelData} {sid : AddressSpaceId} {addr : Nat}
    {bytes : List UInt8}
    (h : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) k sid addr bytes = some u) :
    TtyKept k u := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeSpace))))
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  rintro ⟨sp, found, b, written, rfl⟩
  exact (TtyKept.copyFilePages _ _ _ _).trans (TtyKept.of_ttys rfl)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic|
    ((with_reducible show SN _ _); exact SN.writeSpace (by assumption)))

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic|
    ((with_reducible show TtyKept _ _); exact TtyKept.writeSpace (by assumption)))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
