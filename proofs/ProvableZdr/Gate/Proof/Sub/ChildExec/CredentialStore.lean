import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialLoad

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open X86 X86.Helpers X86.UserProcess X86Proofs Census Extra Extra.ChildTrack Sub.ChildExecPath

/-- All sixteen CONFIG bytes still read identically through the tracked child. -/
def SameIds (s u : KernelState) (tid : Tid) : Prop :=
  ∀ kind, ∀ j : Fin 8, taskByte u tid ((slot kind).toNat+j.val) = taskByte s tid ((slot kind).toNat+j.val)

theorem SameIds.same {s u : KernelState} {tid} (eq : u.external = s.external) : SameIds s u tid := by
  intro kind j
  simp only [taskByte,eq]

theorem SameIds.flag {s u : KernelState} {tid}
    (store : u.external = Machine.Platform.writeByte s.external 0x44e000 1) : SameIds s u tid := by
  have check : ∀ kind, ∀ j : Fin 8,
      0x44e000 % BackingStore.pageSize ≠ ((slot kind).toNat+j.val) % BackingStore.pageSize := by
    intro kind; cases kind <;> decide +kernel
  exact fun kind j => taskByte_store_apart store (check kind j)

theorem SameIds.call {s u : KernelState} {tid} (value : BitVec 64)
    (store : u.external = memStore s.external 0x4479c8 value) : SameIds s u tid := by
  have check : ∀ kind, ∀ j i : Fin 8,
      ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 i.val).toNat % BackingStore.pageSize ≠
      ((slot kind).toNat+j.val) % BackingStore.pageSize := by
    intro kind; cases kind <;> decide +kernel
  exact fun kind j => taskByte_word_apart value store (check kind j)

/-- All post-dup stores use one of thirteen stack words. Neither credential
field shares a page offset with a byte those stores can change. -/
theorem SameIds.body {s u : KernelState} {tid addr site} {i : StepInputs}
    (found : postBody? addr = some site) (sp : s.regValue .rsp = 0x4479d0)
    (written : u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external) :
    SameIds s u tid := by
  have mode := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.body_write_class) found written
  cases ac : site.access with
  | reg | load => rw [ac] at mode; exact .same mode
  | store off =>
    rw [ac] at mode
    obtain ⟨member,value,store⟩ := mode
    rw [sp] at store
    have check : ∀ kind, ∀ o ∈ (List.range 13).map (fun n => 0x1e0 + 8*n), ∀ n j : Fin 8,
        ((0x4479d0 : BitVec 64) + BitVec.ofNat 64 o + BitVec.ofNat 64 n.val).toNat % BackingStore.pageSize ≠
        ((slot kind).toNat + j.val) % BackingStore.pageSize := by
      intro kind; cases kind <;> decide +kernel
    intro kind j
    apply taskByte_word_apart value store
    intro n
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using check kind off.toNat member n j

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
