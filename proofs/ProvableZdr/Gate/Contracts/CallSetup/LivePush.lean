import ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots
import ProvableZdr.Gate.Contracts.CallSetup.BlockHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- A completed gate CALL extends the outstanding stack by its actual edge.
The retirement at gate_stop is a LEA and cannot match a measured CALL. -/
theorem callStack_push {h : List Edge} {s i u n} (active : Control.selected s)
    (run : Ordinary pid1 s i u) (atCall : gateCallLength s.RIP.toNat = some n) :
    let e : Edge := ⟨s,.run i,u,[]⟩
    callStack (h ++ [e]) = ⟨e,n⟩ :: callStack h := by
  have ne : s.RIP.toNat ≠ 0x400083 := by
    intro eq
    rw [eq,show gateCallLength 0x400083 = none by decide +kernel] at atCall
    contradiction
  simp [callStack_snoc,stackChange,active,run,atCall,ne,adjustStack]

private theorem byte_presence (s u : KernelState)
    (keep : u.external = {s.external with backing := u.external.backing}) (a : Nat) :
    (Control.gateByte u a).isSome = (Control.gateByte s a).isSome := by
  unfold Control.gateByte
  rw [keep]
  cases task : s.external.task? pid1 with
  | none => simp [KernelData.task?] at task ⊢; simp [task]
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [KernelData.task?, KernelData.space?] at task vm ⊢; simp [task, vm]
    | some sp =>
      simp only [KernelData.task?] at task ⊢
      simp only [KernelData.space?] at vm ⊢
      simp only [task,vm,bind,Option.bind]
      split
      · unfold AddressSpace.readByte?
        cases r : sp.resolve a with
        | none => rfl
        | some cell =>
          rcases cell with ⟨mapping,page,off⟩
          by_cases ok : mapping.permissions.allows .read = true <;> simp [ok]
      · rfl

/-- A CALL's machine readback initializes the top eight saved bytes
in the parent's address space, directly from its reached BSS mapping. -/
theorem pushed_slot_saved {h s i u n} (m : Control.MachineControl h s) (active : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing})
    (word : memLoad u.external (pushAddr s) 64 = BitVec.add (n := 64) s.RIP (BitVec.ofNat 64 n))
    (base : 0x408000 ≤ (pushAddr s).toNat) (limit : (pushAddr s).toNat + 8 ≤ 0x554728) :
    SlotSaved u ⟨⟨s,.run i,u,[]⟩,n⟩ := by
  obtain ⟨ref,_,_⟩ := m.user active
  have present := Option.get_mem ref.present
  have selected : Control.selected u := by
    unfold Control.selected
    rw [keep]
    exact active
  apply SlotSaved.of_word (f := ⟨⟨s,.run i,u,[]⟩,n⟩) selected _ word
  intro j hj
  change (Control.gateByte u ((pushAddr s) + BitVec.ofNat 64 j).toNat).isSome = true
  rw [byte_presence s u keep,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  exact m.images.gateBssReadable present (by omega) (by omega)

end ProvableZdr.Gate.Proof.CallSetup
