import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Common
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketStorage

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude Extra.KernelStop Extra.KernelStop.Pid1SocketFiles

theorem Carried.noFork {h s w d u es task entry} (k : Carried h s w d u es task entry) :
    AttemptPriorForksFail h := by
  apply beforeFork k.inv k.site k.transfers
  intro e mem
  obtain ⟨pre,tail,split⟩ := List.append_of_mem mem
  exact (k.past split).machine

theorem Carried.socketStorage {h s w d u es task entry} (k : Carried h s w d u es task entry) :
    BootStorage s.external ∧ Holds s.external :=
  socketStorageBeforeFork k.inv k.parts (fun eq => k.past eq) k.noFork

/-- The PID-1 slot classification allows a socket only in slot 1. -/
theorem socketSlotOne {s : KernelState} {fd : Nat} {id f} («slots» : Pid1FdsSlots s)
    (opened : descriptorFile? s pid1 fd = some f) (kind : f.target = .socket id) : fd = 1 := by
  obtain ⟨zero,_,two,three,four,five,six,seven,high⟩ := «slots»
  have admits {P : OpenTarget → Prop} (slot : Pid1OptionalDescriptor s fd P) : P (.socket id) := by
    rcases slot with absent | ⟨g,hit,good⟩
    · rw [opened] at absent; cases absent
    · cases Option.some.inj (hit.symm.trans opened); exact kind ▸ good
  have small : fd < 8 := Nat.lt_of_not_ge (fun big => by rw [high fd big] at opened; cases opened)
  have list : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
  rcases list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases admits zero with bad | bad <;> cases bad
  · rfl
  · rcases admits two with bad | ⟨_,bad⟩ <;> cases bad
  all_goals first
    | obtain ⟨_,bad⟩ := admits three; cases bad
    | obtain ⟨_,bad⟩ := admits four; cases bad
    | obtain ⟨_,bad⟩ := admits five; cases bad
    | obtain ⟨_,bad⟩ := admits six; cases bad
    | obtain ⟨_,bad⟩ := admits seven; cases bad

end ProvableZdr.Gate.Proof.Boot
