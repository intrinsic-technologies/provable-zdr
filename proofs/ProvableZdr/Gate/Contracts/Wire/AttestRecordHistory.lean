import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import ProvableZdr.Gate.Contracts.Wire.AttestCalledMove
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part01
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part02
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part03
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part04
import ProvableZdr.Gate.Contracts.CallSetup.LocalStores.Part03
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge

/-- A reached stretch of dispatcher code ending at the first specified exit.
The history indices let consecutive stretches share their actual prefix. -/
inductive AttestGateSpan (start : BitVec 64) (exits : List (BitVec 64)) :
    List Edge → KernelState → List Edge → KernelState → Prop where
  | reached {pre tail : List Edge} {first : Edge} {s w} :
    Invariant installed (pre ++ first :: tail) s w →
    Control.selected first.before → first.before.RIP = start →
    (∀ e ∈ first :: tail, ∀ i, e.decision = .run i → e.before.RIP ∉ exits) →
    AttestGateSpan start exits pre first.before (pre ++ first :: tail) s

theorem AttestGateSpan.path {p xs h s h' t} (span : AttestGateSpan p xs h s h' t) :
    ∃ w steps, Endpoint installed h s w ∧ Control.selected s ∧ s.RIP = p ∧ DispatcherPath s steps t ∧
      (∀ e ∈ steps, ∃ pre, Control.MachineControl pre e.before) ∧
      ∀ e ∈ steps, ∀ i, e.decision = .run i → e.before.RIP ∉ xs := by
  cases span with
  | @reached tail first _ w inv act pc off =>
    obtain ⟨v,cut⟩ := inv.prefix h.length first (by simp)
    obtain ⟨step,path⟩ := last_segment inv.reached
    refine ⟨v,first :: tail,by simpa using cut.endpoint,act,pc,.cons step (fun _ => trivial) path,?_,off⟩
    intro e mem
    obtain ⟨n,pos⟩ := List.getElem?_of_mem (List.mem_append_right h mem)
    obtain ⟨_,src⟩ := inv.prefix n e pos
    exact ⟨_,src.endpoint.refined.machine⟩

end ProvableZdr.Gate.Contracts.Wire
