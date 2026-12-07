import ProvableZdr.Gate.Census.Prov.Facts

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup

def atOrigin (loc : Location) (base : Base) (offset : Int := 0) : ValueFact :=
  ⟨loc,[⟨.base base,offset,offset⟩]⟩

def callerSlot (depth site below : Nat) : Slot :=
  ⟨.argument depth site .rsp, -(below : Int)⟩

/-- The selected case names both the outstanding call and its measured return word. -/
def returnGuard (depth : Nat) (call : Nat × Nat) : ValueFact :=
  atOrigin (.spill (callerSlot depth call.1 8)) (.constant call.2)

theorem returnGuard_iff {h s ctx depth call} :
    (returnGuard depth call).Holds h s ctx ↔
      ∃ f, ∃ a : Nat, (callStack h)[depth]? = some f ∧ f.edge.before.RIP.toNat = call.1 ∧
        (a : Int) = (f.edge.before.regValue .rsp).toNat - (8 : Int) ∧ WordAt s a call.2 := by
  simp only [returnGuard,atOrigin,ValueFact.Holds,Location.HasValue,Range.Contains,Origin.Denotes,
    Base.Denotes,callerSlot,Slot.At,List.mem_singleton,exists_eq_left, Int.add_zero]
  constructor
  · rintro ⟨v,⟨a,⟨b,⟨f,atDepth,site,base⟩,offset⟩,word⟩,lo,hi⟩
    exact ⟨f,a,atDepth,site,by omega,(show v = call.2 by omega) ▸ word⟩
  · rintro ⟨f,a,atDepth,site,offset,word⟩
    exact ⟨call.2,⟨a,⟨_,⟨f,atDepth,site,rfl⟩,by omega⟩,word⟩,by omega,by omega⟩

end ProvableZdr.Gate.Proof.Census.Prov
