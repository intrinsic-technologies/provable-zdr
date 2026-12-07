import ProvableZdr.Gate.Proof.Pid1Prov.IncomingCases
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

/-- Check every branch and switch target, and the immediate target of a CALL. -/
private def ordinaryRow (row : Nat × Flow) : Bool :=
  match row.2 with
  | .next ts => ts.all (ordinaryCase row.1)
  | .call t _ => ordinaryCase row.1 t
  | _ => true

/-- For this RET, check each continuation of a call to the function containing it. -/
private def matchedReturn (a : Nat) (row : Nat × Flow) : Bool :=
  match row.2 with
  | .call fn cont => fn != fnOf a || ordinaryCase a cont || returnCase a cont
  | _ => true

private def returnRow (row : Nat × Flow) : Bool :=
  match row.2 with
  | .ret => successors.all (matchedReturn row.1)
  | _ => true

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem ordinaryChecked : successors.all ordinaryRow = true := by
  rw [successors,List.all_flatten]
  kept_spans

private theorem returnsChecked : successors.all returnRow = true := by
  rw [successors,List.all_flatten]
  kept_spans

theorem cases_of_next {a b ts} (row : (a,Flow.next ts) ∈ successors) (dest : b ∈ ts) :
    ordinaryCase a b = true :=
  List.all_eq_true.mp (show ts.all (ordinaryCase a) = true from List.all_eq_true.mp ordinaryChecked _ row) _ dest

theorem cases_of_call {a b r} (row : (a,Flow.call b r) ∈ successors) :
    ordinaryCase a b = true := List.all_eq_true.mp ordinaryChecked _ row

theorem cases_of_ret {a b caller} (ret : (a,Flow.ret) ∈ successors)
    (call : (caller,Flow.call (fnOf a) b) ∈ successors) :
    ordinaryCase a b = true ∨ returnCase a b = true := by
  have all : successors.all (matchedReturn a) = true := List.all_eq_true.mp returnsChecked _ ret
  simpa [matchedReturn] using List.all_eq_true.mp all _ call

end ProvableZdr.Gate.Proof.Pid1Prov
