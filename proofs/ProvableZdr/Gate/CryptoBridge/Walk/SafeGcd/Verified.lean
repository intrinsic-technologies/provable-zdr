-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page000
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page001
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page002
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page003
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page004
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page005
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page006
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page007
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page008
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page009
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page010
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page011
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page012
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page013
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page014
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page015
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page016
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page017
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page018
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page019
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page020
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page021
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page022
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page023
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page024
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page025
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page026
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page027
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page028
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page029
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page030
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page031
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page032
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page033
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page034
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page035
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page036
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page037
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page038
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page039
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page040
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page041
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page042
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page043
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page044
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page045
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page046
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page047
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page048
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page049
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page050
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page051
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page052
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page053
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page054
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page055
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page056
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page057
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page058
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page059
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page060
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page061
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page062
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page063
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page064
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page065
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page066
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page067
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page068
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page069
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page070
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page071
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Edges.Page072

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem safeGcdCoreRows : CoreRows := by
  apply coreRowsOfProgram (allowed := Allowed)
  · exact ⟨points058,List.mem_of_getElem? (i := 58) rfl,List.mem_of_getElem? (i := 26) rfl⟩
  · have all : ∀ page ∈ points, ∀ pt ∈ page, Checked Allowed pt := by
      simp only [points, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨checkedPage000, checkedPage001, checkedPage002, checkedPage003, checkedPage004, checkedPage005, checkedPage006, checkedPage007, checkedPage008, checkedPage009, checkedPage010, checkedPage011, checkedPage012, checkedPage013, checkedPage014, checkedPage015, checkedPage016, checkedPage017, checkedPage018, checkedPage019, checkedPage020, checkedPage021, checkedPage022, checkedPage023, checkedPage024, checkedPage025, checkedPage026, checkedPage027, checkedPage028, checkedPage029, checkedPage030, checkedPage031, checkedPage032, checkedPage033, checkedPage034, checkedPage035, checkedPage036, checkedPage037, checkedPage038, checkedPage039, checkedPage040, checkedPage041, checkedPage042, checkedPage043, checkedPage044, checkedPage045, checkedPage046, checkedPage047, checkedPage048, checkedPage049, checkedPage050, checkedPage051, checkedPage052, checkedPage053, checkedPage054, checkedPage055, checkedPage056, checkedPage057, checkedPage058, checkedPage059, checkedPage060, checkedPage061, checkedPage062, checkedPage063, checkedPage064, checkedPage065, checkedPage066, checkedPage067, checkedPage068, checkedPage069, checkedPage070, checkedPage071, checkedPage072⟩
    rintro pt ⟨page, member, hit⟩
    exact all page member pt hit

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
