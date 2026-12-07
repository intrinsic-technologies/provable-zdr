import ProvableZdr.Gate.Census.Prov.PointerData
import ProvableZdr.Gate.Census.Prov.CaseJoin
import ProvableZdr.Gate.Census.Prov.ReturnGuard

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine WriteCensus

def PointerAlternative.Case (alt : PointerAlternative) (kind : WriteKind) : Case where
  values := alt.caller.toList.map (returnGuard 0)
  stores := [(kind,alt.object)]

def pointerCases (pc : Nat) (rows : List Case) : List Case :=
  match pointerStoreAt pc with
  | none => rows
  | some site => rows.flatMap fun row => site.alternatives.map (fun alt => row.join (alt.Case site.kind))

theorem pointerCases_base {pc rows c h s ctx} (selected : c ∈ pointerCases pc rows) (ok : c.Holds h s ctx) :
    ∃ base ∈ rows, base.Holds h s ctx := by
  unfold pointerCases at selected
  split at selected
  · exact ⟨c,selected,ok⟩
  · obtain ⟨base,member,more⟩ := List.mem_flatMap.mp selected
    obtain ⟨alt,_,rfl⟩ := List.mem_map.mp more
    exact ⟨base,member,(Case.join_iff.mp ok).1⟩

theorem pointerCases_select {pc rows c h s ctx site} (ip : pointerStoreAt pc = some site)
    (selected : c ∈ pointerCases pc rows) (ok : c.Holds h s ctx) :
    ∃ a ∈ site.alternatives, a.object.Covers site.kind h s ctx ∧
      ∀ call ∈ a.caller.toList, (returnGuard 0 call).Holds h s ctx := by
  simp only [pointerCases,ip] at selected
  obtain ⟨base,_,more⟩ := List.mem_flatMap.mp selected
  obtain ⟨a,member,rfl⟩ := List.mem_map.mp more
  have column := (Case.join_iff.mp ok).2
  exact ⟨a,member,column.2.1 _ List.mem_cons_self,fun call hit => column.1 _ (List.mem_map_of_mem hit)⟩

end ProvableZdr.Gate.Proof.Census.Prov
