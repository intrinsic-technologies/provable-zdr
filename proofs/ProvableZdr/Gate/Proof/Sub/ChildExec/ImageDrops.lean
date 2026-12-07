import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack

private def concerns (tid : Tid) (e : Edge) : Bool :=
  e.call.any fun c => c.tid == tid && [117,119,59,231].contains c.nr

private theorem quiet_concerns {e tid} (quiet : Quiet tid e) : concerns tid e = false := by
  cases found : e.call with
  | none => simp [concerns,found]
  | some c =>
    by_cases who : c.tid = tid
    · have miss := quiet c found who
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
      simp [concerns,found,who,miss.1,miss.2.1,miss.2.2.2.1,miss.2.2.2.2]
    · simp [concerns,found,who]

private inductive ChangesIds (tid : Tid) : List Edge → List Setresid.Kind → Prop where
  | nil : ChangesIds tid [] []
  | cons {e k xs ks} : ZeroSetter tid k e → ChangesIds tid xs ks → ChangesIds tid (e :: xs) (k :: ks)

private theorem ChangesIds.snoc {tid xs ks} (prev : ChangesIds tid xs ks) {e k} (hit : ZeroSetter tid k e) :
    ChangesIds tid (xs ++ [e]) (ks ++ [k]) := by
  induction prev with
  | nil => exact .cons hit .nil
  | cons head _ ih => exact .cons head ih

private theorem idRows {tid xs ks} (hist : Seen tid xs ks) :
    ChangesIds tid (xs.filter (concerns tid)) (ks.filterMap Setter.kind) := by
  induction hist with
  | nil => exact .nil
  | quiet _ q ih => simpa [List.filter_append,quiet_concerns q] using ih
  | @mark xs ks e k _ hit ih =>
    cases k with
    | gid | uid =>
      have last := ih.snoc hit
      obtain ⟨_,raw,_,eq⟩ := hit
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.kind,concerns,eq,setresNumber] using last
    | limit c =>
      obtain ⟨⟨raw,eq⟩,_⟩ := hit
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.kind,concerns,eq] using ih

theorem Seen.drops {tid xs} (seen : Seen tid xs setters) : OrderedDrops tid xs := by
  have rows := idRows seen
  change ChangesIds tid (xs.filter (concerns tid)) [.group,.user] at rows
  generalize listEq : xs.filter (concerns tid) = filtered at rows
  cases rows with
  | @cons g _ _ _ group rest =>
    cases rest with
    | @cons u _ _ _ user finalRows =>
      cases finalRows
      obtain ⟨early,afterG,whole,q0,_,rest⟩ := List.filter_eq_cons_iff.mp listEq
      obtain ⟨middle,late,parts,q1,_,tailEq⟩ := List.filter_eq_cons_iff.mp rest
      have q2 := List.filter_eq_nil_iff.mp tailEq
      refine ⟨early,g,middle,u,late,by rw [whole,parts],group,user,?_⟩
      intro e mem _ _ c found who interested
      have no : ¬ concerns tid e := by
        rcases List.mem_append.mp mem with m | m
        · rcases List.mem_append.mp m with m | m
          · exact q0 _ m
          · exact q1 _ m
        · exact q2 _ m
      apply no
      simpa [concerns,found,who] using interested

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
