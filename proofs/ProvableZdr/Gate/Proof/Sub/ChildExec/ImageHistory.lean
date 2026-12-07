import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitTrace

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack
open Sub.KfFields.ExecLimits

inductive Setter | gid | uid | limit (c : LimitCall)

def setters : List Setter := [.gid,.uid,.limit .stack,.limit .core,.limit .nofile,.limit .addressSpace,.limit .data]

def Setter.kind : Setter → Option Setresid.Kind
  | .gid => some .group | .uid => some .user | .limit _ => none

def Setter.limitValue : Setter → Option (Nat × Nat)
  | .limit c => some (c.resource.toNat,LimitWords.value c) | _ => none

/-- These are exactly the child calls which cannot be skipped by a successful history.
An earlier exec or exit-group cannot hide among the ordinary edges. -/
def Quiet (tid : Tid) (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.tid = tid → c.nr ∉ [119,117,302,59,231]

def Measured (tid : Tid) (e : Edge) : Setter → Prop
  | .gid => ZeroSetter tid .group e
  | .uid => ZeroSetter tid .user e
  | .limit c => (∃ raw, e.call = some ⟨tid,302,raw,some 0⟩) ∧
    Sub.KfFields.ExecLimits.Site tid e (c.resource.toNat,LimitWords.value c)

/-- Each marked event retains its actual edge. All intervening events have a
checkable reason they cannot supply any of this child's seven setters. -/
inductive Seen (tid : Tid) : List Edge → List Setter → Prop where
  | nil : Seen tid [] []
  | quiet {xs ks e} : Seen tid xs ks → Quiet tid e → Seen tid (xs ++ [e]) ks
  | mark {xs ks e k} : Seen tid xs ks → Measured tid e k → Seen tid (xs ++ [e]) (ks ++ [k])

private theorem Quiet.noLimit {tid e} (ordinary : Quiet tid e) : isSetter tid e = false := by
  cases eq : e.call with
  | none => simp [isSetter,eq]
  | some c =>
    by_cases who : c.tid = tid
    · have nr : c.nr ≠ 302 := fun yes => ordinary c eq who (by simp [yes])
      simp [isSetter,eq,who,nr]
    · simp [isSetter,eq,who]

private theorem limit_snoc {tid xs vals} (rows : SiteRows tid xs vals) {e v} (last : Sub.KfFields.ExecLimits.Site tid e v) :
    SiteRows tid (xs ++ [e]) (vals ++ [v]) := by
  induction rows with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

theorem Seen.limitRows {tid xs ks} (seen : Seen tid xs ks) :
    SiteRows tid (xs.filter (isSetter tid)) (ks.filterMap Setter.limitValue) := by
  induction seen with
  | nil => exact .nil
  | quiet _ q ih => simpa [List.filter_append,q.noLimit] using ih
  | @mark xs ks e k _ hit ih =>
    cases k with
    | gid | uid =>
      obtain ⟨_,raw,_,eq⟩ := hit
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.limitValue,isSetter,eq,setresNumber] using ih
    | limit c =>
      obtain ⟨⟨raw,eq⟩,site⟩ := hit
      have keep : isSetter tid e = true := by simp [isSetter,eq]
      simpa [List.filter_append,List.filterMap_append,List.filterMap_cons,Setter.limitValue,keep] using limit_snoc ih site

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
