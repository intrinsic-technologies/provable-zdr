import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

private theorem extract_before_append (a b : ByteArray) (i j : Nat) (fit : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append,Nat.sub_eq_zero_of_le fit,
    show b.extract (i-a.size) 0 = .empty from ByteArray.extract_eq_empty_iff.mpr (by simp),
    ByteArray.append_empty]

/-- Appending bytes cannot change any record already fully parsed. The old
suffix may have been a fragment of a header, a body, or an invalid header. -/
private theorem go_prefix (a b : ByteArray) (fuel extra pos : Nat) :
    records.go a fuel pos <+: records.go (a ++ b) (fuel + extra) pos := by
  induction fuel generalizing pos with
  | zero => simp [records.go]
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases header : pos + 8 ≤ a.size
    · have room : pos+8 ≤ (a++b).size := by rw [ByteArray.size_append]; omega
      have magic := extract_before_append a b pos (pos+3) (by omega)
      have len := extract_before_append a b (pos+4) (pos+8) header
      by_cases magicOk : a.extract pos (pos+3) = "ZG1".toUTF8
      · let count := Hpke.fromBE (a.extract (pos+4) (pos+8))
        by_cases body : pos+8+count ≤ a.size
        · have roomBody : pos+8+count ≤ (a++b).size := by rw [ByteArray.size_append]; omega
          have byte : (a++b)[pos+3]! = a[pos+3]! := by
            rw [getElem!_pos (a++b) (pos+3) (show pos+3 < (a++b).size by omega),
              getElem!_pos a (pos+3) (show pos+3 < a.size by omega),ByteArray.getElem_append_left (by omega)]
          have payload := extract_before_append a b (pos+8) _ body
          simpa only [records.go,show ¬ pos+8 > a.size by omega,show ¬ pos+8 > (a++b).size by omega,
            magic,magicOk,bne_self_eq_false,decide_false,Bool.false_or,Bool.false_eq_true,ite_false,len,
            ← show count = Hpke.fromBE (a.extract (pos+4) (pos+8)) from rfl,
            show ¬ pos+8+count > a.size by omega,show ¬ pos+8+count > (a++b).size by omega,
            byte,payload,Id.run,pure,List.cons_prefix_cons,true_and] using ih (pos+8+count)
        · have short : pos+8+Hpke.fromBE (a.extract (pos+4) (pos+8)) > a.size := Nat.not_le.mp body
          simp [records.go,magicOk,short]
      · have bad : a.extract pos (pos+3) ≠ "ZG1".toByteArray := magicOk
        simp [records.go,bad]
    · simp [records.go,Nat.not_le.mp header]

theorem records_prefix (a b : ByteArray) : records a <+: records (a ++ b) := by
  have bound : a.size / 8 ≤ (a++b).size / 8 := by rw [ByteArray.size_append]; omega
  unfold records
  simpa only [Nat.add_sub_of_le bound] using go_prefix a b (a.size / 8) ((a++b).size / 8 - a.size / 8) 0

private theorem concat_tail (xs : List ByteArray) (acc : ByteArray) :
    xs.foldl (· ++ ·) acc = acc ++ xs.foldl (· ++ ·) .empty := by
  letI : Std.Associative (fun a b : ByteArray => a ++ b) := ⟨fun _ _ _ => ByteArray.append_assoc⟩
  have h := List.foldl_assoc (op := fun a b : ByteArray => a ++ b) (l := xs) (a₁ := acc) (a₂ := .empty)
  simpa only [ByteArray.append_empty] using h

theorem received_prefix (m : Model) (pre tail : List Edge) :
    (rxAt m pre).frames <+: (rxAt m (pre ++ tail)).frames ∧
    (rxAt m pre).draws <+: (rxAt m (pre ++ tail)).draws ∧
    (rxAt m pre).nsm <+: (rxAt m (pre ++ tail)).nsm := by
  simp only [rxAt,received,List.filterMap_append,List.flatMap_append,List.foldl_append]
  exact ⟨by rw [concat_tail (tail.filterMap _)]; exact records_prefix _ _,
    List.prefix_append ..,List.prefix_append ..⟩

set_option quotPrecheck false
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame
expose_eqn ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame as nextFrame_def

private theorem next_append {phase tag fs f rest} (next : Next phase tag fs = some (f,rest)) (extra) :
    Next phase tag (fs ++ extra) = some (f,rest ++ extra) := by
  induction fs with
  | nil => rw [nextFrame_def] at next; contradiction
  | cons g gs ih =>
    rw [nextFrame_def] at next
    rw [List.cons_append,nextFrame_def]
    dsimp only at next ⊢
    by_cases len : lengthOk phase g.kind g.body.size = true
    · by_cases kind : g.kind = tag
      · subst tag
        have equal : (g,gs) = (f,rest) := Option.some.inj (by simpa [len] using next)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
        simp [len]
      · have earlier : Next phase tag gs = some (f,rest) := by simpa [len,kind] using next
        simpa [len,kind] using ih earlier
    · simp [len] at next

theorem sk_extends {a b : Received} (draws : a.draws <+: b.draws) {key} (derived : sk a = some key) :
    sk b = some key := by
  obtain ⟨extra,eq⟩ := draws
  unfold sk at *
  apply List.IsPrefix.findSome?_eq_some _ derived
  rw [← eq,List.take_append,List.takeWhile_append]
  split
  · exact (List.takeWhile_prefix _).trans (List.prefix_append ..)
  · exact List.prefix_refl _

theorem loadKeys_extends {a b : Received} {kw keys fs} (loaded : loadKeys a = some (kw,keys,fs))
    {extra} (frames : b.frames = a.frames ++ extra)
    (draws : a.draws <+: b.draws) (nsm : a.nsm <+: b.nsm) :
    loadKeys b = some (kw,keys,fs ++ extra) := by
  unfold loadKeys at loaded ⊢
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at loaded
  obtain ⟨⟨attest,rest⟩,first,key,derived,raw,head,doc,decoded,⟨load,after⟩,second,
    ⟨kw',k'⟩,opened,tuple⟩ := loaded
  cases tuple
  obtain ⟨more,ne⟩ := nsm
  have keepHead : b.nsm.head? = some raw := by rw [← ne,List.head?_append,head]; rfl
  rw [frames,next_append first extra]
  simp only [Option.bind_eq_bind,Option.bind_some,sk_extends draws derived,keepHead,decoded,
    next_append second extra,opened,Option.pure_def]

end ProvableZdr.Gate.Contracts.Reply
