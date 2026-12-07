import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate Contracts.Reply

private theorem request_eq {keys i n fs left right}
    (a : RequestPath keys i n fs left) (b : RequestPath keys i n fs right) : left = right := by
  induction a with
  | accept _ _ v => cases b <;> grind
  | skip _ _ v _ ih => cases b <;> first | apply ih; assumption | grind
  | advance _ _ ne v _ ih => cases b <;> first | apply ih; assumption | grind

/-- Later reads can append records beyond the selected fork. Parsing the
same attested LOAD, weights and request at the end gives the same bytes. -/
theorem fork_inputs {tr : Trace} {pre tail i req weights kw keys rest w fs r}
    (cut : tr.edges = pre ++ tail) (fork : ChildFds.ForkRequest pre i req weights)
    (link : LoadKeyLink tr) (loaded : loadKeys (received installed tr) = some (kw,keys,rest))
    (chunks : weightsOf (received installed tr) = some (w,fs))
    (request : RequestPath keys i 0 fs r) : req = r ∧ weights = w := by
  have extend (xs : List Edge) : ChildFds.ForkRequest (pre ++ xs.reverse) i req weights := by
    induction xs with
    | nil => simpa using fork
    | cons edge xs ih => simpa [List.append_assoc] using forkRequest_snoc ih edge
  have full : ChildFds.ForkRequest tr.edges i req weights := by
    rw [cut]
    simpa using extend tail.reverse
  obtain ⟨g,ks,cs,k,afterLoad,afterWeights,recs,witness,stage,loop,path⟩ := full
  obtain ⟨R,frames⟩ := recs .empty
  rw [ByteArray.append_empty] at frames
  have key (sk) (eq : g = some sk) : Spec.Gate.sk (received installed tr) = some sk ∧
      ∃ raw d, (received installed tr).nsm.head? = some raw ∧ document raw = some d := by
    obtain ⟨pre,tail,split,atKey⟩ := witness sk eq
    exact link pre tail sk split atKey
  obtain ⟨_,_,_,sk,eq,_⟩ := show Loaded g k ks cs afterLoad from stage
  have auth := loadKeys_of_loaded stage frames (fun sk eq => (key sk eq).1) (key sk eq).2
  have data := weightsOf_of_loop auth (loop R)
  obtain ⟨_,rfl,_⟩ := Prod.mk.inj (Option.some.inj (auth.symm.trans loaded))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (data.symm.trans chunks))
  exact ⟨request_eq (path R) request,rfl⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
