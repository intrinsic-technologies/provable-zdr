import ProvableZdr.Gate.Proof.Sub.Kept.Edge

/-! # Pointer stores of a shared callee, by call chain

The provenance table lists one object per caller for a pointer store of a callee with several
callers: `.argument 0 callPC .rsp` is the frame of the caller whose live CALL is at `callPC`.
`tableOK` asks every alternative to miss the row's bytes. On a row whose live spans pin the
innermost CALL sites, an alternative whose CALL site differs from the span's cannot be the one
the store uses: `Base.Denotes` places that frame at the same depth of `callStack`.
`chainTableOK` drops those alternatives, and `ownStep_of_chainTable` turns it into the by-hand
fact `OwnStepKeeps` the engine takes for the PCs of `Row.byHand`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- The alternative misses the bytes, or its CALL site is not the span's at its depth. -/
def chainObjOK (r : Row) (p : Span) (alt : PointerAlternative) : Bool :=
  objectOK r alt ||
    match alt.object.start.base with
    | .argument d callPC _ =>
        match p.chain[d]? with
        | some c => c != callPC
        | none => false
    | _ => false

/-- A pointer store of the table whose alternatives, at every live span of the row on `pc`,
miss the bytes or belong to another caller. -/
def chainTableOK (r : Row) (pc : Nat) : Bool :=
  pointerStorePCs.contains pc &&
    match pointerStoreAt pc with
    | some site => r.live.all fun p => !(p.has pc) || site.alternatives.all (chainObjOK r p)
    | none => false

/-- A frame at depth `d` of the call stack sits at the span's CALL site of that depth. -/
theorem chain_site {h : List Edge} {p : Span} (pre : p.chain <+: callSites h) {d c : Nat}
    (get : p.chain[d]? = some c) {f : CallFrame} (fget : (callStack h)[d]? = some f) :
    f.edge.before.RIP.toNat = c := by
  obtain ⟨t, ht⟩ := pre
  have g : (callSites h)[d]? = some c := by
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]
    exact get
  unfold callSites at g
  rw [List.getElem?_map, fget] at g
  simpa using g

theorem ownStep_of_chainTable {r : Row} {pc : Nat} (reach : ReleasePC.reached pc = true)
    (ok : chainTableOK r pc = true) : OwnStepKeeps r pc := by
  intro h s w i u es inv parts past active at_ live step a q
  obtain ⟨p, pmem, on⟩ := live
  subst at_
  unfold chainTableOK at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨listed, ok⟩ := ok
  split at ok
  · rename_i site found
    have facts : HoldsAt gateTable h s (ThreadContext.capture s) :=
      parts.table.1 active (by simp [gateTable, ThreadContext.capture, reach])
    obtain ⟨alt, altMem, a0, start, _, keep⟩ := pointerStore_frame_of_table inv active
      (by simpa using listed) found facts step
    have hasP : p.has s.RIP.toNat = true := Span.has_iff.mpr ⟨on.1, on.2.1⟩
    have cok := imp_of_not_or (List.all_eq_true.mp ok p pmem) hasP
    have aok := List.all_eq_true.mp cok alt altMem
    unfold chainObjOK at aok
    rw [Bool.or_eq_true] at aok
    rcases aok with objOk | other
    · exact keep a (boundOK_apart inv past objOk start q)
    · exfalso
      obtain ⟨b, den, _⟩ := start
      generalize alt.object.start.base = base at den other
      cases base with
      | constant _ => simp at other
      | phase => simp at other
      | argument d callPC reg =>
        obtain ⟨f, fget, frip, _⟩ := den
        simp only at other
        split at other
        · rename_i c get
          have site := chain_site on.2.2 get fget
          rw [bne_iff_ne] at other
          exact other (site.symm.trans frip)
        · cases other
  · cases ok

end Sub.Kept
end ProvableZdr.Gate.Proof
