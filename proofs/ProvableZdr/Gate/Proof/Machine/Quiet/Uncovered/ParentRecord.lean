import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentHeader
import ProvableZdr.Gate.Contracts.Reply.LoadKey

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Reply

/-- The NSM response that enabled LOAD already had the current derived key.
The request on that edge forces a successful draw in its own prefix. -/
theorem key_response {h s w key} (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .load key ∨
      ∃ f, (monAt installed h).session.phase = .sending f (.load key))
    (derived : sk (rxAt installed h) = some key) :
    ∃ pre e post raw doc, h = pre ++ e :: post ∧ raw ∈ (installed.nsm.observe e).2 ∧
      document raw = some doc ∧ sk (rxAt installed (pre ++ [e])) = some key := by
  have load : cls (cutMon h).session.phase = .load := by
    rcases phase with ph | ⟨_,ph⟩ <;> change (cutMon h).session.phase = _ at ph <;> rw [ph] <;> rfl
  obtain ⟨pre,e,post,_,raw,doc,split,replies,accepted,_,_⟩ : Leaves h := by
    rcases leaveInv_all h with ⟨early,_⟩ | ⟨done,_⟩ | history
    · simp [Early,load] at early
    · rw [load] at done; contradiction
    · exact history
  obtain ⟨_,_,request,_⟩ := nsm_reply_facts (e := e) (by rw [replies]; simp)
  obtain ⟨_,past⟩ := Contracts.Reply.after_edge inv split
  rcases past.endpoint.nsm with empty | ⟨_,old,_,_,found,_⟩
  · simp only [nsmRequests,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at empty
    exact (request (List.append_eq_nil_iff.mp empty).2).elim
  · have whole : h = (pre ++ [e]) ++ post := by simp [split]
    have grows := (received_prefix installed (pre ++ [e]) post).2.1
    have here : sk (rxAt installed h) = some old := whole ▸ sk_extends grows found
    cases Option.some.inj (here.symm.trans derived)
    exact ⟨pre,e,post,raw,doc,split,replies ▸ List.mem_cons_self,accepted,found⟩

/-- At the record header the cut supplies the scalar bytes and the derived key.
Only the LOAD phase can require a key here. -/
theorem record_entry {h s w i u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s (.run i) u es) (cut : CutArrival h s (.run i) u es w)
    (on : Control.selected u) (pc : u.RIP = 0x400b5d) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have record := (cut inv.endpoint.memory).record ⟨on.1,on.2,pc⟩
  constructor
  · intro header _ atPC; cases header <;> rw [pc] at atPC <;> exact absurd atPC (by decide)
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ atPC; rw [pc] at atPC; exact absurd atPC (by decide)
  · intro d v ev c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ _ atPC; rw [pc] at atPC; exact absurd atPC (by decide)
  · intro _ _ atPC; rw [pc] at atPC; exact absurd atPC (by decide)
  · intro _ _ atPC; rw [pc] at atPC; exact absurd atPC (by decide)
  · intro _ _ atPC; rw [pc] at atPC; exact absurd atPC (by decide)
  · intro _ lo _; rw [pc] at lo; exact absurd lo (by decide)
  · intro key _ phase
    rcases phase with ph | ⟨f,ph⟩
    · rw [ph] at record
      obtain ⟨_,derived,size,scalar,_⟩ := record
      have prior := key_response inv (.inl (quiet.2.2.2.2 ▸ ph)) (quiet.2.2.1 ▸ derived)
      obtain ⟨pre,e,post,raw,doc,split,seen,decoded,keyAt⟩ := prior
      exact ⟨⟨pre,e,post ++ [⟨s,.run i,u,es⟩],raw,doc,by simp [split],seen,decoded,keyAt⟩,
        derived,size,scalar⟩
    · rw [ph] at record
      exact False.elim record

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
