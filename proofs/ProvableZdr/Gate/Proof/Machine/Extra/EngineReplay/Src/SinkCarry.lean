import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkCloses
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkFork
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Agree
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Effects

/-! # A ledger slot stays occupied until PID 1 closes that descriptor -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkCarry
open Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Sub.Pid1OpenSites Sub.Kept

def Reader (slot : Option OpenFile) (pipe : PipeId) : Prop :=
  ∃ f, slot = some f ∧ f.target = .pipe pipe ∧ f.status = 0

private theorem same_held {pipe : PipeId} {L L' : Sub.Pid1FdSources.Ledger} {S : Nat → Prop} {n : Nat}
    (same : Same S L L') (outside : ¬ S n) (old : Reader (L n) pipe) : Reader (L' n) pipe := by
  obtain ⟨f,slot,target,status⟩ := old
  obtain ⟨g,newSlot,st,kind⟩ := (same n outside).2 f slot
  exact ⟨g,newSlot,(kind.eq ⟨by rw [target]; nofun,by rw [target]; nofun,by rw [target]; nofun⟩).trans target,st.trans status⟩

private theorem allocated_held {pipe : PipeId} {L L' : Sub.Pid1FdSources.Ledger} {P v n} (alloc : Allocated P v L L')
    (old : Reader (L n) pipe) : Reader (L' n) pipe := by
  rcases alloc with ⟨_,_,same⟩ | ⟨fd,_,_,vacant,_,_,_,same⟩
  · exact same_held same not_false old
  · exact same_held same (by rintro rfl; simp [Reader,vacant] at old) old

private theorem effectReader {pipe : PipeId} {L L' : Sub.Pid1FdSources.Ledger} {nr raw v n} (eff : Sub.Pid1FdSources.Effect nr raw v L L')
    (number : nr ∈ [2,3,41,293]) (apart : nr = 3 → (raw.arg1.setWidth 32).toNat ≠ n)
    (old : Reader (L n) pipe) : Reader (L' n) pipe := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases number with rfl | rfl | rfl | rfl
  · exact allocated_held (eff.opened rfl) old
  · rcases eff.closed rfl with ⟨_,_,same⟩ | ⟨_,_,same⟩
    · exact same_held same not_false old
    · exact same_held same (Ne.symm (apart rfl)) old
  · exact allocated_held (eff.socketed rfl) old
  · rcases eff.piped rfl with ⟨_,same⟩ | ⟨_,rd,wr,_,_,_,_,r,_,w,_,_,_,_,_,_,_,same⟩
    · exact same_held same not_false old
    · exact same_held same (by rintro (rfl | rfl) <;> simp_all [Reader]) old

/-- Occupancy survives each reply unless it closes this very slot. -/
theorem held_step_of_agreement (agree : SourceAgreement) {pipe : PipeId} {h s w d u es n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (avoid : ∀ call : KernelData.PendingSyscall s.external pid1,
      Engine.syscallNumber call.entry.context = 3 → ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ≠ n)
    (old : Reader (pid1FdLedger h n) pipe) :
    Reader (pid1FdLedger (h ++ [⟨s,d,u,es⟩]) n) pipe := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => rwa [pid1FdLedger_snoc_other hit]
  | some pair =>
    obtain ⟨ref,_,_,_,_,_,_,_,eff⟩ := fdReply_effect inv src.machine step hit (agree inv src)
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,_,listed⟩ := Option.bind_eq_some_iff.mp hit
    split at listed <;> try contradiction
    have eq := Task.Phase.syscall.inj ((Cleanup.phase_of_pending ref).symm.trans (Cleanup.phase_of_pending call))
    exact effectReader eff (by rw [eq]; assumption) (fun num => avoid ref (BitVec.eq_of_toNat_eq num)) old


theorem readerAtEnd {H : List Edge} {s w k fork tid pipes}
    (inv : Invariant installed H s w)
    (sources : ∀ {n e}, H[n]? = some e → SourceFacts (H.take n) e.before)
    (first : H[k]? = some fork)
    (birth : Extra.ChildTrack.Birth (H.take k) fork tid pipes)
    (live : ∀ {n e}, k < n → H[n]? = some e → outstandingChild (H.take n) = some tid ∧
      ∃ t, e.before.external.task? tid = some t) :
    Reader (pid1FdLedger H 4) pipes.output := by
  have agree : SourceAgreement := fun inv src => Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine
  obtain ⟨_,before⟩ := inv.prefix k fork first
  have step := Cleanup.reached_member_step inv.reached (List.mem_of_getElem? first)
  have initial := SinkFork.birthReader before (sources first) birth step
  have walk (n : Nat) (lo : k ≤ n) (hi : n ≤ H.length) :
      Reader (pid1FdLedger (H.take n) 4) pipes.output := by
    induction n with
    | zero =>
      have z : k = 0 := by omega
      simpa [Reader,z] using initial
    | succ n ih =>
      by_cases eq : k = n + 1
      · simpa [Reader,eq] using initial
      have bound : n < H.length := by omega
      let e := H[n]
      have pos : H[n]? = some e := List.getElem?_eq_getElem bound
      obtain ⟨_,prev⟩ := inv.prefix n e pos
      have source := sources pos
      have take : H.take (n+1) = H.take n ++ [e] := by rw [List.take_add_one,pos]; rfl
      rw [take]
      apply held_step_of_agreement agree prev source (Cleanup.reached_member_step inv.reached (List.mem_of_getElem? pos)) _ (ih (by omega) (by omega))
      intro call nr
      by_cases atBirth : n = k
      · subst n
        obtain rfl := Option.some.inj (pos.symm.trans first)
        obtain ⟨forkCall,_,number,_⟩ := birth.2.2.2.1
        have same := Task.Phase.syscall.inj ((Cleanup.phase_of_pending forkCall).symm.trans (Cleanup.phase_of_pending call))
        rw [same,nr] at number
        contradiction
      · obtain ⟨out,t,found⟩ := live (by omega) pos
        have member := SinkCloses.liveCloseFd prev source out found call nr
        intro four
        rw [four] at member
        exact (by decide : ¬ (4 : Nat) ∈ [2,5,7]) member
  have bound := (List.getElem?_eq_some_iff.mp first).1
  simpa using walk H.length (by omega) (by omega)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkCarry
