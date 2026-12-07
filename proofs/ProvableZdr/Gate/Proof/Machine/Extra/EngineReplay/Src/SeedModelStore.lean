import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelWrites
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelHistory
import ProvableZdr.Gate.Proof.Files.GoodCreatePresent
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
import ProvableZdr.Gate.Proof.Machine.Extra.BlockedOperands

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Files Contracts.Reply

/-- Copy of Files.good_create_empty. The reached edge itself supplies the blocked
operand and the creating open's PID 1 facts. -/
private theorem createEmpty {h e w} (inv : Invariant installed h e.before w) (facts : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (only : OnlyModelFile e)
    (good : GoodCreate e) : FileData e.after 7 [] := by
  obtain ⟨c,n,call,pid,nr,result,nonneg,_,flags,_⟩ := good
  obtain ⟨s,d,u,es⟩ := e
  cases d
  case reply =>
    obtain ⟨fs,parent,name,md,after⟩ := good_create_effect inv.endpoint.pid1Process inv.endpoint.pid1Quiet
      step call pid nr flags result nonneg only
    refine ⟨{}, ?_, fun i lt => absurd lt (Nat.not_lt_zero i), rfl⟩
    rw [after]
    change (fs.contents.insert 7 (.known 0 {})).get? 7 = _
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
    rfl
  case resume =>
    obtain ⟨who,task,entry,wait,found,phase,number,_⟩ := Contracts.Attempt.call_resume rfl call
    have same := who.symm.trans pid
    subst same
    exact absurd (number ▸ nr) (facts.extra.stop.pid1_open_not_blocked found phase)
  all_goals simp [Edge.call] at call

/-- Copy of Files.stored_step with the archived source facts for this edge. -/
private theorem storeStep {h e w} (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (only : OnlyModelFile e)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (before : Tracked (cls (monAt installed h).session.phase) → FileData e.before 7 (stored (monAt installed h)))
    (tracked : Tracked (cls (monAt installed (h ++ [e])).session.phase)) :
    FileData e.after 7 (stored (monAt installed (h ++ [e]))) := by
  rcases stored_snoc h e valid tracked with ⟨was,same,quiet⟩ | ⟨good,empty⟩ |
      ⟨was,c,f,k,bytes,call,pid,nr,file,target,result,positive,offset,buffer,grown⟩
  · rw [same]
    have held := before was
    refine checkpoint_data_after ?_ held
    rcases only.1 with unchanged | ⟨c,call,pid,shape⟩
    · exact unchanged
    · rcases shape with ⟨nr,flags,path⟩ | ⟨nr,f,file,target⟩
      · apply ModelOpen.open_quiet_of_machine src.machine src.extra.stop step call pid nr
        rcases List.mem_cons.mp flags with create | rest
        · obtain ⟨pages,present,_⟩ := held
          exact .inl ⟨BitVec.eq_of_toNat_eq (show c.args.arg2.toNat = (0x800c1 : BitVec 64).toNat from create),
            by rw [present]; rfl⟩
        · have trunc : c.args.arg2.toNat = 0x80201 := List.mem_singleton.mp rest
          exact .inr ((quiet c call pid).1 nr
            (BitVec.eq_of_toNat_eq (show c.args.arg2.toNat = (0x80201 : BitVec 64).toNat from trunc)))
      · exact ModelWrite.write_quiet_of_machine src.machine step call pid nr file target ((quiet c call pid).2 nr f file target)
  · rw [empty]
    exact createEmpty inv src step only good
  · rw [grown]
    exact ModelWrite.append_of_machine src.machine inv.endpoint.refined.machine.images.taskSpace step
      call pid nr file target result positive (before was) offset buffer

theorem storedAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (tracked : Tracked (cls (monAt installed h).session.phase)) : FileData s 7 (stored (monAt installed h)) := by
  have reached := inv.reached
  induction reached generalizing w with
  | boot => exact (show False from tracked).elim
  | @snoc pre k d u es _ step ih =>
    let e : Edge := ⟨k,d,u,es⟩
    obtain ⟨⟨v,old⟩,before⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src (e := e) (tail := []) rfl
    exact storeStep old before step (inv.edges e (by simp [e])).files inv.endpoint.monitor (ih old before) tracked

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
