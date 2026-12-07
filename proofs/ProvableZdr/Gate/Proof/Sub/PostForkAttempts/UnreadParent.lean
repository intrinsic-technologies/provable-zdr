import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Description
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.UniqueReader
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadObserved
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkTurn

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1OpenSites.Launch

/-- Across an archived parent turn, any transfer from the held output reader
is counted by the drain. All remaining parent turns preserve its queue. -/
theorem parentNoSinkRead {pre z w v i q tid sink fd r}
    (inv : Invariant installed pre z.before w) (after : Invariant installed (pre ++ [z]) z.after v)
    (step : Engine.step P z.before z.decision = .next z.after z.events)
    (active : Active pre i q) (child : q.child = some tid)
    (reader : PipeSlot z.before fd r sink 0) (present : (z.after.external.pipe? sink).isSome = true)
    (actor : z.actor = some pid1) (no : sinkRead? r sink z = none) :
    Llama2c.pipeBytes z.after sink = Llama2c.pipeBytes z.before sink := by
  have facts := after.edges _ (List.mem_append_right _ (List.mem_singleton_self _))
  have allowed (c) (seen : z.call = some c) : c.nr ∈ KfFields.SinkReply.pid1Numbers := by
    have who := KfFields.SinkReply.call_tid actor seen
    have p := (facts.permitted c seen).1
    rw [if_pos who] at p
    exact p
  rcases KfFields.SinkReply.pid1_turn KfFields.SinkTurn.rows_keep KfFields.SinkTurn.resume_keep
      inv.machineInv inv.sourceFacts.extra.stop sink actor allowed step with kept | ⟨c,f,id,call,file,target,which⟩
  · exact kept.bytes_of_present present
  · have who := KfFields.SinkReply.call_tid actor call
    rcases which with one | ⟨nr,n,res,nonneg⟩
    · exact (KfFields.SinkMonitor.no_pipe_write after.endpoint.monitor active.1 active.2 child call who one file target).elim
    have valid := after.endpoint.monitor
    rw [KfFields.SinkMonitor.monAt_append] at valid
    obtain ⟨waited,cap,bs,bytes⟩ := paidPipeRead active.1 active.2 call who nr file target res nonneg valid
    have input : ScalarInput pre w z i q c n id bs :=
      ⟨inv,step,⟨call,who,active⟩,nr,res,⟨⟨f,file,target⟩,nonneg,waited,cap,bytes⟩⟩
    by_cases same : sink = id
    · subst id
      obtain ⟨other,k,slot,key,access⟩ := scalarReadSource input file target
      have zero := (slotModes inv slot).resolve_right (fun one => by
        have readable : (Llama2c.pipeFile sink 1).Readable := ChildReadEnds.readable_of_status one.symm access
        exact (by decide : ¬ (Llama2c.pipeFile 0 1).Readable) readable)
      cases uniqueReaderNumber inv (zero ▸ slot) reader
      cases Option.some.inj (slot.key.symm.trans reader.key)
      have eqTarget : (f.target == .pipe sink) = true := by rw [target]; change (sink == sink) = true; simp
      have nonzero : c.args.arg3 ≠ 0#64 := cap
      have counted : sinkRead? r sink z = some bs := by
        simpa [sinkRead?,call,who,nr,nonzero,key,file,eqTarget,access,guard] using bytes
      simp [counted] at no
    · simp only [Llama2c.pipeBytes,(scalarReadEffect input).others sink same]

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
