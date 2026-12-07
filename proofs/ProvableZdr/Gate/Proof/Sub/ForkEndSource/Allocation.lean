import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkAllocation
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkStatusPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Pid1Prov Pid1FdSources Pid1OpenSites

/-- Read a successful pipe2 backwards through its monitor record. The appended ID
is the same fresh pipe as the one in both physical open-file descriptions. -/
def RecordedPipePush (pre : List Edge) (e : Edge) : Prop :=
  ∀ ⦃keys i q⦄, (monAt installed (pre ++ [e])).session.phase = .starting keys i →
    (monAt installed (pre ++ [e])).attempts[i]? = some q →
    ∃ old, (monAt installed pre).session.phase = .starting keys i ∧
      (monAt installed pre).attempts[i]? = some old ∧
      q.pipes = old.pipes.push e.before.external.freshPipe

theorem allocation_at_success {h s w pre e tail answers} (which : Launch.Pipe2Which)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ e :: tail)
    (reply : e.decision = .reply answers)
    (pending : Launch.PendingPipe2 which.fildes which.retPC e.before) (ok : e.after.regValue .rax = 0) :
    RecordedPipePush pre e ∧ ∃ rd wr, ForkPairReply e.before e.after which.fildes.toNat rd wr := by
  obtain ⟨_,prior⟩ := inv_at inv cut
  have earlier := src_at src cut
  obtain ⟨_,after,next⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have step := step_at inv cut
  rcases e with ⟨t,d,u,es⟩
  change d = .reply answers at reply
  subst d
  let e : Edge := ⟨t,.reply answers,u,es⟩
  obtain ⟨_,_,_,_,_,_,_,_,keys,i,q,ph,rec,small,ph',result⟩ :=
    Launch.pipe2_reply_step prior earlier.machine after next.machine which.fildes_cases pending step
  have good := result.resolve_left (fun neg => Bool.noConfusion ((congrArg BitVec.msb ok).symm.trans neg.1))
  obtain ⟨_,id,q',rec',pushed,_⟩ := good
  obtain ⟨q2,rec2,change⟩ := Pid1OpenSites.Marker.active_pipes (e := e) prior after ph rec
  cases Option.some.inj (rec2.symm.trans rec')
  rcases change with same | ⟨_,c,id',seen,tid,nr,created,pushed'⟩
  · have impossible := congrArg Array.size (same.symm.trans pushed)
    simp at impossible
  · have active := (Launch.monAt_starting_invariants prior.endpoint.monitor ph).2.1
    have alloc : PipeAllocationAt pre e i q.pipes.size q id' :=
      ⟨q,c,active,rec,rfl,rfl,fun _ _ => rfl,seen,tid,nr,created,_,rec',pushed'⟩
    have fresh := (allocation_pipe inv src cut alloc).1
    constructor
    · intro ks j row phase found
      obtain ⟨rfl,rfl⟩ := Spec.Gate.Phase.starting.inj (ph'.symm.trans phase)
      cases Option.some.inj (found.symm.trans rec')
      exact ⟨q,ph,rec,fresh ▸ pushed'⟩
    · obtain ⟨call,found,num,buf,flags,_⟩ := pending.call
      obtain ⟨rd,wr,pair⟩ := forkPair_at_reply prior earlier.machine next.machine.fds.1 found num
        (buf ▸ which.fildes_cases) (by rw [flags]; decide) step ok
      exact ⟨rd,wr,buf ▸ pair⟩

/-- Occupancy through the older pair's writer forces the next free reader above it. -/
theorem pair_ordered {g h s t w v left right addr addr' rd wr rd' wr'}
    (prior : Invariant installed g s w) (src : SourceFacts g s)
    (later : Invariant installed h t v) (facts : SourceFacts h t)
    (one : ForkPairReply left s addr rd wr) (two : ForkPairReply t right addr' rd' wr')
    (same : pid1FdLedger h = pid1FdLedger g) : wr < rd' := by
  obtain ⟨_,_,_,found,pair⟩ := one.tables
  obtain ⟨_,taskAt,table⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,_,parent,_,alloc⟩ := two.tables
  obtain ⟨_,taskBefore,tableBefore⟩ := Option.bind_eq_some_iff.mp parent
  obtain ⟨_,_,read,_⟩ := alloc.choice
  have free := ledgerNone_of_unoccupied (Pid1Table.ledgerAgrees_of_history later facts.prefixMachine)
    taskBefore tableBefore (lowestFree_spec read).1
  rw [same] at free
  exact Nat.lt_of_not_ge fun le => ledgerSome_of_occupied (Pid1Table.ledgerAgrees_of_history prior src.prefixMachine)
    taskAt table (pair.occupiedThrough _ le) free

end ProvableZdr.Gate.Proof.Sub.ChildSetup
