import ProvableZdr.Gate.Proof.Sub.ChildExec.ForkReader

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.Pid1OpenSites Sub.Pid1OpenSites.Launch Extra.ChildTrack

private def ReaderSlot (h : List Edge) (n : Nat) (pipe : PipeId) : Prop :=
  ∃ g, pid1FdLedger h n = some g ∧ g.target = .pipe pipe ∧ g.Readable

private theorem keep_reader (frame : Pid1FdsFrame) {h w tid child n pipe} {e : Edge}
    (inv : Invariant installed h e.before w) (tracked : outstandingChild h = some tid)
    (found : e.before.external.task? tid = some child)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (apart : n ∉ [2,5,7]) (held : ReaderSlot h n pipe) : ReaderSlot (h ++ [e]) n pipe := by
  cases completed : fdReply e with
  | none =>
    unfold ReaderSlot
    rwa [pid1FdLedger_snoc_other completed]
  | some c =>
    obtain ⟨nr,args⟩ := c
    obtain ⟨s,d,u,es⟩ := e
    obtain ⟨answers,call,rfl,_,pending,num,_,fdNumber⟩ := Sub.ExecIsolation.fdReply_reply completed
    obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    have src := inv.sourceFacts
    obtain ⟨site,header⟩ := Sub.ChildReadEnds.liveChild_header Sub.ChildReadEnds.ForkSlot.cleanupNonzeroBranch inv src tracked found
    have saved : SavedCall h s call.task call.entry nr := ⟨site,row,.inl phase,num⟩
    have allowed := Sub.ChildAssembly.postForkNumbers_wired inv saved (fun prepare => by
      rw [Prepare,header] at prepare; contradiction)
    have nr3 : nr = 3 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at fdNumber allowed
      omega
    have closed := closeNumberWhileLive frame inv tracked found (nr3 ▸ saved)
    have raw : Engine.syscallNumber call.entry.context = 3 := BitVec.eq_of_toNat_eq (num.trans nr3)
    have agrees := ledgerAt inv src.prefixMachine frame
    obtain ⟨_,_,_,_,outcome⟩ := ledger_close inv src.machine step pending raw agrees
    obtain ⟨g,slot,target,readable⟩ := held
    rcases outcome with ⟨_,_,all⟩ | ⟨_,_,_,others⟩
    · exact Sub.ExecIsolation.slot_reads (all n) slot target readable
    · exact Sub.ExecIsolation.slot_reads (others n (fun same => apart (same ▸ closed))) slot target readable

private theorem reader_walk {n pipe} (tail : List Edge) (base : List Edge)
    (anchor : ReaderSlot base n pipe)
    (keep : ∀ past e rest, tail = past ++ e :: rest →
      ReaderSlot (base ++ past) n pipe → ReaderSlot ((base ++ past) ++ [e]) n pipe) :
    ReaderSlot (base ++ tail) n pipe := by
  induction tail generalizing base with
  | nil => simpa using anchor
  | cons e rest ih =>
    have first := keep [] e rest rfl (by simpa using anchor)
    have after_ := ih (base ++ [e]) (by simpa using first) (by
      intro past z suffix cut held
      have kept := keep (e :: past) z suffix (by simp [cut]) (by simpa using held)
      simpa using kept)
    simpa using after_

/-- A protected readable descriptor survives every edge while the same child
remains outstanding and resumable. -/
theorem readerWhileLive (frame : Pid1FdsFrame) {h s w pre fork tail tid pipe}
    (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail)
    (current : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid)
    (live : ∀ past e rest, tail = past ++ e :: rest → ∃ r, Extra.taskResume? e.before tid = some r)
    (anchor : ∃ n, n ∉ [2,5,7] ∧ ∃ g, pid1FdLedger (pre ++ [fork]) n = some g ∧
      g.target = .pipe pipe ∧ g.Readable) : Pipes.Pid1Reads s pipe := by
  obtain ⟨n,apart,held⟩ := anchor
  have after_ := reader_walk tail (pre ++ [fork]) (n := n) (pipe := pipe) held (by
    intro past e rest cut prior
    obtain ⟨v,before_⟩ := Sub.ExecIsolation.at_cuts inv split past e rest cut
    have full : h = ((pre ++ [fork]) ++ past) ++ e :: rest := by simp [split,cut,List.append_assoc]
    have step := (CallSetup.last_segment (full ▸ inv.reached)).1
    have tracked := current past.length (by rw [cut]; simp)
    rw [cut,List.take_left] at tracked
    obtain ⟨r,resumed⟩ := live past e rest cut
    cases found : e.before.external.task? tid with
    | none => simp [Extra.taskResume?,found] at resumed
    | some child => exact keep_reader frame before_ tracked found step apart prior)
  have whole : (pre ++ [fork]) ++ tail = h := by simp [split]
  rw [whole] at after_
  exact Sub.ExecIsolation.reads_of_ledger (ledgerAt inv inv.sourceFacts.prefixMachine frame) ⟨n,after_⟩

/-- The same output reader stays in the parent's table from the fork through every
live setup edge. Each completed descriptor call during this interval closes a different slot. -/
theorem pid1ReadsSink_of_frame (frame : Pid1FdsFrame) (atFork : Sub.ExecIsolation.Pid1ReadsAtFork) :
    Pipes.Pid1ReadsSink := by
  intro h s w pre fork tail tid p j inv split birth current live _
  exact readerWhileLive frame inv split current live (forkReader frame atFork inv split birth)

end ProvableZdr.Gate.Proof.Sub.ChildExec
