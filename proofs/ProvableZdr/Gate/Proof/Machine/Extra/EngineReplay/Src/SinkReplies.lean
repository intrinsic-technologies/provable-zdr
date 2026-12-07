import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReader

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.Pid1FdSources Sub.KfFields Sub.CatalogFrames

private theorem liveParentNumber {h s w tid t} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (out : outstandingChild h = some tid) (found : s.external.task? tid = some t)
    (call : KernelData.PendingSyscall s.external pid1) :
    (Engine.syscallNumber call.entry.context).toNat ∈ [3,61,62,230] := by
  obtain ⟨row,phase,_⟩ := Contracts.Attempt.ref_task call
  obtain ⟨pc,ret,regs,_⟩ := src.machine.pid1Ctx.pending row phase
  obtain ⟨p,list,lo,hi,_⟩ := Sub.ChildReadEnds.ForkSlot.region inv src out found _ (here_pending call)
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP = pc := by
    change call.entry.returnPoint.rip - 2 = pc
    rw [ret]; exact BitVec.add_sub_cancel _ _
  rw [ip] at lo hi
  have rows : ∀ p ∈ Sub.ChildReadEnds.forkWaitSpans, ∀ r ∈ Coverage.syscallRows,
      p.lo ≤ r.1 → r.1 ≤ p.hi → r.2 ∈ [3,61,62,230] := by decide
  exact rows p list _ regs.row lo hi

private theorem tables {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (number : nr = 61 ∨ nr = 230) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.kernel.pipes = k.pipes := by
  cases which : catalog.lookup nr with
  | none => unfold Syscalls.execute at ran; rw [which] at ran; cases ran
  | some handler =>
    apply (SinkDispatch.dispatch (R := fun m => m.pipes = k.pipes) (post := fun _ => True)
      which _ (fun h same _ => same.trans h) ran).1
    intro last outcome body
    refine ⟨catalog_pipes nr handler which ?_ raw body ?_,trivial⟩
    all_goals rcases number with rfl | rfl <;> decide

theorem sinkAfterParentReply {h s w u es answers tid t sink}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (found : s.external.task? tid = some t)
    (current : s.external.current = some pid1) (step : Engine.step P s (.reply answers) = .next u es)
    (old : (s.external.pipe? sink).isSome = true)
    (reads : ∃ n f, descriptorFile? u pid1 n = some f ∧ f.target = .pipe sink ∧ f.Readable) :
    (u.external.pipe? sink).isSome = true := by
  cases KernelFrame.reply src.machine step with
  | @syscall id call r pending ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    obtain rfl := Option.some.inj (call.selected.symm.trans current)
    have list := liveParentNumber inv src out found call
    simp only [List.mem_cons,List.not_mem_nil,or_false] at list
    rcases list with close | wait | kill | sleep
    · have nr : Engine.syscallNumber call.entry.context = 3 := BitVec.eq_of_toNat_eq close
      exact SinkHeld.present_of_reads (KernelStop.close_reply_step src.extra.stop src.machine
        src.extra.prefixRest.noStarting call (nr ▸ ran) done_).files reads
    · have eq : u.external.pipes = s.external.pipes := (congrArg KernelData.pipes stored.fields).trans (tables (.inl (BitVec.eq_of_toNat_eq wait)) ran)
      simpa only [KernelData.pipe?,eq] using old
    · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
      exact SinkHeld.present_of_reads (KernelStop.kill_reply_step inv src.extra.stop src.machine
        src.extra.prefixRest.noStarting call nr (nr ▸ ran) done_).files reads
    · have eq : u.external.pipes = s.external.pipes := (congrArg KernelData.pipes stored.fields).trans (tables (.inr (BitVec.eq_of_toNat_eq sleep)) ran)
      simpa only [KernelData.pipe?,eq] using old
  | exit _ cur found phase | start cur found phase =>
    obtain rfl := Option.some.inj (cur.symm.trans current)
    have good := (src.machine.pid1.settled _ found).phase
    rw [phase] at good
    exact good.elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
