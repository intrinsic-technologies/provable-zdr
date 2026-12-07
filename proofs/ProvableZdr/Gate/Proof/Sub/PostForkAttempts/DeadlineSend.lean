import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.PrefixEntry
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillKernel
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeLeaf

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser Pid1OpenSites.Launch Contracts.Attempt

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive

private theorem liveKill {h w z i q tid} (inv : Invariant installed h z.before w)
    (active : Active h i q) (child : q.child = some tid)
    (step : Engine.step P z.before z.decision = .next z.after z.events)
    (kill : KillCall tid z = true) (live : Alive tid z.before = true) :
    z.actor = some pid1 ∧ ∃ p, z.after.external.process? tid.toProcessId = some p ∧
      p.groupExit = some (.killed Signal.SIGKILL false) := by
  obtain ⟨s,d,u,es⟩ := z
  obtain ⟨c,seen,who,nr,_⟩ := killCall_call kill
  have actor := (Contracts.Reply.call_actor seen).trans (congrArg some who)
  refine ⟨actor,?_⟩
  cases d with
  | reply a => exact (Extra.EngineReplay.liveParentKillCommit inv inv.sourceFacts step seen who nr active.1 active.2 child live).2
  | resume t a =>
    have none_ := KfSigkill.killCall_resume (s := s) (u := u) (owner := t) (answers := a) (es := es) tid
      (KfSigkill.noBlockedKill_of_stop inv.sourceFacts.extra.stop inv.machineInv.pid1Ctx)
    rw [none_] at kill; contradiction
  | _ => cases seen

/-- The first excluded edge is PID 1's successful live kill. Its group-exit
commit is visible on that very edge and freezes the cut for every later prefix. -/
theorem deadlineSend {h w e i q c n id bs run r prior fork suffix f cut}
    (input : OutputInput h w e i q c n id bs) (proj : childProjection (history h) q = some run)
    (old : AttemptDrain (history h) q run r)
    (split : attemptEdges (history h) q = prior ++ fork :: suffix) (seen : fork.call = some f)
    (pid : f.tid = pid1) (nr : f.nr = 57) (res : f.result = some (Int.ofNat run.tid.val))
    (bounded : deadlinePrefix run.tid suffix = some cut) :
    ∃ send tail, suffix = cut ++ send :: tail ∧ send.actor = some pid1 ∧
      ∀ more, deadlinePrefix run.tid ((prior ++ [fork]) ++ (cut ++ send :: more)) =
        some ((prior ++ [fork]) ++ cut) := by
  let before := beforeKill run.tid suffix
  let later := suffix.drop before.length
  have whole : suffix = before ++ later := by
    have eq := List.prefix_iff_eq_take.mp (List.takeWhile_prefix (fun x => !KillCall run.tid x) (l := suffix))
    change before = suffix.take before.length at eq
    exact (by simpa only [←eq] using (List.take_append_drop before.length suffix).symm)
  have hit := bounded
  rw [deadlinePrefix_split,Option.map_eq_some_iff] at hit
  obtain ⟨piece,atCut,_⟩ := hit
  change cutRest run.tid later = some piece at atCut
  cases shape : later with
  | nil => exact (cutRest_some_ne (Option.isSome_of_eq_some atCut) shape).elim
  | cons send tail =>
    have atHead : later.head? = some send := by rw [shape]; rfl
    have kill : KillCall run.tid send = true := by simpa using drop_takeWhile_head atHead
    have live : Alive run.tid send.before = true := by
      cases test : Alive run.tid send.before with
      | true => rfl
      | false => simp [cutRest,shape,test,guard,failure,Alternative.failure] at atCut
    have part : suffix = before ++ send :: tail := whole.trans (congrArg (before ++ ·) shape)
    obtain ⟨_,window⟩ := readForkWindow input proj old split seen pid nr res
    obtain ⟨cutH,qz,az,owned,_⟩ := window before send tail part
    obtain ⟨_,_,invS,_⟩ := cutInv input.invariant cutH
    have step := (CallSetup.last_segment (e := send) (cutH ▸ input.invariant.reached)).1
    obtain ⟨actor,p,found,group⟩ := liveKill invS az owned step kill live
    have quiet (x) (mem : x ∈ before) : FrameProofs.gateSentKill run.tid x = false := by
      have test := (List.all_eq_true.mp (List.all_takeWhile (l := suffix) (p := fun x => !KillCall run.tid x))) x mem
      change KillCall run.tid x = false
      simpa using test
    have cutHere (more : List Edge) : deadlinePrefix run.tid (before ++ send :: more) = some before :=
      KfSigkill.kill_cut_delivered quiet kill live found group
    have same := Option.some.inj (bounded.symm.trans (part ▸ cutHere tail))
    rw [same]
    refine ⟨send,tail,part,actor,?_⟩
    intro more
    have noKill (x) (mem : x ∈ prior ++ [fork]) : KillCall run.tid x = false := by
      have lo := ((input.invariant.endpoint.refined.attempts.processes i q input.cs.active.2).child _ (projectionTid proj)).1
      have mq k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant input.invariant k (Nat.le_of_lt lt)
      obtain ⟨_,never,_⟩ := Proof.Launch.attempt_fork_window installed (history h)
        input.invariant.endpoint.monitor mq input.cs.active.2 split seen pid nr res (by omega)
      cases kx : KillCall run.tid x with
      | false => rfl
      | true =>
        obtain ⟨cx,call,parent,num,_⟩ := killCall_call kx
        rcases List.mem_append.mp mem with early | last
        · exact (never _ early _ call parent num).elim
        · cases List.mem_singleton.mp last; cases Option.some.inj (seen.symm.trans call); omega
    rw [(privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ProjectionQueue
        ProvableZdr.Gate.Proof.Sub.PostForkAttempts.quietPrefix) noKill,cutHere]
    rfl

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
