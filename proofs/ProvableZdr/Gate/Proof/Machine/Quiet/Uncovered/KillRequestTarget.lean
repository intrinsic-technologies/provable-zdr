import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSleepCleanup
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSleepError
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillResultBranch
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ParentNoCall

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Sub.Pid1FdSources Sub.MTruncate CallSetup

private theorem cleanup_tail {h s w base post} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = base ++ post) (first : NeedsCleanup (monAt installed base)) (none_ : OnlyCalls [] post) :
    NeedsCleanup (monAt installed h) := by
  induction post generalizing base with
  | nil => simpa [split] using first
  | cons e tail ih =>
    have peer : ∀ c, e.call = some c → c.tid ≠ pid1 :=
      fun c hit pid => List.not_mem_nil (none_ _ List.mem_cons_self c hit pid)
    have silent : e.events.filterMap installed.vsock.output = [] := by
      by_cases parent : e.actor = some pid1
      · obtain ⟨b,d,u,es⟩ := e
        change actor b d = some pid1 at parent
        have net : NetworkDecision d = false := by cases d <;> first | rfl | contradiction
        have noCall : (Edge.mk b d u es).call = none := by
          cases seen : (Edge.mk b d u es).call with
          | none => rfl
          | some c => exact (peer c seen (Option.some.inj ((call_actor seen).symm.trans parent))).elim
        exact (Sub.ExecIsolation.parent_noCall_noEmission (h := base) (src_at src split).machine net
          (fun _ a => Option.some.inj (a.symm.trans parent)) (step_at inv split) noCall).1
      · exact Cleanup.archived_peer_no_output inv (by simp [split]) parent
    obtain ⟨_,act,rows⟩ := monAt_peer_frame (g := base) peer silent
    obtain ⟨i,q,active,atq,flag⟩ := first
    exact ih (base := base ++ [e]) (by simp [split]) ⟨i,q,act.trans active,by rw [rows]; exact atq,flag⟩
      (fun y mem => none_ _ (List.mem_cons_of_mem _ mem))

private theorem extend {h pre tail word numbers tid} (r : ForkResultAt pre word numbers)
    (live : Live pre tid) (noFork : 57 ∉ numbers) (noWait : 61 ∉ numbers)
    (split : h = pre ++ tail) (quiet : OnlyCalls [] tail) : ForkResultAt h (tidV tid) numbers := by
  have same : (⟨word.toInt.toNat⟩ : Tid) = tid := Option.some.inj ((r.tracked noFork noWait).symm.trans live.1)
  have repr : word.toInt.toNat = word.toNat := by
    have pos := r.positive
    have eq := BitVec.toInt_eq_toNat_cond word
    have lt := word.isLt
    split at eq <;> omega
  have argv : word = tidV tid := by rw [← same]; simp [tidV,repr]
  rw [← argv]
  obtain ⟨p,e,body,c,from_,hit,pid,nr,res,keep⟩ := r.origin
  refine ⟨r.positive,p,e,body ++ tail,c,by simp [split,from_],hit,pid,nr,res,?_⟩
  intro y mem d seen who
  rcases List.mem_append.mp mem with early | late
  · exact keep y early d seen who
  · exact (List.not_mem_nil (quiet y late d seen who)).elim

/-- First arrival at the request cleanup CALL. The failed absolute sleep marked this
attempt for cleanup. All earlier parent closes and the deadline kill have other successors. -/
theorem request_target {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400417) : ActiveKillTarget installed h s (s.regValue .r14) := by
  obtain ⟨pre,x,post,v,i,tid,split,before,sel,dec,member,lands,quiet,live,word⟩ :=
    request_error_origin inv src on pc
  have sf := src_at src split
  have run := step_at inv split
  rw [dec] at run
  simp only [liveErrors,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with p | p | p | sleep | second
  · exact (PipeClose.first.no_error before sf sel p run lands).elim
  · exact (PipeClose.second.no_error before sf sel p run lands).elim
  · exact (PipeClose.third.no_error before sf sel p run lands).elim
  · have fork := arm_origin before sf sel (by rw [sleep]; decide) (by rw [sleep]; decide)
    rw [word]
    apply (extend fork live (by decide) (by decide) split quiet).target inv src (by decide) (by decide) (by decide)
    intro j row active get
    left
    obtain ⟨g,e,rest,c,n,cut,call,pid,nr,abs,res,neg,intr,tail⟩ := failed_sleep before sf sel sleep run lands
    obtain ⟨_,prior⟩ := inv_at before cut
    have eq : pre = (g ++ [e]) ++ rest := by simp [cut]
    have kept := ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCollectTarget
      ProvableZdr.Gate.Proof.QuietRest.ParentKill.quiet_suffix) (g ++ [e]) rest tail).2
    rw [← eq,outstandingChild_snoc] at kept
    have unchanged := childAfter_quiet (e := e) (fun c' other _ => by
      cases Option.some.inj (other.symm.trans call)
      rw [nr]; decide) (outstandingChild g)
    rw [unchanged] at kept
    have whole : h = (g ++ [e]) ++ (rest ++ x :: post) := by simp [split,cut]
    have good := Sub.MTruncate.monAt_valid_take inv.endpoint.monitor (g ++ [e]).length
    rw [whole,List.take_left] at good
    have marked := cleanup_after_sleep prior (src_at sf cut) (step_at before cut) call pid nr abs res neg intr
      (kept.symm.trans live.1) good
    obtain ⟨j',q',choice,found,flag⟩ := cleanup_tail inv src whole marked (by
      intro y mem
      exact (List.mem_append.mp mem).elim (tail y) (quiet y))
    cases Option.some.inj (active.symm.trans choice)
    cases Option.some.inj (get.symm.trans found)
    exact flag
  · exact (no_second_kill before sf sel second run lands).elim

/-- Both kill guards after any PID-1 instruction with a selected successor. -/
theorem ctx {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) (inst : parentInstruction ⟨s,d,u,es⟩ ≠ none)
    (on : Control.selected u) : KillCtx (h ++ [⟨s,d,u,es⟩]) u (ThreadContext.capture u) := by
  apply ctx_of_moves inv src target step inst on
  intro lane sel pc
  cases lane with
  | request => exact request_target inv src sel pc
  | cleanup => exact (outside_load .cleanup (.inl rfl) inv src sel pc).elim
  | collect => exact collect_target inv src sel pc
  | failure => exact (outside_load .failure (.inr rfl) inv src sel pc).elim

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
