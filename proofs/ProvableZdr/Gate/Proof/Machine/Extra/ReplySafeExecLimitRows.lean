import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitWalkStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.ChildExec Sub.SealSite.ChildGate Sub.KfFields.ExecLimits

private theorem noEarlierExec {tid xs ks} (seen : ImageHistory.Seen tid xs ks) :
    ∀ e ∈ xs, ∀ c, e.call = some c → c.tid = tid → c.nr ≠ 59 := by
  induction seen with
  | nil => simp
  | quiet _ absent ih =>
    intro e mem c eq who nr
    rcases List.mem_append.mp mem with old | last
    · exact ih e old c eq who nr
    · obtain rfl := List.mem_singleton.mp last
      exact absent c eq who (by simp [nr])
  | @mark xs ks last k _ hit ih =>
    intro e mem c eq who nr
    rcases List.mem_append.mp mem with old | atLast
    · exact ih e old c eq who nr
    · obtain rfl := List.mem_singleton.mp atLast
      cases k with
      | gid | uid =>
        obtain ⟨_,raw,_,row⟩ := hit
        cases Option.some.inj (eq.symm.trans row)
        cases nr
      | limit resource =>
        obtain ⟨⟨_,row⟩,_⟩ := hit
        cases Option.some.inj (eq.symm.trans row)
        cases nr

/-- The current process at the saved exec has the five measured replacements
of its inherited table. The proof only reads the setup history before the call. -/
theorem limitsAt {h s w tid answers proc} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59) (current : s.external.currentProcess? = some proc) :
    ∃ seed, proc.limits = Llama2c.limits seed := by
  obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := setupAt inv src call turn nr
  have seen := ImageHistory.seen_at_exec inv src forkSpill forkEngine call nr cut birth live walk
  have rows : SiteRows tid (tail.filter (isSetter tid)) siteValues := seen.limitRows
  have outer {e} (mem : e ∈ tail) : e ∈ h := cut ▸ List.mem_append_right pre (List.mem_cons_of_mem _ mem)
  have supported (e : Edge) (mem : e ∈ tail) := (src.prefixMachine e (outer mem))
  have steps := walk_effects rows (fun e mem => by
    obtain ⟨i,placed⟩ := List.getElem?_of_mem (outer mem)
    obtain ⟨w,prior⟩ := inv.prefix i e placed
    exact ⟨_,w,prior,supported e mem,reached_edge_step inv.reached (outer mem)⟩) (fun e mem c n observed who number _ => by
    obtain ⟨past,rest,slice⟩ := List.append_of_mem mem
    have full : h = ((pre ++ [f]) ++ past) ++ e :: rest := by simp [cut,slice,List.append_assoc]
    obtain ⟨⟨_,prior⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src full
    have atE := live past.length (by rw [slice]; simp)
    rw [slice,List.take_left] at atE
    exact Sub.ExecIsolation.OutsideFrame.no_fork prior facts atE observed who number) (fun e mem => by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨ans,reply⟩ := Quiet.executed_reply hit
    obtain ⟨before,d,after,es⟩ := e
    change d = .reply ans at reply
    subst d
    obtain ⟨pending,atCall,number,_⟩ := pending_at_exec (supported _ mem) hit
    obtain ⟨c,observed,who,num⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.LimitWalkStep
      ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits.reply_seen) (u := after) (answers := ans) (es := es) pending atCall
    exact noEarlierExec seen _ mem c observed who (num.trans (by rw [number]; rfl)))
  obtain ⟨active,found,_⟩ := pendingSyscall_lookup call
  have row : s.external.process? tid.toProcessId = some proc := by
    simpa only [KernelData.currentProcess?,KernelData.currentTask?,active,Option.bind_some,found,
      src.machine.procs.choose_spec.leaders tid call.task found] using current
  let seed := ((f.after.external.process? tid.toProcessId).map Process.limits).getD {}
  refine ⟨seed,?_⟩
  have result := walk_limits (seed := seed) walk (fun p start => by simp [seed,start]) steps proc row
  rwa [five_of_rows rows,fold_deployed] at result

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
