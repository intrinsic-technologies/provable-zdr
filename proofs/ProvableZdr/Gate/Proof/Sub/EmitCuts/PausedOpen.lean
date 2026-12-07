import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryRequest

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs Cleanup

private theorem observe_paused_open {m : Model} {a : Monitor} {e : Edge}
    {args : Syscalls.RawArguments} {n : Int} (phase : a.session.phase = .paused)
    (attempt : a.truncateAttempted = true) (one : a.retryRemaining = 1000000000)
    (silent : e.events.filterMap m.vsock.output = []) (log : m.nsm.observe e = ([],[]))
    (call : e.call = some ⟨pid1,2,args,some n⟩) (flags : args.arg2 = 0x80201)
    (name : memory e.before pid1 args.arg1.toNat 3 = some ("/m".toUTF8.push 0))
    (empty : 0 ≤ n → ∃ pages, e.after.external.fileSystem.contents.get? 7 = some (.known 0 pages)) :
    observe m a e = a := by
  rcases a with ⟨⟨life,ph,bytes,acts⟩,active,attempts,pos,sent,file,attempted,remaining,killed,valid⟩
  dsimp only at phase attempt one
  subst ph attempted remaining
  by_cases posN : 0 ≤ n
  · obtain ⟨pages,zero⟩ := empty posN
    simp only [Std.TreeMap.get?_eq_getElem?] at zero
    simp [observe,call,silent,log,flags,name,posN,zero,Id.run,bind,pure,forIn]
    rfl
  · by_cases absent : n = -2
    · subst n
      simp [observe,call,silent,log,flags,name,Id.run,bind,pure,forIn]
      rfl
    · simp [observe,call,silent,log,flags,name,posN,Int.not_le.mp posN,absent,Id.run,bind,pure,forIn]
      rfl

/-- A paused session with its truncate bit set cannot emit on another cleanup open.
The pathname, inode length and one-second reset come from the physical source. -/
theorem paused_open_quiet {h s w u es c a} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply a) = .next u es) (seen : (Edge.mk s (.reply a) u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 2) (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x80201)
    (mode : (Syscalls.Files.Open.Arguments.decode c.args).toRequest.mode = 0)
    (phase : (monAt installed h).session.phase = .paused) (attempt : (monAt installed h).truncateAttempted = true) :
    ¬ Emitting h s (.reply a) := by
  let e := Edge.mk s (.reply a) u es
  obtain ⟨n,res,events,empty⟩ := truncate_reply_observed inv step seen who nr (truncate_arguments ptr flags mode)
  have log := nsm_silent (e := e) (OpenLog.open_reply_nsm inv step seen who nr)
  apply not_emitting_of_parent_frame step ((Files.actor_of_call seen).trans (congrArg some who)) events log
    (.inr ⟨c,seen,by simp [nr]⟩)
  have call : e.call = some ⟨pid1,2,c.args,some n⟩ := by
    rw [show e.call = some c from seen]
    cases c; simp_all only
  obtain ⟨t,found,_⟩ := inv.endpoint.pid1Process.task
  have name := truncate_path_memory inv.endpoint.refined.machine.images (Option.isSome_of_eq_some found)
  have same := observe_paused_open (e := e) phase attempt (RetryRemaining.history_one inv src)
    (by change es.filterMap _ = []; rw [events]; rfl) log call flags
    (by change memory s pid1 _ _ = _; rw [ptr]; exact name)
    (fun posN => empty posN src.machine.file7.metadataContents)
  change monAt installed (h ++ [e]) = _
  simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil] at same ⊢
  rw [same]

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
