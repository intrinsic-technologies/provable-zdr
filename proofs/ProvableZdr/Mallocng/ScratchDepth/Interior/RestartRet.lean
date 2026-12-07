import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound
import ProvableZdr.Mallocng.ScratchDepth.Interior.FinalReturn

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- Locality of the actual running cursor at any physical prefix. -/
theorem Walked.runningLocal {l entry start stack now x t} (walk : Walked l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) (run : Running x l.tid t) :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨i,tid,_,_,states⟩ := walk
  have state := (states inside).1
  rw [←tid] at run
  cases state with
  | user ag running only facts shift tail active callers =>
    have eqn := running.position.symm.trans run.position
    cases eqn
    obtain ⟨_,_,_,_,_,_,mem,_⟩ := active
    exact cursor_local (running_relation ag running).boundary mem
  | pending _ _ call _ _ _ _ =>
    have eqn := call.pending.position.symm.trans run.position
    cases eqn

/-- Transport the final post and exact reply log to the shifted output. -/
theorem Shifted.nativeEnd {S : CallsSpec false} {l c stack acc source actual}
    (h : Shifted source actual) (locality : ExpiryLocal code source.cursor.body)
    (done_ : NativeEnd l instrs S c stack acc source)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs)) :
    NativeEnd l instrs S c stack acc actual := by
  rcases done_.returnOrStop with ⟨o,rs,ret,post,observed⟩ | ⟨_,rs,stopped,_⟩
  · obtain ⟨k',_,ret',post'⟩ := h.returnedPost locality ret post (stable o rs)
    exact CallsEnd.of_returnThread ret' post' observed
  · exact (returns _ rs stopped).elim

/-- Restart T's native cursor after a timer fires at the final RET. The
    restarted cursor ends at the shifted physical output of that same RET. -/
theorem restart_final_ret {S : CallsSpec false} {l c stack acc x y file answers t}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (locality : ExpiryLocal code t.cursor.body) (done_ : NativeEnd l instrs S c stack acc t)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs))
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    NativeCursor l instrs (NativeEnd l instrs S c stack) acc y := by
  rcases ag.trigger_every file answers with reject | ⟨opened,st,dl,tm,found,target,armed,next,_⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  have store := (running_relation ag run).store
  have shifted := (Shifted.start t).afterTimer tm (store.symm ▸ found) target armed
  rw [store] at shifted
  exact .running (ag.expired file st dl tm) (run.expired file st dl tm) (onlyTask_expiredKernel only file st dl tm)
    (.stop (n := 0) (shifted.nativeEnd locality done_ returns stable))

end ProvableZdr.Mallocng.ScratchDepth.Interior
