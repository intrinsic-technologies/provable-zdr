import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.UnreadParent
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingReader
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingLive

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Pid1OpenSites.Launch

/-- The active monitor entry, slot and held file key at an arbitrary cut
strictly after the successful fork of this read's attempt. -/
theorem readForkWindow {h w e i q c n id bs run r prior fork suffix f}
    (input : OutputInput h w e i q c n id bs) (proj : childProjection (history h) q = some run)
    (old : AttemptDrain (history h) q run r)
    (split : attemptEdges (history h) q = prior ++ fork :: suffix)
    (seen : fork.call = some f) (pid : f.tid = pid1) (nr : f.nr = 57)
    (res : f.result = some (Int.ofNat run.tid.val)) :
    ∃ fd, ∀ l z t, suffix = l ++ z :: t →
      let pre := ((h.take (q.beginAt + 1) ++ prior) ++ [fork]) ++ l
      h = pre ++ z :: t ∧ ∃ qz, Active pre i qz ∧ qz.child = some run.tid ∧
        PipeSlot z.before fd r id 0 ∧ (z.after.external.pipe? id).isSome = true := by
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  have lo := ((inv.endpoint.refined.attempts.processes i q active.2).child _ child).1
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,_,_,activeAt,_,qAt⟩ := Proof.Launch.attempt_fork_window installed (history h)
    inv.endpoint.monitor quiet active.2 split seen pid nr res (by omega)
  obtain ⟨key,f0,atF,access⟩ := outputReadDescription input proj old
  obtain ⟨g,atG,target⟩ := input.read.file
  cases Option.some.inj (atF.symm.trans atG)
  obtain ⟨fd,slot⟩ := slotAtRead input key atF target
  have zero := (slotModes inv slot).resolve_right (fun one => by
    have readable : (Llama2c.pipeFile id 1).Readable := ChildReadEnds.readable_of_status one.symm access
    exact (by decide : ¬ (Llama2c.pipeFile 0 1).Readable) readable)
  have held := slotAndNoCloseAfterFork inv active child input.sink slot split seen pid nr res
  have win := ReadParts.strictWindow_of_invariant inv
  have finish := (win.win.open_iff i q active.2).2 active.1
  have begin := win.lt i q active.2
  let base := h.take (q.beginAt + 1)
  have length : base.length = q.beginAt + 1 := by simp [base]; omega
  have whole : h = base ++ (prior ++ fork :: suffix) := by
    rw [← split]; simp [attemptEdges,finish,base,List.take_of_length_le (Nat.le_succ h.length)]
  refine ⟨fd,?_⟩
  intro l z t part
  let pre := ((base ++ prior) ++ [fork]) ++ l
  have cut : h = pre ++ z :: t := by simpa [pre,part,List.append_assoc] using whole
  have take : h.take pre.length = pre := by rw [cut]; simp
  have span : pre.length = q.beginAt + 1 + prior.length + 1 + l.length := by simp [pre,length,Nat.add_assoc]; omega
  have limit : l.length < suffix.length := by simp [part]
  have activeZ := (activeAt (prior.length + 1 + l.length) (by omega)).1
  obtain ⟨qz,entry,_,owned⟩ := qAt l.length (Nat.le_of_lt limit)
  change (monAt installed (h.take _)).active = some i at activeZ
  change (monAt installed (h.take _)).attempts[i]? = some qz at entry
  rw [show q.beginAt + 1 + (prior.length + 1 + l.length) = pre.length by omega,take] at activeZ
  rw [← span,take] at entry
  obtain ⟨slotZ,noClose⟩ := held z (by rw [part]; simp)
  obtain ⟨_,_,before,after⟩ := cutInv inv cut
  have step := (CallSetup.last_segment (e := z) (cut ▸ inv.reached)).1
  have survives := pipeSlotStep before step slotZ (fun a call dec pending num eq =>
    noClose ⟨a,call,dec,pending,num,eq⟩)
  obtain ⟨_,_,atFile,tg,_⟩ := survives.resolve
  have present := Extra.OpenPipe.of_source after after.sourceFacts atFile tg
  exact ⟨cut,qz,⟨activeZ,entry⟩,owned,zero ▸ slotZ,by
    simpa only [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.contains_eq_isSome_getElem?] using present⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
