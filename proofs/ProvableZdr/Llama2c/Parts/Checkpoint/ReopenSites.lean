import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Map

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck ConfigSites ReopenSites

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- Replay raw open and admit mmap on descriptor 3 or stop at b29. -/
theorem checkpointReopenSites : LocalRules → Segment closed (Either mmapEntry (diagnostic 29)) := by
  rintro rules l ds ⟨x,t,ds0,H0,v,k,rfl,atT,slotEq,ly,path,header,wr,source,site⟩ _
  obtain ⟨args,step,shape⟩ := openCall v k [] wr
  change OpenArgs v args at shape
  rw [enterOpen] at step
  let mid : Pin := fun _ now => ∃ z m, OpenAt l ds0 H0 ⟨args,m⟩ now z
  apply bind (mid:=mid)
  · intro tail live
    apply walkSites (openThread args) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _ tail
      (prefixStart atT.frame atT.agrees atT.running atT.only)
      (blockWalk (b:=17) rfl (by check_file_body Fn.read_checkpoint.b17) (by decide +kernel) step)
      (.refl _) live
    intro dest z m vm time
    exact ⟨z,m,openHandoff rules atT slotEq ly path header wr source shape (site args shape) vm time⟩
  · rintro q ⟨z,m,h⟩
    apply h.play rules
    intro now y o rs r
    have ret := h.returned r.post
    by_cases bad : (word o.values 0).setWidth 32 = 0xffffffff
    · obtain ⟨w,test,keep⟩ := openFail _ _ [] (h.raw.fdWrite ret) bad
      have fr := r.fail bad
      intro tail live
      apply walkSites (B29 w) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _ tail
        (prefixStart fr r.agrees r.run r.only)
        (blockWalk (b:=18) rfl (by check_file_body Fn.read_checkpoint.b18) (by decide +kernel) test)
        (.refl _) live
      intro dest z m vm time
      exact Or.inr (failHandoff h r rules bad keep vm time).1
    · obtain ⟨w,test,r8,keep⟩ := openOk _ _ [] (h.raw.fdWrite ret) bad
      obtain ⟨read,wr,_⟩ := h.raw.mapReady ret h.raw.tree bad r8 keep
      obtain ⟨w',call,move⟩ := mmapCall _ _ [] read wr
      rw [enterMap] at call
      have fr := (r.ok (ret.fd.resolve_left (fun neg => bad (neg ▸ rfl))).1).1
      intro tail live
      apply walkSites (mmapThread w') (fun _ => rfl) (fun _ _ _ _ _ => rfl) _ tail
        (prefixStart fr r.agrees r.run r.only)
        ((blockWalk (b:=18) rfl (by check_file_body Fn.read_checkpoint.b18) (by decide +kernel) test).trans
         (blockWalk (b:=19) rfl (by check_file_body Fn.read_checkpoint.b19) (by decide +kernel) call))
        (.refl _) live
      intro dest z m vm time
      exact Or.inl ⟨_,_,mapHandoff rules h r bad r8 keep move vm time⟩

end ProvableZdr.Llama2c.Parts.Checkpoint
