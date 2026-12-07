import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadOpenSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteLayout
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite

/-! # The output layout at a reached site

`NextSource.output` holds at a recorded source. A reached site is such a source, the successor
of a matched run, or the successor of a joint network event (`ReplySiteOrigin`). An eventless
run keeps the pipes and the open descriptions on each machine, and a network event keeps the
engine's view of the joint machine, so the layout holds at every reached site. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.EngineProjection

/-- What an instruction attempt leaves alone here: the pipes and the open descriptions. -/
private def kept (k u : KernelData) : Prop := u.pipes = k.pipes ∧ u.openFiles = k.openFiles

private theorem setKept (k : KernelData) (id : Tid) (task : Task) : kept k (k.setTask id task) := ⟨rfl,rfl⟩

private theorem modifiedKept (k : KernelData) (id : Tid) (f : Task → Task) : kept k (k.modifyTask id f) :=
  ⟨rfl,rfl⟩

/-- An eventless instruction step keeps the pipes and the open descriptions. A delivered trap
produces at least the trap event. -/
private theorem eventlessRunKept {s u : KernelState} {i}
    (step : Engine.step P s (.run i) = .next u []) : kept s.external u.external := by
  have trans {k u v} (a : kept k u) (b : kept u v) : kept k v := ⟨b.1.trans a.1,b.2.trans a.2⟩
  have attempt := @Files.attempt_relation kept trans (by
    intro s u stamp fault raw
    obtain ⟨b,change⟩ := (generatedPlatformFrame s u stamp fault raw).changes
    rcases change with eq | ⟨id,task,trap,_,found,_,eq⟩
    · rw [eq]; exact ⟨rfl,rfl⟩
    · rw [eq]; exact setKept {s.external with backing := b} id _) (by
      intro k u tid trap repair
      unfold Attempt.repairWrite? at repair
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repair
      obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repair
      unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
      obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
      exact trans (show kept k _ from ⟨rfl,rfl⟩) (modifiedKept _ _ _)) (by
      intro k u id trap fail growth
      obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some growth
      unfold StackGrowth.grow
      split <;> exact trans (show kept k _ from ⟨rfl,rfl⟩) (modifiedKept _ _ _))
  rcases Files.run_relation_or_trapped kept (fun i user ran => attempt i user ran)
    (fun caller entry h => trans h (setKept _ _ _)) step with
      held | ⟨actor,task,after,trap,ref,cur,row,ran,trapped⟩
  · exact held
  · exact (trapped_ne_next_nil P after ref trap i.failingFrameGrowths u trapped.2.2).elim

/-- The stdout layout and both readers at every reached site. -/
theorem sinkLayoutAtSite {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) :
    SinkLayoutAgree run j s := by
  have current := site.joint.current
  have found := site.joint.found
  have live : jt.exitWork = none := by simp [Task.exitWork,site.joint.phase]
  have atSource {x y t} (record : RecordedReplySource run loaded x y)
      (row : x.external.task? run.tid = some t) (work : t.exitWork = none) : SinkPair run.sink x y := by
    obtain ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ := record
    exact source.output t row work
  intro _ _ _
  cases site.origin with
  | source rec => exact atSource rec found live
  | afterNetwork rec step =>
    have before := (network_child_tables step).1
    exact (atSource rec (by simpa only [KernelData.task?,before] using found) live).jointView (network_view step)
  | @afterRun x y input finish next es rec js ss =>
    have mi : MachineInv x := by obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec; exact src.machine
    obtain ⟨rfl,t,old,work⟩ := liveRunSource mi js current
    have joint := eventlessRunKept js
    have solo := eventlessRunKept ss
    exact ((atSource rec old work).jointTables joint.1 joint.2).soloTables solo.1 solo.2

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
