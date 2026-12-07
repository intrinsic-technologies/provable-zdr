import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites.Return
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapEntry.Terminal
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry.Call

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs.VM
open Img Musl.Stdio Musl.Stdio.Interior Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint.CheckpointClosure
open MmapSites MmapEntry

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- The first three ordinary steps of the mmap wrapper stay inside its entry block. -/
private theorem entrySteps {l a n acc t} (path : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps
    (NativeEnd l instrs mmapSpec a outer) n acc t) (fn : t.fn = "__mmap") (label : t.label = 0)
    {j : Nat} (small : t.index + j ≤ 3) : j ≤ n := by
  induction j generalizing n acc t with
  | zero => omega
  | succ j ih =>
    have func : image.func t.fn = some (Fn.__mmap.ir place___mmap) := by rw [fn]; exact Musl.Mman.func___mmap
    have within : t.index+1 < ((Fn.__mmap.ir place___mmap).counts t.label).length := by
      rw [label]; change t.index+1 < 5; omega
    cases path with
    | stop end_ =>
      rcases end_.returnOrStop with ⟨_,_,⟨F,hf,last,_⟩,_⟩ | ⟨_,_,bad,_⟩
      · cases Option.some.inj (hf.symm.trans func); exact (last within).elim
      · exact bad.elim
    | step step rest =>
      rw [Thread.step_inside func within] at step
      split at step
      · cases step
        exact Nat.succ_le_succ (ih rest fn label (by change t.index+1+j ≤ 3; omega))
      · cases step
    | call _ _ step _ _ _ _ =>
      rw [Thread.step_inside func within] at step
      split at step <;> cases step

/-- Play `__mmap`, `b20` and `b21` up to the `memory_map_weights` entry,
    where `checkpointMapperCut` (with `mmapOk` from the `b20` branch, `space`
    from the `__mmap` return, `callSp` and `ReaderSentinels`) gives the
    `.weights` cut; or continue at `b27` (failed `__mmap`). -/
theorem checkpointMmapEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l (diagnosticAt 27) D →
    Continues l mmapEntryAt (ReaderBudget.mmap D) := by
  rintro rules l D denied ds x t ⟨ds0,H0,c,a,atX,map,mem,ret,regs,ly,entered,header,fd,length,source⟩
  rw [mem] at entered
  have input : Input l ds0 c a x.machine :=
    ⟨map,mem,regs,ly,header,fd,length,source,initialCtrl atX entered,
      mem ▸ atX.frame.checkpointMmapForeign,mem ▸ atX.frame.kernel.fileSystem,atX.reads,atX.tidWord⟩
  have call := MmapSites.mmapCall rules atX ⟨⟨rfl,mem.symm⟩,map.ready⟩ ret regs (mem ▸ ly.sentinels') entered
  have floor : 3 ≤ mmapBudget := by
    have path := call.path
    rw [Thread.enterFn_of_func Musl.Mman.func___mmap] at entered
    cases entered
    exact entrySteps path rfl rfl (j:=3) (by change 0 + 3 ≤ 3; decide)
  let b := max (D+3) 128
  have frame := atX.frame
  have rank := ScopedRank.running atX.agrees atX.running atX.only call.path
  have point : ReopenEntry.PointInCall l mmapSpec a ds x outer (mmapBudget+1) x :=
    ⟨[],[],by simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_,
      by simpa using NativeReplies.start (l:=l) (entry:=ds),rank,frame.physical,frame.kernel⟩
  apply ReaderGame.weaken (b:=b+(mmapBudget+1)) _ (by
    change max (D+3) 128 + (mmapBudget+1) ≤ max D 128 + (2*mmapBudget+1); omega)
  apply ReopenEntry.replayGame call.obligations call.ranked (fun _ _ bad => bad.elim)
    (fun _ _ post => ⟨_,call.pop post⟩) _ point
  intro p z u o rs i y v inside _ _ post back go ag run only ph ker
  cases Thread.Outcome.next.inj (back.symm.trans (call.pop post))
  obtain ⟨fr,sent⟩ := call.returned inside post go ag run ph ker
  obtain ⟨n,last,k,cap,walk,finish⟩ := readerReturn rules input post fr sent ag run only
  have start := ConfigSites.prefixStart fr ag run only
  rcases finish with ok | ⟨small,fail⟩
  · apply ReaderGame.weaken (b:=0+n) _ (by dsimp [b]; omega)
    apply ReopenEntry.walkGame (fun m => last.withStore m) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
      ⟨_,_,_,start,walk,.refl _⟩
    exact fun vm time => weightsGame (fun v t => ok v t) vm time
  · apply ReaderGame.weaken (b:=D+n) _ (by dsimp [b]; omega)
    apply ReopenEntry.walkGame (fun m => last.withStore m) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
      ⟨_,_,_,start,walk,.refl _⟩
    exact fun vm time => denied _ _ _ (fail vm time).1

end ProvableZdr.Llama2c.Parts.Checkpoint
