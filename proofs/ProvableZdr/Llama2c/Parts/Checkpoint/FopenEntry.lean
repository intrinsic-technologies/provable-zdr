import ProvableZdr.Llama2c.Parts.Checkpoint.FopenEntry.Call
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenEntry.Walk
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites.Walk

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs.VM
open Mallocng Mallocng.ScratchDepth.Interior Img Musl.Stdio Interior FopenFcloseHandoff
open Llama2c.ReadCheckpoint Llama2c.Calls FileReader Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
open FopenSites ConfigSites FopenEntry

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

namespace FopenEntry

theorem playCall {l ds0 H0 a v ds x t D}
    (rules : LocalRules) (atX : AtThread l ds0 H0 .start ds x t)
    (ctx : ReaderFopenContext l ds0 H0 a) (regs : ReaderCallEntry l ds0 v)
    (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external) (pc : a.caller.ret = 0x401f8c)
    (enter : Thread.enterFn image "fopen" v x.machine.external (frames 1 0x401f8c []) = some t)
    (shape : layout l ds0 v x.machine.external) (path : pathAt l ds0 x.machine.external)
    (finish : ∀ {q y o rs}, Returned l ds0 H0 a q y o rs → ReaderGame l (ReaderBudget.b1 l D) y) :
    ReaderGame l (ReaderBudget.fopen l D) x := by
  let outer := frames 1 0x401f8c []
  have frame := atX.frame
  have entry : CallEntry l "fopen" v ds x t outer :=
    ⟨enter,frame.ex,frame.at_,atX.agrees,atX.running,atX.only,frame.physical,frame.kernel⟩
  have ob := rules.checkpointFopenObligations l frame pre ctx regs (rules.checkpointFopenNoLockfile l) entry
  have checked := FopenSites.ranked atX regs pre enter
  let n := callsBudget image "fopen" (Fopen.timerSpec l.tid) 0
  obtain ⟨t',en,segment⟩ := (fopenTimerContract l.tid).budget 0 a v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans enter)
  obtain ⟨_,progress,_,live⟩ := segment instrs.knows instrs.lifting l.tid atX.running.current atX.only _ ReplyHistory []
  have rank : ScopedRank l (Fopen.timerSpec l.tid) a outer (n+1) [] x :=
    .running atX.agrees atX.running atX.only (progress.callSteps n [] _ live)
  have popped {o rs} (post : (Fopen.timerSpec l.tid).post a o rs) :
      Thread.ret image outer o = .next (b1 o) := retTo rfl (pc ▸ post.1.1)
  have inside : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  apply ReaderGame.weaken (b:=ReaderBudget.b1 l D + (n+1)) _ (by unfold ReaderBudget.fopen; dsimp only [n]; omega)
  apply replayGame ob checked (fun _ _ h => h.elim) (fun _ _ h => ⟨_,popped h⟩) _ (n:=n+1)
    (show PointInCall l (Fopen.timerSpec l.tid) a ds x outer (n+1) x from
      ⟨[],[],inside,logged,rank,frame.physical,frame.kernel⟩)
  intro p z u o rs i y back ins log run ret post pop go ag run' only phys kern
  cases (popped post).symm.trans pop
  exact finish (FopenSites.atReturn rules frame ctx regs pre entry ob shape path ins log run ret post go ag run' only phys kern)

end FopenEntry

/-- Play `fopen` (with the FILE malloc interior) from its entry and `b1`,
    continuing at the first `fread` (magic) or at `b25` (NULL FILE). At the
    first `fread` it supplies the actual `FileMalloc` and `FileOwner`
    (`afterFopenMalloc`), `B16CloseContext` (`checkpointFileOriginAndCloseContext_of_parts`)
    and `ReaderPathApart` (`afterFopenPathApart`); at `b25`, `ReaderExtra`
    (`afterFopenNullExtra`). -/
theorem checkpointFopenEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l (headerEntryAt .magic) (ReaderBudget.fread1 l D) →
    Continues l (diagnosticAt 25) D →
    Continues l fopenEntryAt (ReaderBudget.fopen l D) := by
  rintro rules l D magic denied ds x t ⟨ds0,H0,a,v,atX,ctx,regs,pre,pc,enter,shape,path,src⟩
  have ctrlV := fopenControl atX enter
  apply playCall rules atX ctx regs pre pc enter shape path
  intro q y o rs hit
  by_cases zero : word o.values 0 = 0
  · obtain ⟨w,step,start,handoff⟩ := nullBranch rules atX ctx regs pre shape ctrlV hit zero
    let mk := fun m => block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) w m []
    have walk := FopenEntry.blockWalk (b:=1) rfl (by check_file_body Fn.read_checkpoint.b1) (by decide +kernel) step
    apply ReaderGame.weaken (b:=D + max 1 (Fn.read_checkpoint.counts 1).length) _ (by
      unfold ReaderBudget.b1 ReaderBudget.fread1 ReaderBudget.b3
      have := (by decide +kernel : max 1 (Fn.read_checkpoint.counts 1).length ≤ 128)
      omega)
    apply walkGame mk (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
      ⟨q,_,_,start,walk,.refl _⟩
    intro now z m reach time
    obtain ⟨atZ,blockRegs,df,pathReg,extra⟩ := handoff reach time
    exact denied now z (mk m) ⟨ds0,H0,.failedOpen,w,m,_,rfl,.b25 blockRegs df pathReg extra,
      atZ.frame,atZ.agrees,atZ.running,atZ.only⟩
  · obtain ⟨w,args,branch,call,start,handoff⟩ := successBranch rules atX ctx regs pre shape src ctrlV hit zero
    have walk := (FopenEntry.blockWalk (b:=1) rfl (by check_file_body Fn.read_checkpoint.b1) (by decide +kernel) branch).trans
      (FopenEntry.blockWalk (b:=2) rfl (by check_file_body Fn.read_checkpoint.b2) (by decide +kernel) call)
    let n := max 1 (Fn.read_checkpoint.counts 2).length + max 1 (Fn.read_checkpoint.counts 1).length
    apply ReaderGame.weaken (b:=ReaderBudget.fread1 l D + n) _ (by
      unfold ReaderBudget.b1
      have : n ≤ 128 := by decide +kernel
      omega)
    exact walkGame (readThread 3 0x401faf args) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun reach time => magic _ _ _ (handoff reach time)) ⟨q,_,_,start,walk,.refl _⟩

end ProvableZdr.Llama2c.Parts.Checkpoint
