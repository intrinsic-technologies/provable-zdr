import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Map
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry.Walk
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry.Call

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Composition.CallLegs
open Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs.VM
open Img Musl.Stdio Musl.Stdio.Interior Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck ConfigSites ReopenSites ReopenEntry

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

private theorem playOpen {l ds0 H0 c ds x D} (rules : LocalRules) (h : OpenAt l ds0 H0 c ds x)
    (finish : ∀ {now y o rs}, ReturnedAt (c:=c) (l:=l) (ds0:=ds0) (H0:=H0) o rs now y →
      ReaderGame l (ReaderBudget.b18 D) y) : ReaderGame l (ReaderBudget.reopen D) x := by
  let n := callsBudget image "open" openSpec 0
  have fr := h.actual.frame
  have ob := rules.checkpointOpenObligations l fr h.pre h.flags h.path h.regs (h.mem ▸ h.extra) h.entry
  obtain ⟨u,ent,segment⟩ := openSpec_satisfies.budget 0 (c.args,c.mem) _ _ (Nat.le_refl _) h.pre ReopenSites.outer
  cases Option.some.inj (ent.symm.trans h.entry.1)
  obtain ⟨_,progress,_,live⟩ := segment instrs.knows instrs.lifting l.tid h.actual.running.current h.actual.only _ ReplyHistory []
  have rank : ScopedRank l openSpec (c.args,c.mem) ReopenSites.outer (n+1) [] x :=
    .running h.actual.agrees h.actual.running h.actual.only (progress.callSteps n [] _ live)
  have ins : AllocatorInterior l instrs ds x ReopenSites.outer (ds++[]) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=ReopenSites.outer) fr.ex fr.at_
  have logged : NativeReplies l ds (ds++[]) [] := by rw [List.append_nil]; exact .start
  apply ReaderGame.weaken (b:=ReaderBudget.b18 D+(n+1)) _ (by unfold ReaderBudget.reopen; dsimp only [n]; omega)
  apply replayGame ob h.ranked (fun _ _ bad => bad.elim) (fun _ _ post => ⟨_,h.popped post⟩) _ (n:=n+1)
    (show PointInCall l openSpec (c.args,c.mem) ds x ReopenSites.outer (n+1) x from ⟨[],[],ins,logged,rank,fr.physical,fr.kernel⟩)
  intro p z u o rs i y v inside _ _ post pop go ag run only ph ker
  cases (h.popped post).symm.trans pop
  exact finish (h.atReturn rules inside post go ag run only ph ker)

/-- Play `b17`, the raw `open` and `b18`, continuing at the `__mmap`
    entry (descriptor 3) or at `b29` (failed `open`). -/
theorem checkpointReopenEntry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l mmapEntryAt (ReaderBudget.mmap D) →
    Continues l (diagnosticAt 29) D →
    Continues l closedEntryAt (ReaderBudget.b17 D) := by
  rintro rules l D mapped denied ds x t ⟨ds0,H0,v,k,rfl,atT,slotEq,ly,path,header,wr,source,site⟩
  obtain ⟨args,step,shape⟩ := openCall v k [] wr
  change OpenArgs v args at shape
  rw [enterOpen] at step
  have start := ReopenEntry.blockWalk (b:=17) rfl (by check_file_body Fn.read_checkpoint.b17) (by decide +kernel) step
  apply ReaderGame.weaken (b:=ReaderBudget.reopen D + max 1 (Fn.read_checkpoint.counts 17).length) _
    (Nat.add_le_add_left (by decide +kernel : max 1 (Fn.read_checkpoint.counts 17).length ≤ 64) _)
  apply walkGame (openThread args) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
    ⟨ds,_,_,prefixStart atT.frame atT.agrees atT.running atT.only,start,.refl _⟩
  intro q z m vm time
  have h := openHandoff rules atT slotEq ly path header wr source shape (site args shape) vm time
  apply playOpen rules h
  intro now y o rs r
  have ret := h.returned r.post
  by_cases bad : (word o.values 0).setWidth 32 = 0xffffffff
  · obtain ⟨w,test,keep⟩ := openFail _ _ [] (h.raw.fdWrite ret) bad
    have walk := ReopenEntry.blockWalk (b:=18) rfl (by check_file_body Fn.read_checkpoint.b18) (by decide +kernel) test
    apply ReaderGame.weaken (b:=D + max 1 (Fn.read_checkpoint.counts 18).length) _ (by
      unfold ReaderBudget.b18 ReaderBudget.mmap ReaderBudget.b20
      have := (by decide +kernel : max 1 (Fn.read_checkpoint.counts 18).length ≤ 128)
      omega)
    apply walkGame (B29 w) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
      ⟨now,_,_,prefixStart (r.fail bad) r.agrees r.run r.only,walk,.refl _⟩
    intro dest z m vm time
    exact denied dest z _ (failHandoff h r rules bad keep vm time).2
  · obtain ⟨w,test,r8,keep⟩ := openOk _ _ [] (h.raw.fdWrite ret) bad
    obtain ⟨read,wr,_⟩ := h.raw.mapReady ret h.raw.tree bad r8 keep
    obtain ⟨w',call,move⟩ := mmapCall _ _ [] read wr
    rw [enterMap] at call
    have walk := (ReopenEntry.blockWalk (b:=18) rfl (by check_file_body Fn.read_checkpoint.b18) (by decide +kernel) test).trans
      (ReopenEntry.blockWalk (b:=19) rfl (by check_file_body Fn.read_checkpoint.b19) (by decide +kernel) call)
    have fr := (r.ok (ret.fd.resolve_left (fun neg => bad (neg ▸ rfl))).1).1
    let n := max 1 (Fn.read_checkpoint.counts 19).length + max 1 (Fn.read_checkpoint.counts 18).length
    apply ReaderGame.weaken (b:=ReaderBudget.mmap D + n) _ (by
      unfold ReaderBudget.b18; have : n ≤ 128 := by decide +kernel
      omega)
    apply walkGame (mmapThread w') (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
      ⟨now,_,_,prefixStart fr r.agrees r.run r.only,walk,.refl _⟩
    intro dest z m vm time
    exact mapped dest z _ (mapHandoff rules h r bad r8 keep move vm time)

end ProvableZdr.Llama2c.Parts.Checkpoint
