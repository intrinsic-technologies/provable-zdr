import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry.Call
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Stages
namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointClosure

open ConfigSites Llama2c.ReadCheckpoint.CheckpointEntryStages

theorem freadGame {l ds0 H0 ds c H pages pos b body pc x t}
    (rules : LocalRules) (atT : AtThread l ds0 H0 (.fileOpen (Fread.fp c) H) ds x t)
    (item : TimerItem c 488 l.initial l.ports.model pages l.body pos)
    (mem : c.mem = x.machine.external) (regs : ReaderCallEntry l ds0 c.args)
    (entered : Thread.enterFn image "fread" c.args c.mem (frames b pc []) = some t)
    (ret : c.ret = pc) (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (dst : HeaderDestination c)
    {limit budget : Nat} (small : freadSpec.size c ≤ limit)
    (finish : ∀ {now z o rs}, Fread.Timer.regularSpec.post c o rs →
      ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) H) now z.machine →
      Agrees instrs.lifting z → Running z l.tid (block b body o.values o.store []) →
      OnlyTask z.machine l.tid → ReaderGame l budget z)
    : ReaderGame l (budget + (2 * callsBudget image "fread" freadSpec limit + 1)) x := by
  let outer := frames b pc []
  have ent : Thread.enterFn image "fread" c.args x.machine.external outer = some t := mem ▸ entered
  have ready : freadSpec.pre c c.args x.machine.external := ⟨⟨rfl,mem.symm⟩,item.ready⟩
  have frame := atT.frame
  have entry : CallEntry l "fread" c.args ds x t outer :=
    ⟨ent,frame.ex,frame.at_,atT.agrees,atT.running,atT.only,frame.physical,frame.kernel⟩
  have local_ := rules.checkpointFreadObligations l frame ready rfl rfl regs entry
  have sp : word c.args 4 = reg x.machine .rsp := by
    have run := atT.running
    rw [Thread.enterFn_of_func Fread.lookup] at ent
    cases ent
    exact congrArg (Value.get 64) ((running_relation atT.agrees run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.fread.live 0); decide +kernel)).2
  have floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _
    rw [←sp,regs.rsp]
    have h := frame.statics.floor
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat
    rw [rsp_sub_toNat (by omega)]; omega
  obtain ⟨_,_,staged,_,_⟩ := frame.kernel.staged
  have walk := freadWalked (entry:=ds) ready frame.kernel.quiet.current frame.kernel.noKvm ent
    atT.agrees atT.running atT.only floor frame.kernel.socketAbsent staged.zombies
  have checked := noFaultSpec_rankedReturn walk Fread.Timer.regular_contract
    (fun _ _ _ _ _ _ h => h) ready ent atT.running atT.only (fun _ _ h => h.elim)
  let n := callsBudget image "fread" freadSpec limit
  have hb : CallsBudgetAt image "fread" freadSpec limit n := by
    classical
    simpa only [n, callsBudget, dite_eq_left freadSpec_satisfies] using (freadSpec_satisfies limit).choose_spec
  obtain ⟨u,hu,segment⟩ := hb c c.args x.machine.external small ready outer
  cases Option.some.inj (hu.symm.trans ent)
  obtain ⟨I,progress,_,live⟩ := segment instrs.knows instrs.lifting l.tid atT.running.current atT.only _ ReplyHistory []
  have steps := progress.callSteps n [] _ live
  have rank : ScopedRank l freadSpec c outer (n+1) [] x :=
    .running atT.agrees atT.running atT.only steps
  have popped {o rs} (post : freadSpec.post c o rs) :
      Thread.ret image outer o = .next (block b body o.values o.store []) :=
    retTo back ((TimerItem.returnedABI (exactPost post)).1.1.trans (congrArg (fun a => some (⟨64,a⟩ : Value)) ret))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  apply ReaderGame.weaken (b:=budget+(n+1)) _ (by dsimp only [n]; omega)
  apply replayGame local_ checked (fun _ _ h => h.elim) (fun _ _ h => ⟨_,popped h⟩) _ (n:=n+1)
    (show PointInCall l freadSpec c ds x outer (n+1) x from ⟨[],[],ins,logged,rank,frame.physical,frame.kernel⟩)
  intro p z u o rs i y v interior _ _ post pop go agree run only phys ker
  cases (popped post).symm.trans pop
  have nx := rowPrefixNext interior.physical.1 (interior.physical.2.symm ▸ (step_next go).1)
  have after := rules.afterFread l frame ready rfl rfl regs entry post
    (destWithin frame regs dst item (by decide) (by decide))
    ((List.prefix_append ds p).trans (List.prefix_append _ _)) nx.1 nx.2
    (walk.noEntry_next checkpointNoHeapClosure_excludesHeap interior _)
    (running_relation agree run).store phys ker
  exact finish (exactPost post) after agree run only

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry
