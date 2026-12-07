import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.GameCall
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderPath

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Basic Llama2c.ReadCheckpoint.CheckpointEntryStages Llama2c.ReadCheckpoint.CheckpointClosure

theorem freadGame {l ds0 H0 ds c H pages pos b body pc x t}
    (rules : LocalRules) (atT : AtThread l ds0 H0 (.fileOpen (Fread.fp c) H) ds x t)
    (item : TimerItem c 488 l.initial l.ports.model pages l.body pos)
    (mem : c.mem = x.machine.external) (regs : ReaderCallEntry l ds0 c.args)
    (entered : Thread.enterFn image "fread" c.args c.mem (frames b pc []) = some t)
    (ret : c.ret = pc) (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (dst : HeaderDestination c)
    {reserve limit : Nat} (bound : (Fread.size c).toNat ≤ limit)
    (finish : ∀ {now z o rs}, Fread.Timer.regularSpec.post c o rs →
      ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) H) now z.machine →
      Agrees instrs.lifting z → Running z l.tid (block b body o.values o.store []) →
      OnlyTask z.machine l.tid → ReaderGame l reserve z) :
    ReaderGame l (reserve + (2*callsBudget image "fread" freadSpec limit + 1)) x := by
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
  have contract := noFaultSpec_satisfies Fread.Timer.regular_contract (fun _ _ _ _ _ _ h => h)
  have rank := entryRank contract bound ready ent atT.agrees atT.running atT.only
  have popped {o rs} (post : freadSpec.post c o rs) :
      Thread.ret image outer o = .next (block b body o.values o.store []) :=
    retTo back ((TimerItem.returnedABI (exactPost post)).1.1.trans (congrArg (fun a => some (⟨64,a⟩ : Value)) ret))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  apply ReaderGame.weaken (b:=reserve+(callsBudget image "fread" freadSpec limit+1)) _ (by omega)
  apply callGame local_ checked (fun _ _ h => h.elim) (fun _ _ h => ⟨_,popped h⟩) _
    (y:=x) ⟨[],[],ins,logged,rank,frame.physical,frame.kernel⟩
  intro p z u o rs i y v interior _ _ _ post pop go agree run only phys ker
  cases (popped post).symm.trans pop
  have nx := rowPrefixNext interior.physical.1 (interior.physical.2.symm ▸ (step_next go).1)
  have after := rules.afterFread l frame ready rfl rfl regs entry post
    (destWithin frame regs dst item (by decide) (by decide))
    ((List.prefix_append ds p).trans (List.prefix_append _ _)) nx.1 nx.2
    (walk.noEntry_next checkpointNoHeapClosure_excludesHeap interior _)
    (running_relation agree run).store phys ker
  exact finish (exactPost post) after agree run only


theorem fseekGame {l ds0 H0 ds fp H x} (rules : LocalRules) {a : Fseek.Activation}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (fseekThread a.caller.args a.caller.mem))
    (only : OnlyTask x.machine l.tid)
    (ready : Fseek.Public.Timer.Ready a) (file : Fseek.fp a.caller = fp)
    (regs : ReaderCallEntry l ds0 a.caller.args) (pc : a.caller.ret = 0x40206f)
    (path : ReaderExtra l ds0 x.machine.external) (sent : ReaderSentinels l ds0 x.machine.external)
    (apart : ReaderPathApart l ds0 H)
    {reserve : Nat}
    (finish : ∀ {now z o rs}, Fseek.Public.Timer.spec.post a o rs →
      ReaderFrame l ds0 H0 (.fileOpen fp H) now z.machine → Agrees instrs.lifting z →
      Running z l.tid (block 15 (Fn.read_checkpoint.b15 place_read_checkpoint) o.values o.store []) →
      OnlyTask z.machine l.tid → ReaderExtra l ds0 z.machine.external →
      ReaderSentinels l ds0 z.machine.external → ReaderGame l reserve z) : ReaderGame l (reserve + (2*callsBudget image "fseek" fseekSpec 0 + 1)) x := by
  have mem : a.caller.mem = x.machine.external := (running_relation ag run).store
  let outer := frames 15 0x40206f []
  have ent := enterFseek a.caller.args a.caller.mem
  rw [mem] at ent
  have pre : fseekSpec.pre a a.caller.args x.machine.external := ⟨⟨rfl,mem.symm⟩,ready⟩
  have entry : CallEntry l "fseek" a.caller.args ds x _ outer :=
    ⟨mem ▸ enterFseek ..,frame.ex,frame.at_,ag,run,only,frame.physical,frame.kernel⟩
  have local_ := rules.checkpointFseekObligations l frame pre file rfl regs (rules.checkpointNoLockfile l) entry
  have sp : word a.caller.args 4 = reg x.machine .rsp :=
    congrArg (Value.get 64) ((running_relation ag run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.fseek.live 0); decide +kernel)).2
  have floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _
    rw [←sp,regs.rsp]
    have h := frame.statics.floor
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat
    rw [rsp_sub_toNat (by omega)]; omega
  obtain ⟨_,_,staged,_,_⟩ := frame.kernel.staged
  have walk := fseekWalked (entry:=ds) pre frame.kernel.quiet.current frame.kernel.noKvm entry.enter
    ag run only floor frame.kernel.socketAbsent staged.zombies
  have checked := fseekRankedReturn (entry:=ds) pre frame.kernel.quiet.current frame.kernel.noKvm entry.enter
    ag run only floor frame.kernel.socketAbsent staged.zombies
  have rank := entryRank fseekSpec_satisfies (limit:=0) (by exact Nat.le_refl _) pre entry.enter ag run only
  have popped {o rs} (post : fseekSpec.post a o rs) :
      Thread.ret image outer o = .next (block 15 (Fn.read_checkpoint.b15 place_read_checkpoint) o.values o.store []) :=
    retTo (i:=15) rfl ((fseekPost post).1.1.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  apply ReaderGame.weaken (b:=reserve+(callsBudget image "fseek" fseekSpec 0+1)) _ (by omega)
  apply callGame local_ checked (fun _ _ h => h.elim) (fun _ _ h => ⟨_,popped h⟩) _
    (y:=x) ⟨[],[],ins,logged,rank,frame.physical,frame.kernel⟩
  intro p z u o rs i y v interior _ _ _ post pop go agree run' only' phys ker
  cases (popped post).symm.trans pop
  have nx := rowPrefixNext interior.physical.1 (interior.physical.2.symm ▸ (step_next go).1)
  have pref := (List.prefix_append ds p).trans (List.prefix_append _ [.run i])
  have noEntry := walk.noEntry_next checkpointNoHeapClosure_excludesHeap interior (Decision.run i)
  have store := (running_relation agree run').store
  exact finish (fseekPost post)
    (rules.afterFseek l frame pre file rfl regs entry post pref nx.1 nx.2 noEntry store phys ker)
    agree run' only'
    (rules.afterFseekExtra l frame path apart pre file rfl regs entry post pref nx.1 nx.2 noEntry store phys ker)
    (rules.afterFseekSentinels l frame sent pre file rfl regs entry post pref nx.1 nx.2 noEntry store phys ker)

theorem ftellGame {l ds0 H0 ds fp H x} (rules : LocalRules) {a : Ftell.Activation}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ftellThread a.caller.args a.caller.mem))
    (only : OnlyTask x.machine l.tid)
    (ready : Ftell.Public.Timer.Ready a) (file : Ftell.fp a.caller = fp)
    (regs : ReaderCallEntry l ds0 a.caller.args) (pc : a.caller.ret = 0x402077)
    (path : ReaderExtra l ds0 x.machine.external) (sent : ReaderSentinels l ds0 x.machine.external)

    {reserve : Nat}
    (finish : ∀ {now z o rs}, Ftell.Public.Timer.spec.post a o rs →
      ReaderFrame l ds0 H0 (.fileOpen fp H) now z.machine → Agrees instrs.lifting z →
      Running z l.tid (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) o.values o.store []) →
      OnlyTask z.machine l.tid → ReaderExtra l ds0 z.machine.external →
      ReaderSentinels l ds0 z.machine.external → ReaderGame l reserve z) : ReaderGame l (reserve + (2*callsBudget image "ftell" ftellSpec 0 + 1)) x := by
  have mem : a.caller.mem = x.machine.external := (running_relation ag run).store
  let outer := frames 16 0x402077 []
  have ent := enterFtell a.caller.args a.caller.mem
  rw [mem] at ent
  have pre : ftellSpec.pre a a.caller.args x.machine.external := ⟨⟨rfl,mem.symm⟩,ready⟩
  have entry : CallEntry l "ftell" a.caller.args ds x _ outer :=
    ⟨mem ▸ enterFtell ..,frame.ex,frame.at_,ag,run,only,frame.physical,frame.kernel⟩
  have local_ := rules.checkpointFtellObligations l frame pre file rfl regs (rules.checkpointNoLockfile l) entry
  have sp : word a.caller.args 4 = reg x.machine .rsp :=
    congrArg (Value.get 64) ((running_relation ag run).boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Fn.ftell.live 0); decide +kernel)).2
  have floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    change 0x401000 + 248 + 8 ≤ _
    rw [←sp,regs.rsp]
    have h := frame.statics.floor
    change 0x401000 + 248 + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat
    rw [rsp_sub_toNat (by omega)]; omega
  obtain ⟨_,_,staged,_,_⟩ := frame.kernel.staged
  have walk := ftellWalked (entry:=ds) pre frame.kernel.quiet.current frame.kernel.noKvm entry.enter
    ag run only floor frame.kernel.socketAbsent staged.zombies
  have checked := ftellRankedReturn (entry:=ds) pre frame.kernel.quiet.current frame.kernel.noKvm entry.enter
    ag run only floor frame.kernel.socketAbsent staged.zombies
  have rank := entryRank ftellSpec_satisfies (limit:=0) (by exact Nat.le_refl _) pre entry.enter ag run only
  have popped {o rs} (post : ftellSpec.post a o rs) :
      Thread.ret image outer o = .next (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) o.values o.store []) :=
    retTo (i:=16) rfl ((ftellPost post).1.1.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  apply ReaderGame.weaken (b:=reserve+(callsBudget image "ftell" ftellSpec 0+1)) _ (by omega)
  apply callGame local_ checked (fun _ _ h => h.elim) (fun _ _ h => ⟨_,popped h⟩) _
    (y:=x) ⟨[],[],ins,logged,rank,frame.physical,frame.kernel⟩
  intro p z u o rs i y v interior _ _ _ post pop go agree run' only' phys ker
  cases (popped post).symm.trans pop
  have nx := rowPrefixNext interior.physical.1 (interior.physical.2.symm ▸ (step_next go).1)
  have pref := (List.prefix_append ds p).trans (List.prefix_append _ [.run i])
  have noEntry := walk.noEntry_next checkpointNoHeapClosure_excludesHeap interior (Decision.run i)
  have store := (running_relation agree run').store
  exact finish (ftellPost post)
    (rules.afterFtell l frame pre file rfl regs entry post pref nx.1 nx.2 noEntry store phys ker)
    agree run' only'
    (rules.afterFtellExtra l frame path pre file rfl regs entry post pref nx.1 nx.2 noEntry store phys ker)
    (rules.afterFtellSentinels l frame sent pre file rfl regs entry post pref nx.1 nx.2 noEntry store phys ker)

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
