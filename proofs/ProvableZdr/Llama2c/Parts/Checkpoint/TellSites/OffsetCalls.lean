import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Stages

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng Mallocng.ScratchDepth.Interior
open Basic Llama2c.Calls Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.ReadCheckpoint.CheckpointClosure

set_option maxRecDepth 12000

theorem fseekPostTime {a o rs k}
    (post : Fseek.Public.Timer.spec.post a o rs) (time : TimersExpired o.store k) :
    Fseek.Public.Timer.spec.post a {o with store:=k} rs := by
  obtain ⟨⟨abi,ax,inner,tail,abi',ax',v,ch,eq,mid,child,call,late⟩,df⟩ := post
  exact ⟨⟨abi,ax,inner,tail,abi',ax',v,ch,eq,mid,child,call,timesTrans late time⟩,df⟩

theorem fseekPost {a o rs} (post : fseekSpec.post a o rs) : Fseek.Public.Timer.spec.post a o rs := by
  obtain ⟨nom,original,elapsed,eqn⟩ := post
  exact eqn ▸ fseekPostTime original elapsed

noncomputable abbrev fseekThread (v : Regs) (k : KernelData) : Thread KernelData :=
  ⟨"fseek",0,0,⟨v,Fn.fseek.b0 place_fseek,k⟩,frames 15 0x40206f []⟩

theorem enterFseek (v : Regs) (k : KernelData) :
    Thread.enterFn image "fseek" v k (frames 15 0x40206f []) = some (fseekThread v k) := by
  have found : image.func "fseek" = some (Fn.fseek.ir place_fseek) := rfl
  rw [Thread.enterFn_of_func found,Thread.enter_of_func found]; rfl

theorem fseekSegment {l ds0 H0 ds fp H x} (rules : LocalRules) {a : Fseek.Activation}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (fseekThread a.caller.args a.caller.mem))
    (only : OnlyTask x.machine l.tid)
    (ready : Fseek.Public.Timer.Ready a) (file : Fseek.fp a.caller = fp)
    (regs : ReaderCallEntry l ds0 a.caller.args) (pc : a.caller.ret = 0x40206f)
    (path : ReaderExtra l ds0 x.machine.external) (sent : ReaderSentinels l ds0 x.machine.external)
    (apart : ReaderPathApart l ds0 H)
    {stop : Pin}
    (finish : ∀ {now z o rs}, Fseek.Public.Timer.spec.post a o rs →
      ReaderFrame l ds0 H0 (.fileOpen fp H) now z.machine → Agrees instrs.lifting z →
      Running z l.tid (block 15 (Fn.read_checkpoint.b15 place_read_checkpoint) o.values o.store []) →
      OnlyTask z.machine l.tid → ReaderExtra l ds0 z.machine.external →
      ReaderSentinels l ds0 z.machine.external → stop l now) : Next l ds stop := by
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
  obtain ⟨n,segments⟩ := fseekSpec_satisfies.callSteps_mayFault pre entry.enter
  have steps := segments instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  have rank : ScopedRank l fseekSpec a outer (n+1) [] x := .running ag run only steps
  have popped {o rs} (post : fseekSpec.post a o rs) :
      Thread.ret image outer o = .next (block 15 (Fn.read_checkpoint.b15 place_read_checkpoint) o.values o.store []) :=
    retTo (i:=15) rfl ((fseekPost post).1.1.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  intro tail live
  suffices h : SiteFacts l ((ds ++ []) ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ []) ++ front) by
    simpa only [List.append_nil] using h
  refine replay local_ checked (fun _ _ h => h.elim) stop (fun _ _ h => ⟨_,popped h⟩)
      ?_ tail ins logged rank frame.physical frame.kernel (by simpa using live)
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

theorem ftellPostTime {a o rs k}
    (post : Ftell.Public.Timer.spec.post a o rs) (time : TimersExpired o.store k) :
    Ftell.Public.Timer.spec.post a {o with store:=k} rs := by
  obtain ⟨⟨abi,ax,inner,tail,abi',ax',v,ch,eq,mid,child,call,late⟩,df⟩ := post
  exact ⟨⟨abi,ax,inner,tail,abi',ax',v,ch,eq,mid,child,call,timesTrans late time⟩,df⟩

theorem ftellPost {a o rs} (post : ftellSpec.post a o rs) : Ftell.Public.Timer.spec.post a o rs := by
  obtain ⟨nom,original,elapsed,eqn⟩ := post
  exact eqn ▸ ftellPostTime original elapsed

noncomputable abbrev ftellThread (v : Regs) (k : KernelData) : Thread KernelData :=
  ⟨"ftell",0,0,⟨v,Fn.ftell.b0 place_ftell,k⟩,frames 16 0x402077 []⟩

theorem enterFtell (v : Regs) (k : KernelData) :
    Thread.enterFn image "ftell" v k (frames 16 0x402077 []) = some (ftellThread v k) := by
  have found : image.func "ftell" = some (Fn.ftell.ir place_ftell) := rfl
  rw [Thread.enterFn_of_func found,Thread.enter_of_func found]; rfl

theorem ftellSegment {l ds0 H0 ds fp H x} (rules : LocalRules) {a : Ftell.Activation}
    (frame : ReaderFrame l ds0 H0 (.fileOpen fp H) ds x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ftellThread a.caller.args a.caller.mem))
    (only : OnlyTask x.machine l.tid)
    (ready : Ftell.Public.Timer.Ready a) (file : Ftell.fp a.caller = fp)
    (regs : ReaderCallEntry l ds0 a.caller.args) (pc : a.caller.ret = 0x402077)
    (path : ReaderExtra l ds0 x.machine.external) (sent : ReaderSentinels l ds0 x.machine.external)

    {stop : Pin}
    (finish : ∀ {now z o rs}, Ftell.Public.Timer.spec.post a o rs →
      ReaderFrame l ds0 H0 (.fileOpen fp H) now z.machine → Agrees instrs.lifting z →
      Running z l.tid (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) o.values o.store []) →
      OnlyTask z.machine l.tid → ReaderExtra l ds0 z.machine.external →
      ReaderSentinels l ds0 z.machine.external → stop l now) : Next l ds stop := by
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
  obtain ⟨n,segments⟩ := ftellSpec_satisfies.callSteps_mayFault pre entry.enter
  have steps := segments instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  have rank : ScopedRank l ftellSpec a outer (n+1) [] x := .running ag run only steps
  have popped {o rs} (post : ftellSpec.post a o rs) :
      Thread.ret image outer o = .next (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) o.values o.store []) :=
    retTo (i:=16) rfl ((ftellPost post).1.1.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc))
  have ins : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa using AllocatorInterior.entryState (G:=instrs) (stack:=outer) frame.ex frame.at_
  have logged : NativeReplies l ds (ds ++ []) [] := by simp only [List.append_nil]; exact .start
  intro tail live
  suffices h : SiteFacts l ((ds ++ []) ++ tail) ∨ ∃ front rest, tail = front ++ rest ∧ stop l ((ds ++ []) ++ front) by
    simpa only [List.append_nil] using h
  refine replay local_ checked (fun _ _ h => h.elim) stop (fun _ _ h => ⟨_,popped h⟩)
      ?_ tail ins logged rank frame.physical frame.kernel (by simpa using live)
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
