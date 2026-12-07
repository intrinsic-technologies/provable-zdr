import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatPacket
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatCore
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatRegion

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Spec Composition Composition.CallLegs Llama2c.Main.Exit Mallocng
set_option maxRecDepth 10000

theorem checkpointOutputStart {l : Launch} {v s}
    (entry : DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v s) :
    Nonempty (CheckpointOutputStart v s.external) := by
  cases entry with
  | b25 common data align ro abovePath pathRead pathBytes =>
    obtain ⟨c,vf,t,u,args,mem,pc,rdx,file,fmt,started,front,entered,past,pr,steps⟩ :=
      checkpointFopenFormatter common data []
    obtain ⟨above,window,top⟩ := common.window
    have sp : c.rsp = slot v := args.2.2.2.2.1
    have push : KeptBytes s.external c.mem [(slot v,8)] := mem ▸ KeptBytes.store ..
    have win : Window c.mem c.rsp 2208 above := sp ▸ window.of_space push.space
    have child := past.child
    have fr : KeptBytes c.mem vf.mem (Print.writes c true) := child.memory ▸ Print.frame c true
    have whole := win.of_space fr.space
    have inner : Window vf.mem vf.rsp 1984 (above+224) := child.stack ▸ whole.lower (d:=224) (by decide)
    have vn : vf.rsp.toNat = c.rsp.toNat-224 := child.stack ▸ win.at_ (k:=224) (by decide)
    have floor : 0x419000 ≤ c.rsp.toNat-2208 := sp ▸ common.floor
    have lower : 0x419000 ≤ vf.rsp.toNat-1984 := by rw [vn,Nat.sub_sub]; exact floor
    have al : vf.rsp.toNat % 16 = 8 := by
      rw [vn,sp]; change (word v 4 - 8).toNat % 16 = 8 at align
      change ((word v 4 - 8).toNat-224)%16=8
      have := window.low; omega
    have roC := Parts.Checkpoint.ExitB24.imageAfterWrites ro push (by
      intro r member; obtain rfl := List.mem_singleton.mp member
      exact ⟨by change 0x415de8 ≤ (slot v).toNat; rw [←sp]; omega, common.push.1⟩)
    have roV := Parts.Checkpoint.ExitB24.imageAfterWrites roC fr (by
      intro r member; obtain ⟨n,lo,hi,len,addr⟩ := Parts.Checkpoint.ExitB24.printExplicitWrite member
      rw [addr,win.at_ (by omega)]; have := win.low; have := win.high; omega)
    let stack := Print.frames true (frames 26 0x402122 [])
    have dryRoom := Parts.Checkpoint.ExitB24.checkpointDryRoom child inner (by omega) al
    have inspect := Musl.Fmt.Print.inspectFacts .checkpoint dryRoom
      (fun _ h m _ => Parts.Checkpoint.ExitB24.checkpointDryMemory inner lower roV fmt h m)
    obtain ⟨u',o,d,z,en,dchild,md,_,parsed,live,drySpan⟩ := CheckpointFormatRegion.dryInspectedSpan inspect stack
    cases Option.some.inj (en.symm.trans entered)
    have frameDry := checkpointDryFrame inner dchild md parsed
    have hi : ∀ w∈([(slot v,8)]++Print.writes c true)++[(vf.rsp-808,808)],
        0x419000≤w.1.toNat ∧ w.1.toNat+w.2≤Memory.userLimit := by
      intro w hw
      rcases List.mem_append.mp hw with hs|hd
      · rcases List.mem_append.mp hs with hs|hs
        · obtain rfl := List.mem_singleton.mp hs
          exact ⟨by change 0x419000 ≤ (slot v).toNat; rw [←sp]; omega,common.push.1⟩
        · obtain ⟨n,lo,hi,len,addr⟩ := Parts.Checkpoint.ExitB24.printExplicitWrite hs
          rw [addr,win.at_ (by omega)]; have := win.low; have := win.high; omega
      · obtain rfl := List.mem_singleton.mp hd
        change 0x419000≤(vf.rsp-808).toNat ∧ (vf.rsp-808).toNat+808≤_
        rw [show (vf.rsp-808).toNat=vf.rsp.toNat-808 from inner.at_ (k:=808) (by decide)]
        have := inner.high; omega
    have allWrites := (push.trans fr).trans frameDry.1
    have rep : FileRep o.store (Vfprintf.stream vf) .stderr := by
      rw [show Vfprintf.stream vf=stderr from file]
      apply diagnosticKeepFile data.table.stderr (fileAccessOf data.table.stderr window.injective) allWrites
      intro w hw; obtain ⟨lo,high⟩ := hi w hw
      exact window.injective.apart high (by decide) (.inr (Nat.le_trans (by decide) lo))
    have room := checkpointOrientation (inner.of_space frameDry.1.space) lower file rep frameDry.2
    obtain ⟨core,u,cc,lock,store,hit,fresh⟩ := CheckpointFormatRegion.freshRouteSpan live room stack
    have prefix_ := ((front.trans (CheckpointFormatRegion.wrapperSpan past _ started en)).trans drySpan).trans fresh
    rw [Thread.enterFn_of_func Vfprintf.coreLookup,Thread.enter_of_func Vfprintf.coreLookup] at hit
    obtain rfl := Option.some.inj hit
    have df := ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen ReadCheckpoint.lookup (b:=25) rfl
      (CheckpointFormatRegion.spanStepsLe prefix_)
    have coreDf := (congrArg (Value.get 1) df).trans data.df
    let p := word v 5
    have before : memLoad c.mem p 64 = memLoad s.external p 64 := by
      apply push.load_disj window.injective pathRead.1
      intro r member; obtain rfl := List.mem_singleton.mp member
      exact ⟨common.push.1,.inr abovePath⟩
    have pathLo : c.rsp.toNat ≤ p.toNat := by rw [sp]; exact Nat.le_trans (Nat.le_add_right ..) abovePath
    have space := fr.space.trans push.space
    have bytes : PathBytes (Memory.space vf.mem) vf.mem.backing p false :=
      space.symm ▸ pathBytes.ofLoad (k₀:=s.external) rfl space ((Parts.Checkpoint.ExitB24.childUpperWord child win pathLo pathRead.1).trans before)
    obtain ⟨facts,ret⟩ := checkpointFormatCore past pr inner lower al file fmt roV rdx
      (by omega : vf.rsp.toNat≤p.toNat) (Musl.Stdio.Exit.readableOfSpace space pathRead) bytes
      dchild md parsed rep room cc store coreDf
    exact ⟨⟨c,vf,d,o,core,above,win.shrink (Nat.le_refl _) top,args,mem,pc,pr,past,file,inner,lower,dchild,md,parsed,rep,room,cc,lock,store,
      facts,ret,prefix_⟩⟩

open Musl.Fmt.Print Llama2c.Main.Exit.Trace Musl.Stdio.WriteRequest

theorem checkpointWritePacket {v m} (h : CheckpointOutputStart v m) : Nonempty (CheckpointWritePacket h) := by
  let callerFrames := Musl.Stdio.Print.frames true (frames 26 0x402122 [])
  obtain ⟨mid,run,done_,fin,bytes⟩ := checkpointEmitWithin h.memory h.ret
  have en : Thread.enterFn image "printf_core" h.core.args h.core.mem []=
      some (Musl.Fmt.Print.block 0 Fn.printf_core.b0 h.core.args h.core.mem) := by
    rw [Thread.enterFn_of_func Vfprintf.coreLookup]; rfl
  have back := Vfprintf.outputResume .temporary h.child h.mem h.room.link done_.1 callerFrames
  have emit := CheckpointFormatRegion.reflectCall run (NativeRegion.atFunction en (by decide) trivial) rfl back
  have room := h.flushEntry.afterEmit (by bv_omega : h.vf.rsp=(h.vf.rsp-808)+808#64) fin
  obtain ⟨writer,flush,route⟩ := CheckpointFormatRegion.flushRouteSpan h.child h.lock done_.1 room.call callerFrames
  have input := (room.writerInput flush).1
  obtain ⟨b0,w,a,enter,steps,sys,req⟩ := WriteRequest.request writer input []
  have entered : Thread.enterFn image "__stdio_write" writer.args writer.mem checkpointWriteStack=
      some (b0.withStack checkpointWriteStack) := by
    rw [Thread.enterFn_stack (stack:=[]) checkpointWriteStack,enter]; rfl
  have prefix_ := Llama2c.BuildTokenizer.Machine.FwritexRegion.reflectPrefix (NativeRegion.atFunction enter (by decide) trivial)
    (Thread.enterFn_stack_eq enter) steps checkpointWriteStack
  have walk : Span 30 (b0.withStack checkpointWriteStack)
      (WriteRequest.block 11 Fn.__stdio_write.b11 w (prepared writer) checkpointWriteStack) := by
    simpa only [List.nil_append,Thread.withStack] using prefix_
  refine ⟨⟨mid,writer,w,a,fin,bytes,room,flush,input,
    h.path.trans (emit.trans ((route _ entered).trans walk)),?_,req⟩⟩
  rw [Thread.blockStep_enter WriteRequest.lookup,Fn.__stdio_write.b11_eval,Thread.transfer_call_sys] at sys ⊢
  cases sys; rfl

end ProvableZdr.Llama2c.ReadCheckpoint
