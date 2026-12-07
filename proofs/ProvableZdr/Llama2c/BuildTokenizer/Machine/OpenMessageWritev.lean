import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessage
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenPrepared

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print Llama2c.Calls Mallocng Img

set_option maxRecDepth 6000 in
/-- On a null fopen return, the native fprintf formats the retained path and
    reaches stderr's writev with the seventeen diagnostic bytes. The flush
    witness ties the callback to the vfprintf frame that will resume it. The return slots and the address of
    the live temporary buffer are available at the callback. -/
theorem openMessageWritevFramed (caller : Call) (x : Regs) (o : Build.Out) (outer : Build.Frames)
    (stack : word x 4=caller.rsp-1048) (win : Window o.store caller.rsp 32712 56)
    (align : caller.rsp.toNat%16=8) (floor : 0x419000≤caller.rsp.toNat-32712)
    (above : caller.rsp.toNat+56≤(word x 3).toNat) (path : ProvableZdr.Llama2c.CString o.store (word x 3) (ascii "/t"))
    (rep : FileRep o.store stderr .stderr) (ro : RodataAtLaunch o.store)
    (reference : Readable o.store 0x416fc0 8) (global : memLoad o.store 0x416fc0 64=stderr)
    (df : x[22].get 1=0) :
    ∃ p vf mid inner u, Print.Entry p ∧ Print.Arrived p true vf ∧ p.ret=0x404525 ∧
      p.rsp=Build.slot x ∧ p.mem=Build.pushed x o.store 0x404525 ∧
      RegistersKeptBut [0,2,4,6,7] x p.args ∧
      Build.OpenFlush vf mid.store ∧ Vfprintf.FlushAt vf mid inner ∧ word mid.values 0=17 ∧
      Build.openPending stderr mid.store=ascii "couldn't load /t\n" ∧
      Build.OpenWritevFor inner u (Print.frames true (Build.frames 25 0x404525 outer)) (ascii "couldn't load /t\n") ∧
      StepsLe image 16348 (Build.block 24 Fn.build_tokenizer.b24 x o.store outer) u ∧
      WriteRequest.base inner=Vfprintf.scratchBuffer vf ∧
      Window mid.store p.rsp 2208 8 ∧ Vfprintf.Footer vf mid.store ∧
      memLoad mid.store p.rsp 64=p.ret ∧ Writable code mid.store p.rsp 8 ∧ OpenPrepared o.store vf mid.store := by
  let frames := Print.frames true (Build.frames 25 0x404525 outer)
  have small : Window o.store (word x 4) 232 8 := stack ▸
    (win.lower (d:=1048) (by decide)).shrink (by decide) (by decide)
  obtain ⟨p,vf,start,entry,past,pm,pslot,ret,vararg,kept,file,fmt,_,enter,arrive⟩ :=
    openMessageArrival x o.store outer small reference global
  change Vfprintf.stream vf=stderr at file
  have guard : Build.slot x=caller.rsp-1056 := by unfold Build.slot; rw [stack]; bv_omega
  have sp := pslot.trans guard
  have fr : KeptBytes o.store p.mem [(Build.slot x,8)] := pm ▸ KeptBytes.store _ _ _
  have pw := win.of_space fr.space
  have rop := Build.rodataAfterWrites ro fr (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    have loc : (Build.slot x).toNat=caller.rsp.toNat-1056 := guard ▸ win.at_ (k:=1056) (by decide)
    dsimp only; rw [loc]; have := win.low; have := win.high; omega)
  have inspect := Build.openInspectFacts past fmt sp pw align floor rop
  obtain ⟨start',checked,d,z,enter',dry,dmem,_,done_,live,checkedRun⟩ := inspected .tokenizer inspect frames
  have room := Build.openAfterInspection past pm sp guard pw floor file rep dry dmem done_
  obtain ⟨core,t,child,bp,mem,hit,coreRun⟩ := Vfprintf.freshRoute .temporary live room frames
  have run : StepsLe image 1353 (Build.block 24 Fn.build_tokenizer.b24 x o.store outer) t :=
    (arrive.trans (Option.some.inj (enter'.symm.trans enter) ▸ checkedRun)).trans coreRun
  have coreDf : core.args[22].get 1=0 := by
    have atCore := hit
    rw [Thread.enterFn_of_func lookupCore,Thread.enter_of_func lookupCore] at atCore
    obtain rfl := Option.some.inj atCore
    rw [ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Build.lookup (b:=24) rfl run]
    exact df
  have M := Build.openCoreMemoryAt ro guard floor past pm sp pw dry dmem done_ child mem file
  have stringAt := Build.pathAtCoreFrom M path (Nat.le_trans (Nat.le_add_right _ 56) above) guard past pm sp pw file dry dmem done_ mem
  have facts := Build.openCoreFactsAt (requireQuiet:=false) M guard rep align (Nat.le_trans (Nat.le_add_right _ 56) above) trivial past pm sp pw
    vararg file fmt dry dmem done_ child mem coreDf stringAt
  have original := Build.openRenderEntry past sp pw floor file dmem done_ child mem room (Build.openOutputBody facts)
  let a := {Build.openRenderFor false vf core (word x 3) with
    result := ErrFinal (requireQuiet:=false) (caller.rsp-2088#64) 17 core}
  have ready : EmitEntry .tokenizer a := by
    refine ⟨original.types,original.bind,original.ret,original.room,?_⟩
    intro k saved kept fp va
    exact ⟨(original.body k saved kept fp va).1,
      Build.openOutputBodyWith facts (fun _ fin => fin) k saved kept fp va⟩
  have cs : Vfprintf.coreSlot vf=caller.rsp-BitVec.ofNat 64 1696 := by
    unfold Vfprintf.coreSlot Vfprintf.base; rw [past.child.stack]
    change p.rsp-224#64-408-8=_; rw [sp]; bv_omega
  have upper : (Vfprintf.coreSlot vf).toNat+200≤Memory.userLimit := by
    rw [cs,win.at_ (k:=1696) (by decide)]; have := win.low; have := win.high; omega
  obtain ⟨mid,u,inner,flush,_,value,result,emitted,request,steps⟩ :=
    Build.openEmitWritevFor (a:=a) upper ready rfl child bp mem room (fun _ fin => facts.flush.afterEmit facts.vsp fin) frames hit
  have clear : clearFile a.file mid.store := by
    change clearFile (word core.args 7) mid.store
    rw [facts.stream]; exact result.file.clear
  have bytes := emitted clear
  change Build.openPending (word core.args 7) mid.store=Build.openPending (word core.args 7) core.mem++_ at bytes
  have empty : Build.openPending (Vfprintf.stream vf) core.mem=[] := by
    unfold Build.openPending; rw [mem,Vfprintf.freshDrained room]; rfl
  rw [child.file,empty,file,List.nil_append] at bytes
  have amt : pending mid.store (Vfprintf.stream vf)=17 := by
    rw [file]
    have len : (Build.openPending stderr mid.store).length=pending mid.store stderr := List.length_ofFn
    exact len.symm.trans ((congrArg List.length bytes).trans (by decide +kernel))
  have sys := request (by omega)
  rw [file,bytes] at sys
  have cost : Build.openEmitCostFor a=14957 := Build.renderCostFor vf core (word x 3)
  rw [cost] at steps
  have flushRoom := facts.flush.afterEmit facts.vsp result
  have liveBuffer := openMessageBuffer facts.vsp flushRoom flush result
  obtain ⟨window,footer,wordAt,write⟩ := openMessageSaved entry past sp M file dry dmem done_ mem result
  exact ⟨p,vf,mid,inner,u,entry,past,ret,pslot,pm,kept,flushRoom,flush,value,bytes,sys,run.trans steps,liveBuffer,
    window,footer,wordAt,write,
    openPrepared past pm guard sp pw floor file rep dry dmem done_ mem room facts.flush result⟩

theorem openMessageWritevWithFooter (caller : Call) (x : Regs) (o : Build.Out) (outer : Build.Frames)
    (stack : word x 4=caller.rsp-1048) (win : Window o.store caller.rsp 32712 56)
    (align : caller.rsp.toNat%16=8) (floor : 0x419000≤caller.rsp.toNat-32712)
    (above : caller.rsp.toNat+56≤(word x 3).toNat) (path : ProvableZdr.Llama2c.CString o.store (word x 3) (ascii "/t"))
    (rep : FileRep o.store stderr .stderr) (ro : RodataAtLaunch o.store)
    (reference : Readable o.store 0x416fc0 8) (global : memLoad o.store 0x416fc0 64=stderr)
    (df : x[22].get 1=0) :
    ∃ p vf mid inner u, Print.Entry p ∧ Print.Arrived p true vf ∧ p.ret=0x404525 ∧
      p.rsp=Build.slot x ∧ p.mem=Build.pushed x o.store 0x404525 ∧
      RegistersKeptBut [0,2,4,6,7] x p.args ∧
      Build.OpenFlush vf mid.store ∧ Vfprintf.FlushAt vf mid inner ∧ word mid.values 0=17 ∧
      Build.openPending stderr mid.store=ascii "couldn't load /t\n" ∧
      Build.OpenWritevFor inner u (Print.frames true (Build.frames 25 0x404525 outer)) (ascii "couldn't load /t\n") ∧
      StepsLe image 16348 (Build.block 24 Fn.build_tokenizer.b24 x o.store outer) u ∧
      WriteRequest.base inner=Vfprintf.scratchBuffer vf ∧
      Window mid.store p.rsp 2208 8 ∧ Vfprintf.Footer vf mid.store ∧
      memLoad mid.store p.rsp 64=p.ret ∧ Writable code mid.store p.rsp 8 := by
  obtain ⟨p,vf,mid,inner,u,entry,past,pc,sp,mem,regs,room,flush,value,bytes,packet,steps,buffer,window,footer,wordAt,write,_⟩ :=
    openMessageWritevFramed caller x o outer stack win align floor above path rep ro reference global df
  exact ⟨p,vf,mid,inner,u,entry,past,pc,sp,mem,regs,room,flush,value,bytes,packet,steps,buffer,window,footer,wordAt,write⟩

set_option maxRecDepth 6000 in
/-- On a null fopen return, the native fprintf formats the retained path and
    reaches stderr's writev with the seventeen diagnostic bytes. The flush
    witness ties the callback to the vfprintf frame that will resume it. -/
theorem openMessageWritev (caller : Call) (x : Regs) (o : Build.Out) (outer : Build.Frames)
    (stack : word x 4=caller.rsp-1048) (win : Window o.store caller.rsp 32712 56)
    (align : caller.rsp.toNat%16=8) (floor : 0x419000≤caller.rsp.toNat-32712)
    (above : caller.rsp.toNat+56≤(word x 3).toNat) (path : ProvableZdr.Llama2c.CString o.store (word x 3) (ascii "/t"))
    (rep : FileRep o.store stderr .stderr) (ro : RodataAtLaunch o.store)
    (reference : Readable o.store 0x416fc0 8) (global : memLoad o.store 0x416fc0 64=stderr)
    (df : x[22].get 1=0) :
    ∃ p vf mid inner u, Print.Entry p ∧ Print.Arrived p true vf ∧ p.ret=0x404525 ∧
      p.rsp=Build.slot x ∧ p.mem=Build.pushed x o.store 0x404525 ∧
      RegistersKeptBut [0,2,4,6,7] x p.args ∧
      Build.OpenFlush vf mid.store ∧ Vfprintf.FlushAt vf mid inner ∧ word mid.values 0=17 ∧
      Build.openPending stderr mid.store=ascii "couldn't load /t\n" ∧
      Build.OpenWritevFor inner u (Print.frames true (Build.frames 25 0x404525 outer)) (ascii "couldn't load /t\n") ∧
      StepsLe image 16348 (Build.block 24 Fn.build_tokenizer.b24 x o.store outer) u := by
  obtain ⟨p,vf,mid,inner,u,entry,past,ret,ps,pm,kept,room,flush,num,bytes,packet,steps,_⟩ :=
    openMessageWritevWithFooter caller x o outer stack win align floor above path rep ro reference global df
  exact ⟨p,vf,mid,inner,u,entry,past,ret,ps,pm,kept,room,flush,num,bytes,packet,steps⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
