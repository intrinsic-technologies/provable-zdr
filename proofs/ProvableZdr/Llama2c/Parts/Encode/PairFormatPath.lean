import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Format
import ProvableZdr.Llama2c.Parts.Encode.PairFormatPath.Tail

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace PairFormatPath

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.BuildTokenizerSampler
open Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Musl.Stdio Musl.Stdio.Formats Llama2c.BuildTokenizer.Encode Img.Fn.encode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem retOnly_vsn5 : retOnly (Fn.vsnprintf.b5 place_vsnprintf) = true := by decide +kernel
theorem retOnly_spr3 : retOnly (Fn.sprintf.b3 place_sprintf) = true := by decide +kernel

theorem pairPath (cert : Code names) (setup : FormatSetup) (emit : FormatEmit) (write : StringWrite) :
    FormatPath := by
  unfold FormatSetup at setup
  unfold FormatEmit at emit
  unfold StringWrite at write
  intro v m st a b stack ha hb room admits
  obtain ⟨w,site,args⟩ := enterPair v m st room
  let c := pairCall v w m a b
  have h : SprintfEntry c := admits w args
  let st' : List (Frame KernelData) := .call "encode" 9 (some ⟨64,0x404725⟩)::st
  have stack' : ChatStack st' := chatStack_cons (frameOk (by decide) _ _) stack
  -- encode Musl.Fmt.Print.block 8 enters sprintf
  have entered : Thread.enterFn Img.image "sprintf" w (pairPush v m) st'=
      some (sprintfAt 0 Fn.sprintf.b0 w (pairPush v m) st') := by
    rw [Thread.enterFn_of_func lookupSprintf,Thread.enter_of_func lookupSprintf]; rfl
  rw [entered] at site
  have p1 : Parts.Chat.NativeEncode.Path (Llama2c.BuildTokenizer.Encode.block 8 b8 v m st) (sprintfAt 0 Fn.sprintf.b0 c.args c.mem st') :=
    blockPath cert (by decide) encodeFn stack site
  -- sprintf and the dry pass reach the emitting core
  obtain ⟨d,vf,dry,core,u,save,file,ready,mode,lower,copy,child,bp,mem,dir,ent,p2⟩ :=
    setup (c := c) st' rfl h stack'
  rw [Thread.enterFn_of_func lookupCore,Thread.enter_of_func lookupCore] at ent
  cases ent
  have df : core.args[22].get 1=0 := by rw [dir]; exact h.df
  obtain ⟨sc,links⟩ := snCoreAt h save file ready mode lower copy child mem
  obtain ⟨mid,abi,count,flag,fin,bytes,emitPath⟩ := emit (c := c) rfl h sc df
  let s : List (Frame KernelData) := vsnprintfChildFrame::sprintfChildFrame::st'
  have stackS' : ChatStack (sprintfChildFrame::st') := chatStack_cons (frameOk (by decide) _ _) stack'
  have stackS : ChatStack s := chatStack_cons (frameOk (by decide) _ _) stackS'
  have stack0 : ChatStack (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::s) :=
    chatStack_cons (frameOk (by decide) _ _) stackS
  have pc : Thread.ret image (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::s) mid=
      .next (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s) := by
    have accept : Frame.accepts (some ⟨64,Vfprintf.OutputSite.temporary.pc⟩) mid.tag=true := by
      rw [abi.1,links.pc]; decide
    unfold Vfprintf.frame; rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func Vfprintf.lookup]; rfl
  have p3 := emitPath _ _ stack0 pc
  -- the final flush through sn_write
  obtain ⟨fe,slot⟩ := snFlushEntry sc links file.sp file.file fin
  obtain ⟨inner,fc,innerDF,p4⟩ := flushPath cert child bp abi fe stackS
  obtain ⟨k,q,sum,window⟩ := fin.file
  have input := (flushInput window fc file.file slot (by rw [innerDF,flag]; exact df)).1
  obtain ⟨after_,res,writePath⟩ := write input
  have post := flushResult window sum fc file.file slot bytes res
  obtain ⟨resume,live,lock,val⟩ := fc.resume fe.push res.abi s
  have stackW : ChatStack (Vfprintf.writeFrames s) := chatStack_cons (frameOk (by decide) _ _) stackS
  have p5 := writePath _ _ stackW resume
  -- vfprintf returns into vsnprintf
  obtain ⟨vo,vabi,cstr,ax,stores,vfPath⟩ := snVfReturnPath cert h sc links file.sp file.file fin post live lock val count
  have vpc : vf.ret=vsnprintfPC := by unfold Call.ret; rw [file.sp]; exact ready.link
  have p6 := vfPath _ _ stackS (vsnprintfResume vabi vpc (sprintfChildFrame::st'))
  -- vsnprintf and sprintf return
  have sl := sc.slots.keep stores sc.file.frame sc.file.apart
  have room' := sc.file.frame.ofSpace stores.space
  obtain ⟨entryRoom,sp⟩ := h.geometry
  obtain ⟨original,spills⟩ := sprintfSlots save entryRoom sp
  have dpc : d.ret=sprintfPC := by unfold Call.ret; rw [save.sp]; exact original.link
  have dret : d.Returnable := ⟨save.sp ▸ (entryRoom.ofSpace spills.space).readAt 1096 8 (by decide) (by decide),
    dpc ▸ (by decide : sprintfPC.toNat<Memory.userLimit)⟩
  obtain ⟨no,nret,nabi,ne,nax⟩ := vsnprintfFinish file save.sp dret vabi
    (room'.readAt 1096 8 (by decide) (by decide)) (sl.link.trans dpc.symm)
  have p7 := retPath cert (by decide) lookupVsnprintf nret stackS' (sprintfResume nabi dpc st')
    (isRet := retOnly_vsn5)
  obtain ⟨o,finish,cabi,oe,oax⟩ := sprintfFinish save sp h.returnable nabi
    (ne ▸ room'.readAt 1320 8 (by decide) (by decide)) (ne ▸ sl.caller)
  have tag : c.ret=0x404725 := by
    change memLoad (pairPush v m) (word w 4) 64=_
    rw [args.stack]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ room.guard
  have guard := cabi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) tag)
  have back : Thread.ret Img.image st' o=.next (Llama2c.BuildTokenizer.Encode.block 9 b9 o.values o.store st) := by
    rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func encodeFn]; rfl
  have p8 := retPath cert (by decide) lookupSprintf finish stack' back (isRet := retOnly_spr3)
  have whole : Parts.Chat.NativeEncode.Path (Llama2c.BuildTokenizer.Encode.block 8 b8 v m st) (Llama2c.BuildTokenizer.Encode.block 9 b9 o.values o.store st) :=
    join p1 (join p2 (join p3 (join p4 (join p5 (join p6 (join p7 p8))))))
  -- the sprintf post
  have effect : KeptBytes c.mem vo.store [output c,scratch c] := by
    apply sc.kept.absorb stores
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨output c,by simp,Nat.le_refl _,Nat.le_refl _,h.dst.low⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨scratch c,by simp,Nat.le_refl _,by change (stringBase c).toNat+1080≤(stringBase c).toNat+1320; omega,by
        have lo := entryRoom.low; change (stringBase c).toNat+1320≤_; omega⟩
  have retStore := oe.trans ne
  have result : SprintfResult c.format c.first c.second (output c).1 c.toCall o :=
    ⟨cabi,retStore ▸ cstr,oax.trans (nax.trans ax)⟩
  have kept : KeptBytes c.mem o.store [output c,scratch c] := retStore ▸ effect
  obtain ⟨n,steps,cov⟩ := whole
  have bytes' : CString o.store (word w 7) (Calls.Tokenizer.piece a++Calls.Tokenizer.piece b) := result.2.1
  exact ⟨w,o,⟨n,steps,cov⟩,args,result.1,
    Basic.Direction.steps Basic.Direction.frozen encodeFn (b:=8) rfl ⟨n,Nat.le_refl _,steps⟩,
    args.dst ▸ bytes',(KeptBytes.store m _ (0x404725:BitVec 64)).trans kept⟩

end PairFormatPath

/-- Join block 8, the pair-format call and wrapper returns at block 9. -/
theorem pairFormatPath (code : Code ["encode"]) (helpers : Code formatNames)
    (setup : FormatSetup) (emit : FormatEmit) (write : StringWrite) : FormatPath :=
  PairFormatPath.pairPath (PairFormatPath.combine code helpers) setup emit write

end ProvableZdr.Llama2c.Parts.Encode
