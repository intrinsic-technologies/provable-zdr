import ProvableZdr.Llama2c.Musl.Fmt.Print.StringVfprintfReturn
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfReturn

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

private theorem returnedSteps {t u o s N} (run : ExecWithin image N t o) (nil : t.stack=[])
    (ret : Thread.ret image s o=.next u) : StepsLe image (N+1) (t.withStack s) u := by
  obtain ⟨k,v,le,steps,last⟩ := run.under nil s
  exact ⟨k+1,by omega,steps.trans (.succ (last.trans ret) (.zero _))⟩

theorem snFlushEntry {c : PrintCall} {vf core : Call} {mid : Output}
    (a : SnCore c core) (links : SnReturnFrame c vf core) (sp : vf.rsp=stringBase c+808#64)
    (stream : Vfprintf.stream vf=stringFile (stringBase c))
    (fin : SnFinal (stringBase c) (output c).1 (payload c).length core mid.store) :
    SnFlushEntry vf mid.store ∧ Vfprintf.coreSlot vf=stringBase c+392#64 := by
  let B := stringBase c
  have fr : Region core.mem B 1328 := a.file.frame
  have low := fr.low
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [sp]; change _=stringBase c+400#64; bv_omega
  have slot : Vfprintf.coreSlot vf=B+392#64 := by unfold Vfprintf.coreSlot; rw [stack]; bv_omega
  have old : Vfprintf.oldBuffer vf=B+424#64 := by unfold Vfprintf.oldBuffer; rw [stack]; bv_omega
  have rd := fr.readAt 424 8 (by decide) (by decide)
  have safe := (bodyEffects (D:=(output c).1) (L:=(payload c).length) low).away fr a.file.out a.file.apart
    (x:=B+424#64) (r:=8) (.inl ⟨by sn_arith low,by sn_arith low⟩)
  obtain ⟨k,q,_,file⟩ := fin.file
  have rf := file.frame.sub 848 232 (by decide) (by decide)
  refine ⟨⟨stream ▸ ⟨rf.read,rf.write,rf.injective⟩,old ▸ fin.kept.readable rd,?_,stream ▸ file.write,
    slot ▸ file.frame.writeAt 392 8 (by decide) (by decide)⟩,slot⟩
  rw [old,fin.kept.load (n:=64) rd.1 safe,links.old]
  intro z; have eq := congrArg BitVec.toNat z; change (B+830#64).toNat=0 at eq; revert eq; sn_arith low

abbrev sprintfBound (c : PrintCall) := stringEmitCost c+2000

/-- The release sprintf executes within the stated bound, returns the full byte
count and C string, and writes only the destination and its scratch frame. -/
theorem sprintfWithin : SprintfObligation sprintfBound := by
  intro c args m pre
  obtain ⟨⟨rfl,rfl⟩,h⟩ := pre
  obtain ⟨d,vf,dry,core,u,save,file,ready,mode,lower,copy,child,bp,mem,dir,ent,path⟩ := sprintfToEmitCopy h []
  have df : core.args[22].get 1=0 := by rw [dir]; exact h.df
  obtain ⟨a,links⟩ := snCoreAt h save file ready mode lower copy child mem
  obtain ⟨mid,emit,abi,count,flag,fin,bytes⟩ := snEmitWithin h a df
  let s := [vsnprintfChildFrame,sprintfChildFrame]
  have pc : Thread.ret image (Vfprintf.frame 8 Vfprintf.OutputSite.temporary.pc::s) mid=
      .next (Vfprintf.block 8 Fn.vfprintf.b8 mid.values mid.store s) := by
    have accept : Frame.accepts (some ⟨64,Vfprintf.OutputSite.temporary.pc⟩) mid.tag=true := by
      rw [abi.1,links.pc]; decide
    unfold Vfprintf.frame; rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func Vfprintf.lookup]; rfl
  have body := returnedSteps emit rfl pc
  rw [Thread.enterFn_of_func lookupCore,Thread.enter_of_func lookupCore] at ent
  cases ent
  have first := path.trans body
  obtain ⟨fe,slot⟩ := snFlushEntry a links file.sp file.file fin
  obtain ⟨inner,fc,innerDF,route⟩ := snFlushRouteDF child bp abi fe s
  have flush := route ((snAt 0 Fn.sn_write.b0 inner.args inner.mem).withStack (Vfprintf.writeFrames s)) (by
    rw [Thread.enterFn_of_func lookupSnWrite,Thread.enter_of_func lookupSnWrite]; rfl)
  obtain ⟨k,q,sum,window⟩ := fin.file
  have input := (flushInput window fc file.file slot (by rw [innerDF,flag]; exact df)).1
  obtain ⟨after_,write,res⟩ := snWriteWithin input
  have post := flushResult window sum fc file.file slot bytes res
  obtain ⟨resume,live,lock,val⟩ := fc.resume fe.push res.abi s
  have cap : snCount inner=0 := by unfold snCount; rw [fc.count]; rfl
  have small := window.small
  have catchup := returnedSteps (write.mono (B':=412) (by rw [cap]; unfold Memcpy.bound; omega)) rfl resume
  obtain ⟨vo,vret,vabi,cstr,ax,stores⟩ := snVfReturn h a links file.sp file.file fin post live lock val count
  have vpc : vf.ret=vsnprintfPC := by unfold Call.ret; rw [file.sp]; exact ready.link
  have wrap := returnedSteps vret rfl (vsnprintfResume vabi vpc [sprintfChildFrame])
  have slots := a.slots.keep stores a.file.frame a.file.apart
  have room := a.file.frame.ofSpace stores.space
  obtain ⟨entryRoom,sp⟩ := h.geometry
  obtain ⟨original,spills⟩ := sprintfSlots save entryRoom sp
  have dpc : d.ret=sprintfPC := by unfold Call.ret; rw [save.sp]; exact original.link
  have dret : d.Returnable := ⟨save.sp ▸ (entryRoom.ofSpace spills.space).readAt 1096 8 (by decide) (by decide),
    dpc ▸ (by decide : sprintfPC.toNat<Memory.userLimit)⟩
  obtain ⟨no,nret,nabi,ne,nax⟩ := vsnprintfFinish file save.sp dret vabi
    (room.readAt 1096 8 (by decide) (by decide)) (slots.link.trans dpc.symm)
  have outer := returnedSteps nret rfl (sprintfResume nabi dpc [])
  obtain ⟨o,finish,cabi,oe,oax⟩ := sprintfFinish save sp h.returnable nabi
    (ne ▸ room.readAt 1320 8 (by decide) (by decide)) (ne ▸ slots.caller)
  have effect : KeptBytes c.mem vo.store [output c,scratch c] := by
    apply a.kept.absorb stores
    intro w hw; rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨output c,by simp,Nat.le_refl _,Nat.le_refl _,h.dst.low⟩
    · obtain rfl := List.mem_singleton.mp hw
      exact ⟨scratch c,by simp,Nat.le_refl _,by change (stringBase c).toNat+1080≤(stringBase c).toNat+1320; omega,by
        have lo := entryRoom.low; change (stringBase c).toNat+1320≤_; omega⟩
  have retStore := oe.trans ne
  refine ⟨_,o,?_,(((((first.trans flush).trans catchup).trans wrap).trans outer).exec finish).mono ?_,
    ⟨cabi,retStore ▸ cstr,oax.trans (nax.trans ax)⟩,retStore ▸ effect⟩
  · rw [Thread.enterFn_of_func lookupSprintf,Thread.enter_of_func lookupSprintf]; rfl
  · change 1450+(stringEmitCost c+1)+7+(412+1)+(28+1)+(4+1)+4≤stringEmitCost c+2000
    omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
