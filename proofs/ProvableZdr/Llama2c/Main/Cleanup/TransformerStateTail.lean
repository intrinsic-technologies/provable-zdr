import ProvableZdr.Llama2c.Main.Cleanup.TransformerMiddle
import ProvableZdr.Llama2c.Free.Tail

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem firstStateAddr (v : Regs) : Free.Owner.state.addr 0 v=word v 7 := by
  change word v 7+0=word v 7; exact BitVec.add_zero _

private theorem statePush (v : Regs) : Free.pushSP 0 v=word v 4-16 := rfl

private theorem stateAddr (b : BitVec 64) : b+216=b+968-752 := by bv_omega
private theorem stateSave (b : BitVec 64) : b-8-8=b+968-984 := by bv_omega
private theorem stateCall (b : BitVec 64) : b-8-16=b+968-992 := by bv_omega
private theorem saveSlot (b : BitVec 64) : b+968-984=b-16 := by bv_omega
private theorem callSlot (b : BitVec 64) : b+968-992=b-24 := by bv_omega
private theorem stateFirst (b : BitVec 64) : b+80+136=b+216 := by bv_omega
private theorem stateLast (b : BitVec 64) : b+80+256=b+336 := by bv_omega

private theorem savedFirst (v : Regs) (m : KernelData) :
    Free.saved 0 v m=memStore m (word v 4-8) (word v 3) := rfl

private theorem loadedFirst (m : KernelData) (v : Regs) (base : BitVec 64)
    (addr : Free.Owner.state.addr 0 v=base+968-752) (spill : word v 4-8=base+968-984)
    (low : (base+968-752).toNat+8≤Memory.userLimit)
    (apart : Apart m (base+968-752) 8 (base+968-984) 8) :
    memLoad (Free.saved 0 v m) (Free.Owner.state.addr 0 v) 64=memLoad m (base+216) 64 := by
  rw [savedFirst,addr,spill]
  exact (memLoad_memStore_apart_kernel (n:=64) m (word v 3) low apart).trans
    (congrArg (fun p => memLoad m p 64) (stateAddr base).symm)

theorem tailRoom {l J base keep outer m v}
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (bank : OrdinalBank outer v m) (sp : outer.rsp=base-8) : Readable m (word v 4) 8 := by
  have rsp := bank.footer.sp.trans sp
  have slot : word v 4=(base+968)-984 := by bv_omega
  rw [slot]; exact heap.window.readAt (k:=984) (by decide) (by decide)

theorem tailControls {k v m w outer} (bank : OrdinalBank outer v m)
    (fs : word outer.args 53=0x418078) (tail : Free.TailArgs k v m w) :
    word w 53=0x418078 ∧ w[22].get 1=0 :=
  ⟨(congrArg (Value.get 64) (tail.kept.get 53 (by decide) (by decide))).trans
    ((congrArg Prod.fst bank.footer.controls).trans fs),
    (congrArg (Value.get 1) (tail.kept.get 22 (by decide) (by decide))).trans bank.df⟩

/-- The outer destructor restores its caller's RBX and jumps into the
    embedded run-state destructor with main's original return still on the stack. -/
theorem enterState {l J base keep outer m v}
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (bank : OrdinalBank outer v m) (sp : outer.rsp=base-8)
    (obj : word outer.args 7=base+80) (stack : Free.Frames) :
    ∃ w, (Free.Owner.transformer.block 15 v m stack).blockStep Img.image=
      .ofOption (Thread.enterFn Img.image "free_run_state" w m stack) ∧
      Free.TailArgs .transformer v m w ∧ word w 7=base+216 ∧ word w 4=base-8 ∧
      word w 3=word outer.args 3 ∧ memLoad m (word w 4) 64=outer.ret := by
  obtain ⟨w,go,tail⟩ := Free.tail .transformer v m stack (tailRoom heap bank sp) (fun h => nomatch h)
  have rsp := tail.sp.trans bank.footer.sp
  refine ⟨w,go,tail,?_,rsp.trans sp,tail.bx.trans bank.footer.bx,rsp ▸ bank.footer.pc⟩
  rw [tail.ptr]
  change word v 3+136=base+216
  rw [bank.object,obj]; bv_omega

/-- After the descriptor close, the first run-state CALL saves RBX before
    loading the first state field and pushing its own return PC. -/
theorem firstStateCall {l s H J base m v keep} (res : Resources l s base)
    (built : Cleanup.Transformer l H s base) (stack : Free.Frames)
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (sp : word v 4=base-8) (obj : word v 7=base+216) (fs : word v 53=0x418078) (df : v[22].get 1=0)
    (words : BytesKept s.external m keep) (main : (base,976)∈keep)
    (allocs : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs 10)
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (992+freeScratch),freeScratch)) :
    let k := Free.Owner.state
    ∃ w, (k.block 0 v m stack).blockStep Img.image=.ofOption (Thread.enterFn Img.image "free" w (k.pushed 0 v m) (k.frames 0 stack)) ∧
      Free.Args k 0 v m w ∧ word w 7=transformerField s.external (base+80) 10 ∧
      (let d : Call := ⟨w,k.pushed 0 v m⟩
       Free.callee.pre ⟨d,heapEnv l,J,0x418078,protectedRanges base false keep⟩ d.args d.mem) := by
  let k := Free.Owner.state
  have address : k.addr 0 v=(base+968)-752 := (firstStateAddr v).trans (obj.trans (stateAddr base))
  have spill : word v 4-8=(base+968)-984 := by rw [sp]; exact stateSave base
  have push : Free.pushSP 0 v=(base+968)-992 := by rw [statePush,sp]; exact stateCall base
  have rd := heap.window.readAt (k:=752) (n:=8) (by decide) (by decide)
  have apart := heap.window.apartAt (k:=752) (k':=984) (n:=8) (n':=8) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have room : Free.Room k 0 v m :=
    ⟨fun _ => spill ▸ heap.window.writeAt (k:=984) (n:=8) (by decide) (by decide),
      address ▸ rd,push ▸ heap.window.writeAt (k:=992) (n:=8) (by decide) (by decide)⟩
  have source : transformerField s.external (base+80) 10=memLoad s.external (base+216) 64 := by
    change memLoad _ (base+80+136) 64=_
    rw [stateFirst base]
  have same : memLoad m (base+216) 64=memLoad s.external (base+216) 64 :=
    ByteFrame.keptLoad (off:=216) words main (by decide : 216+64/8≤976)
  have field := (loadedFirst m v base address spill rd.1 apart).trans (same.trans source.symm)
  have owned := nextOwned (i:=10) built (by decide)
  change transformerField s.external (base+80) 10=0 ∨ ∃ n,(transformerField s.external (base+80) 10,n)∈_ at owned
  rw [←allocs,←field] at owned
  obtain ⟨w,go,args⟩ := Free.enter k 0 (by decide : 0<Free.Owner.state.calls) v m stack room
  refine ⟨w,go,args,args.ptr.trans field,?_⟩
  exact ordinalPre res heap (by decide : 0<Free.Owner.state.calls) room args
    (fun _ => spill.trans (saveSlot base)) (push.trans (callSlot base)) fs df owned clear

/-- The sixteenth run-state release is a tail JMP. It uses main's saved RET and
    the last field of the original object, after the preceding 25 releases. -/
theorem lastStateFree {l s H J base keep m v outer} (res : Resources l s base)
    (built : Cleanup.Transformer l H s base) (stack : Free.Frames)
    (heap : HeapHere (heapEnv l) J 0x418078 keep m (base+968) 32712 56)
    (bank : OrdinalBank outer v m) (sp : outer.rsp=base-8) (obj : word outer.args 7=base+216)
    (fs : word outer.args 53=0x418078) (ret : outer.ret.toNat<Memory.userLimit)
    (words : BytesKept s.external m keep) (main : (base,976)∈keep)
    (allocs : J.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs 25)
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (976+freeScratch),freeScratch)) :
    ∃ w, (Free.Owner.state.block 15 v m stack).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "free" w m stack) ∧ Free.TailArgs .state v m w ∧
      word w 7=transformerField s.external (base+80) 25 ∧
      (let d : Call := ⟨w,m⟩
       Free.callee.pre ⟨d,heapEnv l,J,0x418078,protectedRanges base true keep⟩ d.args d.mem) := by
  have address : word v 3+120=base+336 := by rw [bank.object,obj]; bv_omega
  have rd : Readable m (word v 3+120) 8 := by
    rw [address,show base+336=base+968-632 by bv_omega]
    exact heap.window.readAt (k:=632) (n:=8) (by decide) (by decide)
  obtain ⟨w,go,args⟩ := Free.tail .state v m stack (tailRoom heap bank sp) (fun _ => rd)
  have source : transformerField s.external (base+80) 25=memLoad s.external (base+336) 64 := by
    change memLoad _ (base+80+256) 64=_
    rw [stateLast base]
  have arg : word w 7=transformerField s.external (base+80) 25 := by
    rw [args.ptr,source]
    change memLoad m (word v 3+120) 64=_
    rw [address]; exact ByteFrame.keptLoad (off:=336) words main (by decide : 336+64/8≤976)
  have own := nextOwned (i:=25) built (by decide)
  change transformerField s.external (base+80) 25=0 ∨ ∃ n,(transformerField s.external (base+80) 25,n)∈_ at own
  rw [←arg,←allocs] at own
  let d : Call := ⟨w,m⟩
  have rsp : d.rsp=outer.rsp := args.sp.trans bank.footer.sp
  have off : d.rsp=(base+968)-976 := rsp.trans (sp.trans (by bv_omega))
  have pc : d.ret=outer.ret := by change memLoad m (word w 4) 64=_; rw [args.sp,bank.footer.sp,bank.footer.pc]
  have ctl := tailControls bank fs args
  refine ⟨w,go,args,arg,innerFree (d:=d) res true (bankHere res heap true) off ⟨?_,?_⟩ ctl.1 ctl.2 own
    (scratchProtected heap.window true clear)⟩
  · rw [off]; exact heap.window.readAt (k:=976) (by decide) (by decide)
  · rw [pc]; exact ret

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
