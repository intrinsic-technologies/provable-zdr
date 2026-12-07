import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeBound

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Spec Llama2c.BuildTokenizer.Encode
open ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace DispatchScratchFree

private theorem visitStack (v : Visit) : ChatStack v.stack := by
  refine ⟨_,rfl,?_⟩
  intro fr mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_,_,_,rfl,.inl (by decide),True.intro⟩

/-- Expose every instruction source strictly before the transfer. Inside the
    block, advancing the cursor preserves its function, label and stack. -/
private theorem withinBlock {n t u} (steps : StepsN Img.image n t u)
    (fn : t.fn = "encode") (stack : ChatStack t.stack)
    (count : t.index+n ≤ ((Img.Fn.encode.ir Img.place_encode).counts t.label).length)
    (keeps : BodyKeeps t.cursor.body) (loc : ExpiryLocal Img.code t.cursor.body)
    (apart : Basic.Space.FilesApart t.cursor.store) (code : Code ["encode"]) :
    ∀ i z, i < n → StepsN Img.image i t z → Instruction z := by
  induction steps with
  | zero => intro i z lt; omega
  | @succ j t y u go tail ih =>
    intro i z lt prefix_
    cases prefix_ with
    | zero =>
      refine ⟨fn ▸ Or.inl (by decide : "encode" ∈ _),fn ▸ True.intro,stack,?_,keeps,loc,?_⟩
      · rw [fn]; decide
      · intro l x k ag run
        apply code.observe (u := t.withStore k) _ _ ag run
        · change t.fn ∈ ["encode"]; simp [fn]
        · change Certificates.ChatCode.ReachExt.chatReach t.fn t.label; rw [fn]; trivial
    | @succ i _ y' _ first rest =>
      cases Thread.Outcome.next.inj (first.symm.trans go)
      have lookup : Img.image.func t.fn = some (Img.Fn.encode.ir Img.place_encode) :=
        fn ▸ Prompt.Encode.encodeLookup
      have inside : t.index+1 < ((Img.Fn.encode.ir Img.place_encode).counts t.label).length := by omega
      rw [Thread.step_inside lookup inside] at go
      split at go
      · rename_i cursor moved
        cases go
        have files : Files t.cursor.store t.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
        have k := keeps.advance moved files
        exact ih fn stack (by change t.index+1+j ≤ ((Img.Fn.encode.ir Img.place_encode).counts t.label).length; omega) k.1
          (loc.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1 k.2.1 i _ (by omega) rest
      · cases go

private theorem currentPaid {l ds J fixed visits p x}
    (acct : Account l ds J fixed visits p x)
    (inv : HeapInv (heapEnv l) x.machine.external J) :
    ChatPaid l ds (ds ++ p) J fixed visits := by
  obtain ⟨q,turns,rfl,paid,gap⟩ := acct.anchor
  refine ⟨?_,acct.pages,acct.closed⟩
  rw [←List.append_assoc]
  apply paid.selected.travel gap
  rw [List.append_assoc,acct.machine]
  exact inv

private noncomputable abbrev freeEntry (w : Regs) (m : KernelData) (st : Frames) : Thread KernelData :=
  ⟨"free",0,0,⟨w,Img.Fn.free.b0 Img.place_free,m⟩,st⟩

private theorem releasePath {v m w st}
    (step : (block 21 Img.Fn.encode.b21 v m st).blockStep Img.image =
      .next (freeEntry w m st))
    (stack : ChatStack st) (apart : Basic.Space.FilesApart m) (code : Code ["encode"]) :
    Path (block 21 Img.Fn.encode.b21 v m st) (freeEntry w m st) := by
  have steps := StepsN.of_blockStep (F := Img.Fn.encode.ir Img.place_encode)
    Prompt.Encode.encodeLookup step
  obtain ⟨keeps,loc⟩ := code.bodies (fn := "encode") (b := 21)
    (by simp) (e := ⟨Img.Fn.encode.fn,Img.place_encode⟩) rfl True.intro
    (body := Img.Fn.encode.b21 Img.place_encode) rfl
  exact ⟨_,steps,withinBlock steps rfl stack (by
    change 0 + max 1 ((Img.Fn.encode.counts 21).length - 0) ≤ (Img.Fn.encode.counts 21).length
    decide) keeps loc apart code⟩

private theorem stackTop {l ds H t} (cut : CutState l .chat ds H) (ctx : Context l ds H t) :
    t.outer.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by
  let s := atPrefix l ds
  have slot : ChatSlot l H s := cut.extra
  have sp : t.outer.rsp = Alloc.sp (chatCaller s) - 8 :=
    ctx.ready.entry.passed.rsp.trans (congrArg (· - 8) ctx.ready.entry.stack)
  have addr : t.outer.rsp = (mainBase s + 968) - BitVec.ofNat 64 3360 := by
    rw [sp,chatCaller_sp_eq,BitVec.sub_sub]
    rfl
  rw [addr,slot.locals.heap.window.at_ (by decide : 3360 ≤ 32712)]
  have top := slot.locals.top
  omega

private theorem retimedArgs {c v w m k}
    (args : ReleaseArgs c v w m) (times : TimersExpired m k) : ReleaseArgs c v w k := by
  induction times with
  | refl => exact args
  | expire _ _ _ _ _ ih =>
    apply ih
    exact ⟨args.pointer,args.stack,args.saved,args.df,args.ret⟩

private theorem gate {l ds H t J ptr v m w p x}
    (cut : CutState l .chat ds H) (ctx : Context l ds H t)
    (data_ : ReleaseData (t.ec l ds H) (atPrefix l ds) J ptr v m)
    (args : ReleaseArgs t.outer v w m)
    (acct : Account l ds J (ChatCallSite.release.fixed (t.visits+1)) (t.visits+1) p x)
    (run : Running x l.tid (freeEntry w m t.stack)) : FreeGate l ds H p x := by
  let hc : HeapCall := ⟨⟨w,m⟩,heapEnv l,J,0x418078,encodeFreeKeep (atPrefix l ds)⟩
  let key : HeapEntryKey := ⟨ds ++ p,none,hc.call.ret⟩
  let inv : HeapInvocation := ⟨key,x,t.stack⟩
  let root : ChatRoot := ⟨inv,.release,hc,t.pos,t.visits+1⟩
  obtain ⟨g,ids,release,stored⟩ := data_
  have rel := running_relation acct.agrees run
  have mem : m = x.machine.external := rel.store
  have sp : word w 4 = reg x.machine .rsp := congrArg (Value.get 64)
    (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.free.live 0); decide +kernel)).2
  have floor : 0x401100 ≤ (reg x.machine .rsp).toNat := sp ▸ args.stack ▸ ctx.outerFloor
  have top : hc.call.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by
    change (word w 4).toNat + 8 ≤ _
    rw [args.stack]
    exact stackTop cut ctx
  have pre : (freeSpec replyRule).pre hc w x.machine.external := mem ▸ (release.heap w args).2.1
  have paid := currentPaid acct pre.1.inv
  have entered : Thread.enterFn Img.image "free" w x.machine.external inv.stack =
      some (freeEntry w m t.stack) := by rw [←mem]; rfl
  have opened := tailFreeStart hc.call inv.stack (acct.machine ▸ rel) pre.1.ret top
    acct.exhausted (acct.machine ▸ run.current) (acct.machine ▸ run.user)
  have live : inv.Live l key.entry x := by
    apply HeapInvocation.admits (free_stackBound replyRule) hc w _ pre entered acct.agrees run
      acct.phys.only floor acct.phys.kernel.socketAbsent acct.phys.noExternalZombie
      acct.exhausted acct.machine opened
    change (reg (atPrefix l (ds ++ p)) .rsp).toNat + 8 < 2^64
    rw [acct.machine,←sp]
    exact Nat.lt_of_le_of_lt top (by decide)
  refine ⟨t,J,ptr,v,m,w,root,ctx,⟨g,ids,release,by assumption⟩,args,rfl,rfl,rfl,rfl,rfl,
    ⟨acct.toPrefix,?_,rfl,rfl⟩⟩
  refine ⟨paid,⟨Nat.succ_pos _,Nat.succ_le_succ ctx.visits,ctx.pos⟩,rfl,rfl,?_,rfl,
    acct.machine,acct.phys,acct.agrees,floor,live,⟨_,entered,run⟩,pre,visitStack t,?_,?_⟩
  · intro bad; cases bad
  · constructor
    · intro eqn
      have bad : 2 = 1 := congrArg List.length eqn
      omega
    · intro bad; cases bad
  · intro bad; cases bad

end DispatchScratchFree

open DispatchScratchFree

/-- Follow the release tail jump and admit free on the scratch RET heap and pointer. -/
theorem dispatchScratchFree {l ds H} (cut : CutState l .chat ds H) (code : Code ["encode"])
    (transport : Transport l ds H) (timed : ReleaseTimers) : OpenFree l ds H := by
  rintro p x ⟨t,J,ptr,v,m,ctx,acct,data_,run⟩
  obtain ⟨g,ids,release,stored⟩ := data_
  obtain ⟨w,step,args⟩ := enterRelease t.outer v m t.stack release.stack
  have mem : m = x.machine.external := (running_relation acct.agrees run).store
  have path := releasePath (w := w) step (visitStack t) (mem ▸ acct.phys.kernel.filesApart) code
  have cap : paidPageCap (ChatCallSite.release.fixed (t.visits+1)) (t.visits+1) ≤ chatPageCap 512 := by
    have bound := Nat.lt_of_le_of_lt ctx.visits ctx.pos
    have fixed : ([512000,4608,256000].map Budget.need).sum ≤ 457 := by decide
    change beforeSamplerPages + ([512000,4608,256000].map Budget.need).sum + (t.visits+1)*24 ≤
      beforeSamplerPages + 457 + 512*24
    omega
  obtain ⟨live,here,advance⟩ := transport acct cap run path
    (fun eqn => (by decide : "encode" ≠ "free") (congrArg Thread.fn eqn))
  refine ⟨live,here,fun active => ⟨(advance active).1,fun before go eff => ?_⟩⟩
  apply Or.imp_right _ ((advance active).2 before go eff)
  rintro ⟨acct',entered,elapsed⟩
  exact gate cut ctx (timed ⟨g,ids,release,stored⟩ elapsed) (retimedArgs args elapsed) acct' entered

end ProvableZdr.Llama2c.Parts.Encode
