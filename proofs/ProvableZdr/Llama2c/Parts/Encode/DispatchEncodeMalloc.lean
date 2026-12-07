import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

import ProvableZdr.Mallocng.ScratchDepth.Interior.MallocBound

namespace ProvableZdr.Llama2c.Parts.Encode

open LinuxUser Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUserProofs LinuxUserProofs.VM Spec Llama2c.BuildTokenizer.Encode
open ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace DispatchEncodeMalloc

private theorem visitStack (v : Visit) : ChatStack v.stack := by
  refine ⟨_,rfl,?_⟩
  intro fr mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_,_,_,rfl,.inl (by decide),True.intro⟩

private theorem framesStack (a : Allocation) (v : Visit) :
    ChatStack (EncodeNative.frames a v.stack) := by
  obtain ⟨frames,eqn,labels⟩ := visitStack v
  refine ⟨_ :: frames, congrArg (_ :: ·) eqn, ?_⟩
  intro fr mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact ⟨_,_,_,rfl,.inl (by decide),True.intro⟩
  · exact labels fr h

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

private theorem setupPath {a : Allocation} {c w st}
    (step : (block a.label a.body c.args c.mem st).blockStep Img.image =
      .next (EncodeNative.mallocAt a c w st))
    (stack : ChatStack st) (apart : Basic.Space.FilesApart c.mem) (code : Code ["encode"]) :
    Path (block a.label a.body c.args c.mem st) (EncodeNative.mallocAt a c w st) := by
  have steps := StepsN.of_blockStep (F := Img.Fn.encode.ir Img.place_encode)
    Prompt.Encode.encodeLookup step
  obtain ⟨keeps,loc⟩ := code.bodies (fn := "encode") (b := a.label)
    (by simp) (e := ⟨Img.Fn.encode.fn,Img.place_encode⟩) rfl True.intro
    (body := a.body Img.place_encode) (by cases a <;> rfl)
  exact ⟨_,steps,withinBlock steps rfl stack (by change 0 + max 1 ((Img.Fn.encode.counts a.label).length - 0) ≤ (Img.Fn.encode.counts a.label).length; cases a <;> decide) keeps loc apart code⟩

private theorem beforeWrite {n : Nat} {p : BitVec 64} {v : BitVec n} {start finish : KernelData}
    (elapsed : TimersExpired start finish) :
    ∀ m, start = memStore m p v → ∃ k, TimersExpired m k ∧ finish = memStore k p v := by
  induction elapsed with
  | refl => rintro m rfl; exact ⟨m,.refl _,rfl⟩
  | @expire now stop file desc st dl tm found target armed rest ih =>
    rintro m rfl
    have files : (memStore m p v).openFiles = m.openFiles := by
      obtain ⟨_,eq⟩ := (KeptBytes.store m p v).eq
      rw [eq]
    obtain ⟨k,h,eq⟩ := ih (expiredKernel m file st dl tm) (memStore_expiredKernel ..).symm
    exact ⟨k,.expire tm (files ▸ found) target armed h,eq⟩

private theorem beforeCall {a : Allocation} {c w m}
    (times : TimersExpired (a.child c w).mem m) :
    ∃ k, TimersExpired c.mem k ∧ m = (a.child ⟨c.args,k⟩ w).mem := by
  obtain ⟨k,h,eq⟩ := beforeWrite times (a.prepared c) rfl
  cases a with
  | scratch => exact ⟨k,h,eq⟩
  | index =>
    obtain ⟨k',h',eq'⟩ := beforeWrite h c.mem rfl
    exact ⟨k',h',eq.trans (congrArg (fun m => memStore m _ _) eq')⟩

private theorem stackTop {l ds H a p x args m st}
    (start : EncodeBlockAt l ds H a p x)
    (run : Running x l.tid (block a.label a.body args m st)) :
    (word args 4 - 8).toNat + 8 ≤ AddressSpace.userAddressLimit := by
  obtain ⟨_,_,_,_,_,_,c,_,_,_,_,_,_,_,_,ck,_,_,_,_,_,sp,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actual⟩ := start
  have eqn : c.args = args := by
    apply Vector.toArray_inj.mp
    exact congrArg (fun t : Thread KernelData => t.cursor.scope.toArray)
      (Position.user.inj (Option.some.inj (actual.position.symm.trans run.position)))
  have addr : word args 4 - 8 = (mainBase (atPrefix l ds) + 968) - 3456 := by
    rw [←eqn,show word c.args 4 = c.rsp from rfl,sp,BitVec.sub_sub]; rfl
  rw [addr]
  have natAddr : ((mainBase (atPrefix l ds) + 968) - 3456).toNat =
      (mainBase (atPrefix l ds) + 968).toNat - 3456 := ck.persistent.window.at_ (by decide : 3456 ≤ 32712)
  rw [natAddr]
  have top := ck.persistent.top
  omega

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

private theorem gate {l ds H v J a p x c w}
    (ctx : Context l ds H v) (zero : a = .index → v.visits = 0)
    (acct : Account l ds J ((mallocSite a).fixed v.visits) v.visits p x)
    (typed : SelectedEncode.Malloc l (atPrefix l ds) J a c (After a l ds H v))
    (args : AllocArgs a c w) (floor : 0x401100 ≤ (c.rsp - 8).toNat)
    (top : (c.rsp - 8).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (run : Running x l.tid (EncodeNative.mallocAt a c w v.stack)) :
    MallocGate a l ds H p x := by
  let hc := SelectedEncode.mallocCall l (atPrefix l ds) J (a.child c w)
  let t := EncodeNative.mallocAt a c w v.stack
  let key : HeapEntryKey := ⟨ds ++ p,some a.size.toNat,a.guard⟩
  let inv : HeapInvocation := ⟨key,x,EncodeNative.frames a v.stack⟩
  let r : ChatRoot := ⟨inv,mallocSite a,hc,v.pos,v.visits⟩
  have rel := running_relation acct.agrees run
  have mem : hc.call.mem = x.machine.external := rel.store
  have sp : word w 4 = reg x.machine .rsp := congrArg (Value.get 64)
    (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have physicalFloor : 0x401100 ≤ (reg x.machine .rsp).toNat := sp ▸ args.sp ▸ floor
  have pre : (mallocSpec replyRule).pre hc w x.machine.external := mem ▸ (typed.heap w args).1
  have paid := currentPaid acct pre.1.inv
  have entered : Thread.enterFn Img.image "malloc" w x.machine.external inv.stack = some t := by
    rw [←mem]; rfl
  have ret := pre.1.ret
  have rootRel := acct.machine ▸ rel
  have opened := encodeMallocStart a rootRel typed.room args ret (show (word w 4).toNat + 8 ≤ _ from args.sp ▸ top)
    acct.exhausted (acct.machine ▸ run.current) (acct.machine ▸ run.user)
  have live : inv.Live l key.entry x := by
    apply HeapInvocation.admits (malloc_stackBound replyRule) hc w t pre entered acct.agrees run
      acct.phys.only physicalFloor acct.phys.kernel.socketAbsent acct.phys.noExternalZombie
      acct.exhausted acct.machine opened
    change (reg (atPrefix l (ds ++ p)) .rsp).toNat + 8 < 2^64
    rw [acct.machine,←sp,args.sp]
    exact Nat.lt_of_le_of_lt top (by decide)
  refine ⟨v,J,c,w,r,ctx,zero,args,typed,rfl,rfl,rfl,rfl,rfl,⟨acct.toPrefix,?_,rfl,rfl⟩⟩
  refine ⟨paid,?_,rfl,?_,?_,(a.returnWord typed.room args).symm,acct.machine,acct.phys,
    acct.agrees,physicalFloor,live,?_,?_,framesStack a v,?_,?_⟩
  · cases a with
    | scratch => exact ⟨ctx.visits,ctx.pos⟩
    | index => exact ⟨ctx.pos,zero rfl⟩
  · cases a <;> rfl
  · intro _
    change (mallocSite a).request = some (word w 7).toNat
    rw [args.bytes]; cases a <;> rfl
  · exact ⟨t,by cases a <;> exact entered,run⟩
  · cases a <;> exact pre
  · constructor
    · intro eqn
      have bad : 3 = 1 := congrArg List.length eqn
      omega
    · cases a <;> intro eqn <;> cases eqn
  · cases a <;> intro eqn <;> cases eqn

end DispatchEncodeMalloc

open DispatchEncodeMalloc

/-- Open the admitted malloc invocation at the exact positive call-setup prefix. -/
theorem dispatchEncodeMalloc {l ds H} (selected : SelectMalloc l ds H)
    (transport : Transport l ds H) (code : Code ["encode"]) : Dispatch l ds H := by
  intro a p x start
  obtain ⟨v,J,c,ctx,zero,acct,run,floor,choose⟩ := selected a start
  have top := stackTop start run
  have room := (choose c.mem (.refl _)).room
  obtain ⟨w,step,args⟩ := enterMalloc a c v.stack room
  have store : c.mem = x.machine.external := (running_relation acct.agrees run).store
  have path := setupPath (a := a) (c := c) (w := w) step (visitStack v)
    (store ▸ acct.phys.kernel.filesApart) code
  have cap : paidPageCap ((mallocSite a).fixed v.visits) v.visits ≤ chatPageCap 512 := by
    have bd := Nat.le_trans ctx.visits (Nat.le_of_lt ctx.pos)
    have fixed : (((mallocSite a).fixed v.visits).map Budget.need).sum ≤ 457 := by
      cases a <;> first | exact (by decide : ([512000,4608,256000].map Budget.need).sum ≤ 457) | exact (by decide : ([4608,256000].map Budget.need).sum ≤ 457)
    change beforeSamplerPages + _ + v.visits * 24 ≤ beforeSamplerPages + 457 + 512 * 24
    all_goals omega
  obtain ⟨live,here,advance⟩ := transport acct cap run path
    (fun h => (by decide : "encode" ≠ "malloc") (congrArg Thread.fn h))
  refine ⟨live,here,fun active => ⟨(advance active).1,fun before go eff => ?_⟩⟩
  apply Or.imp_right _ ((advance active).2 before go eff)
  rintro ⟨acct',atMalloc,times⟩
  obtain ⟨k,elapsed,eqn⟩ := beforeCall (c := c) (a := a) (w := w) times
  let c' : Call := ⟨c.args,k⟩
  have args' : AllocArgs a c' w := by
    cases a <;> exact ⟨args.bytes,args.sp,args.live⟩
  apply gate ctx zero acct' (choose k elapsed) args' floor top
  change Running _ _ (EncodeNative.mallocAt a c' w v.stack)
  rw [show EncodeNative.mallocAt a c' w v.stack =
    (EncodeNative.mallocAt a c w v.stack).withStore _ from
    congrArg (fun m => (EncodeNative.mallocAt a c w v.stack).withStore m) eqn.symm]
  exact atMalloc

end ProvableZdr.Llama2c.Parts.Encode
