import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Guards
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Advance

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

set_option maxRecDepth 18000
set_option maxHeartbeats 800000

section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}

theorem finishClassifier (e : Entry a 11 36 0x40202b c ds x)
    (h : Fread.size c = 1 ∧ Fread.dst c = c.rsp + 27 ∧
      ∀ s : KernelState, s.external = c.mem → CheckpointConfigAt s (readerSp l ds0+104)) :
    Next l ds finalPin := by
  intro tail _
  refine .inr ⟨[],tail,rfl,?_⟩
  rw [List.append_nil]
  obtain ⟨n,o,rs,opened,nz,firstCall⟩ := a.opened
  exact .inl ⟨x,_,ds0,H0,p,pages,n,o,rs,first,c,e.actual,a.context,a.origin,a.close,a.owner,a.closeContext,a.apart,opened,nz,firstCall,
    e.reads,e.item,e.mem,e.ret,e.regs,enterRead ..,e.shape,e.path,e.gs,e.source,h.1,h.2.1,h.2.2 x.machine e.mem.symm⟩

theorem config (e : Entry a 9 8 0x40200a c ds x) (rules : LocalRules)
    (size : Fread.size c = 28) (dst : Fread.dst c = c.rsp+200) : Next l ds finalPin := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [dst,show (c.rsp+200).toNat = _ from toNat_add_ofNat e.item.room.window.high (i:=200) (by decide)]
    omega
  apply e.afterRead rules (body:=Fn.read_checkpoint.b9 place_read_checkpoint) rfl (.inr ⟨dst,size⟩)
  intro now y o rs post fr ag run only
  by_cases one : word o.values 0 = 1
  · obtain ⟨w,go,keep⟩ := count9Full o.values o.store [] one
    have regs := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
    have saved := testRegs keep (changed:=[]) (fun _ _ => rfl) (by decide)
    obtain ⟨args,move,last⟩ := callWalk (HeaderCall.classifier (v:=w)) (e.item.returnSlot post regs).2
    apply advance e rules post fr ag run only upper one HeaderCall.classifier .classifier regs saved move
      ((walk9 go).trans last) (T:=fun d => Fread.size d = 1 ∧ Fread.dst d = d.rsp+27 ∧
        ∀ s : KernelState, s.external = d.mem → CheckpointConfigAt s (readerSp l ds0+104)) _ (fun en h => finishClassifier en h)
    intro k result
    obtain ⟨pc,item⟩ := e.item.classifierEntry size result one regs move
    refine ⟨pc,item,move.2.1,?_,?_⟩
    · change word args 7 = word args 4 + 27
      rw [move.1,move.2.2.2.2.1]; bv_omega
    · intro s mem
      have parsed := configAtPush e.item size dst result one regs mem
      have ptr : Fread.dst c = readerSp l ds0+104 := by rw [dst,show c.rsp = _ from e.regs.rsp]; bv_omega
      exact ptr ▸ parsed
  · obtain ⟨w,go,keep⟩ := count9Short o.values o.store [] one
    exact short e rules post fr ag run only upper one keep (walk9 go)

theorem version (e : Entry a 6 4 0x401fde c ds x) (rules : LocalRules)
    (local_ : LocalWord 24 c) (room : ConfigRoom c (word c.args 12) 488) : Next l ds finalPin := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [local_.2,toNat_add_ofNat e.item.room.window.high (by decide)]; omega
  apply e.afterRead rules (body:=Fn.read_checkpoint.b6 place_read_checkpoint) rfl
    (.inl ⟨32,by decide,local_.2,local_.1 ▸ (by decide)⟩)
  intro now y o rs post fr ag run only
  by_cases one : word o.values 0 = 1
  · obtain ⟨v,test,keep⟩ := count6Full o.values o.store [] one
    obtain ⟨read,val⟩ := e.item.versionAfterTest local_ post one keep
    obtain ⟨w,cmp,cmpKeep⟩ := versionOk v o.store [] read val
    have regs := HeaderRegs.tests keep cmpKeep (by decide)
    have saved := testRegs keep cmpKeep (by decide)
    obtain ⟨args,move,last⟩ := callWalk (HeaderCall.config (v:=w)) (e.item.returnSlot post regs).2
    have ptr : word w 12 = word c.args 12 := (congrArg (Value.get 64) (saved.get 12 (by decide) (by decide))).trans
      (TimerItem.returnedABI post).1.2.2.2.2.1
    apply advance e rules post fr ag run only upper one HeaderCall.config .config regs saved move
      ((walk6 test).trans ((walk7 cmp).trans last)) (T:=fun d => Fread.size d = 28 ∧ Fread.dst d = d.rsp+200) _
      (fun en h => config en rules h.1 h.2)
    intro k result
    obtain ⟨pc,item⟩ := e.item.configEntry local_.1 result one regs ptr room.lower room.upper room.write move
    refine ⟨pc,item,move.2.1,?_⟩
    change word args 7 = word args 4+200
    rw [move.1,move.2.2.2.2.1,ptr,e.shape.2.1,←show slot w = word w 4 - 8 from rfl,
      (e.item.returnSlot post regs).1,show c.rsp = _ from e.regs.rsp]; bv_omega
  · obtain ⟨w,go,keep⟩ := count6Short o.values o.store [] one
    exact short e rules post fr ag run only upper one keep (walk6 go)

theorem magic (e : Entry a 3 0 0x401faf c ds x) (rules : LocalRules)
    (local_ : LocalWord 20 c) (room : ConfigRoom c (word c.args 12) 488) : Next l ds finalPin := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [local_.2,toNat_add_ofNat e.item.room.window.high (by decide)]; omega
  apply e.afterRead rules (body:=Fn.read_checkpoint.b3 place_read_checkpoint) rfl
    (.inl ⟨28,by decide,local_.2,local_.1 ▸ (by decide)⟩)
  intro now y o rs post fr ag run only
  by_cases one : word o.values 0 = 1
  · obtain ⟨v,test,keep⟩ := count3Full o.values o.store [] one
    obtain ⟨read,val⟩ := e.item.magicAfterTest local_ post one keep
    obtain ⟨w,cmp,cmpKeep⟩ := magicOk v o.store [] read val
    have regs := HeaderRegs.tests keep cmpKeep (by decide)
    have saved := testRegs keep cmpKeep (by decide)
    obtain ⟨args,move,last⟩ := callWalk (HeaderCall.version (v:=w)) (e.item.returnSlot post regs).2
    apply advance e rules post fr ag run only upper one HeaderCall.version .version regs saved move
      ((walk3 test).trans ((walk4 cmp).trans last)) (T:=fun d => LocalWord 24 d ∧ ConfigRoom d (word d.args 12) 488) _
      (fun en h => version en rules h.1 h.2)
    intro k result
    obtain ⟨pc,item⟩ := e.item.versionEntry local_.1 result one regs move
    have rsp : word args 4 = c.rsp := move.2.2.2.2.1.trans (e.item.returnSlot post regs).1
    have rx : word args 12 = word c.args 12 := (congrArg (Value.get 64)
      ((move.2.2.2.2.2.get 12 (by decide) (by decide)).trans (saved.get 12 (by decide) (by decide)))).trans
      (TimerItem.returnedABI post).1.2.2.2.2.1
    have view := (KeptBytes.store k (slot w) (0x401fde : Ptr)).space.trans (e.item.returnedState result).view
    refine ⟨pc,item,⟨move.2.1,?_⟩,⟨?_,?_,?_⟩⟩
    · change word args 7 = word args 4+32
      rw [move.1,move.2.2.2.2.1]; bv_omega
    · change (word args 4).toNat+8 ≤ (word args 12).toNat
      rw [rsp,rx]; exact room.lower
    · change (word args 12).toNat+28 ≤ (word args 4).toNat+488
      rw [rsp,rx]; exact room.upper
    · exact rx ▸ Musl.Stdio.Exit.writableOfSpace view room.write
  · obtain ⟨w,go,keep⟩ := count3Short o.values o.store [] one
    exact short e rules post fr ag run only upper one keep (walk3 go)

end

theorem segment : LocalRules → Segment (headerEntry .magic) finalPin := by
  rintro rules l ds ⟨x,t,ds0,H0,p,pages,n,o,rs,first,c,atT,ctx,origin,close,owner,closeContext,apart,native,nz,opened,hist,item,
    mem,ret,regs,en,layout,path,gs,source,local_,room⟩ _
  cases Option.some.inj (en.symm.trans (enterRead ..))
  let a : Anchor l ds0 H0 p pages first := ⟨ctx,origin,close,owner,closeContext,apart,n,o,rs,native,nz,opened⟩
  exact magic (a:=a) ⟨atT,hist,item,mem,ret,regs,layout,path,gs,source⟩ rules local_ room

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
