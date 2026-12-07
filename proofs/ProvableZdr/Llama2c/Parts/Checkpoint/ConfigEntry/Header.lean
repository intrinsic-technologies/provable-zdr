import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry.Fread
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry.Advance
namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

open ConfigSites Llama2c.ReadCheckpoint.CheckpointEntryStages Llama2c.ReadCheckpoint.CheckpointClosure
open ReaderBudget

set_option maxRecDepth 18000
set_option maxHeartbeats 800000

section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}

variable {D : Nat} (classifier : Continues l (headerEntryAt .classifier) (fread4 l D))
    (diag : Continues l (diagnosticAt 24) D)

include classifier in
theorem classifierGame (e : Entry a 11 36 0x40202b c ds x)
    (h : Fread.size c = 1 ∧ Fread.dst c = c.rsp + 27 ∧
      ∀ s : KernelState, s.external = c.mem → CheckpointConfigAt s (readerSp l ds0+104)) :
    ReaderGame l (fread4 l D) x := by
  apply classifier ds x (readThread 11 0x40202b c.args c.mem)
  obtain ⟨n,o,rs,opened,nz,firstCall⟩ := a.opened
  exact ⟨ds0,H0,p,pages,n,o,rs,first,c,e.actual,a.context,a.origin,a.close,a.owner,a.closeContext,a.apart,opened,nz,firstCall,
    e.reads,e.item,e.mem,e.ret,e.regs,enterRead ..,e.shape,e.path,e.gs,e.source,h.1,h.2.1,h.2.2 x.machine e.mem.symm⟩

include classifier diag in
theorem configGame (e : Entry a 9 8 0x40200a c ds x) (rules : LocalRules)
    (size : Fread.size c = 28) (dst : Fread.dst c = c.rsp+200) : ReaderGame l (fread3 l D) x := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [dst,show (c.rsp+200).toNat = _ from toNat_add_ofNat e.item.room.window.high (i:=200) (by decide)]
    omega
  apply freadGame rules e.actual e.item e.mem e.regs (enterRead ..) e.ret (body:=Fn.read_checkpoint.b9 place_read_checkpoint) rfl (.inr ⟨dst,size⟩)
    (limit:=28) (budget:=b9 l D) (by change (Fread.size c).toNat ≤ _; rw [size]; decide)
  intro now y o rs post fr ag run only
  by_cases one : word o.values 0 = 1
  · obtain ⟨w,go,keep⟩ := count9Full o.values o.store [] one
    have regs := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
    have saved := testRegs keep (changed:=[]) (fun _ _ => rfl) (by decide)
    obtain ⟨args,move,last⟩ := ConfigEntry.callWalk (HeaderCall.classifier (v:=w)) (e.item.returnSlot post regs).2
    apply ReaderGame.weaken (b:=fread4 l D + ((max 1 (Fn.read_checkpoint.counts 10).length) + (max 1 (Fn.read_checkpoint.counts 9).length)))
    case le => exact Nat.le_trans (Nat.add_le_add_left (by decide +kernel : (max 1 (Fn.read_checkpoint.counts 10).length) + (max 1 (Fn.read_checkpoint.counts 9).length) ≤ 128) _) (Nat.le_max_right _ _)
    apply advanceGame e rules post fr ag run only upper one HeaderCall.classifier .classifier regs saved move
      ((ConfigEntry.walk9 go).trans last) (T:=fun d => Fread.size d = 1 ∧ Fread.dst d = d.rsp+27 ∧
        ∀ s : KernelState, s.external = d.mem → CheckpointConfigAt s (readerSp l ds0+104)) _ (fun en h => classifierGame classifier en h)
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
    have le : D ≤ fread4 l D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
    exact (shortGame e rules post fr ag run only diag one keep (ConfigEntry.walk9 go)).weaken
      (Nat.le_trans (Nat.add_le_add le (by decide +kernel : (max 1 (Fn.read_checkpoint.counts 9).length) ≤ 128)) (Nat.le_max_right _ _))

include classifier diag in
theorem versionGame (e : Entry a 6 4 0x401fde c ds x) (rules : LocalRules)
    (local_ : LocalWord 24 c) (room : ConfigRoom c (word c.args 12) 488) : ReaderGame l (fread2 l D) x := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [local_.2,toNat_add_ofNat e.item.room.window.high (by decide)]; omega
  apply freadGame rules e.actual e.item e.mem e.regs (enterRead ..) e.ret (body:=Fn.read_checkpoint.b6 place_read_checkpoint) rfl
    (.inl ⟨32,by decide,local_.2,local_.1 ▸ (by decide)⟩)
    (limit:=4) (budget:=b6 l D) (by change (Fread.size c).toNat ≤ _; rw [local_.1]; decide)
  intro now y o rs post fr ag run only
  by_cases one : word o.values 0 = 1
  · obtain ⟨v,test,keep⟩ := count6Full o.values o.store [] one
    obtain ⟨read,val⟩ := e.item.versionAfterTest local_ post one keep
    obtain ⟨w,cmp,cmpKeep⟩ := versionOk v o.store [] read val
    have regs := HeaderRegs.tests keep cmpKeep (by decide)
    have saved := testRegs keep cmpKeep (by decide)
    obtain ⟨args,move,last⟩ := ConfigEntry.callWalk (HeaderCall.config (v:=w)) (e.item.returnSlot post regs).2
    have ptr : word w 12 = word c.args 12 := (congrArg (Value.get 64) (saved.get 12 (by decide) (by decide))).trans
      (TimerItem.returnedABI post).1.2.2.2.2.1
    apply ReaderGame.weaken (b:=fread3 l D + ((max 1 (Fn.read_checkpoint.counts 8).length) + (max 1 (Fn.read_checkpoint.counts 7).length) + (max 1 (Fn.read_checkpoint.counts 6).length)))
    case le => exact Nat.le_trans (Nat.add_le_add_left (by decide +kernel : (max 1 (Fn.read_checkpoint.counts 8).length) + (max 1 (Fn.read_checkpoint.counts 7).length) + (max 1 (Fn.read_checkpoint.counts 6).length) ≤ 192) _) (Nat.le_max_right _ _)
    apply advanceGame e rules post fr ag run only upper one HeaderCall.config .config regs saved move
      ((ConfigEntry.walk6 test).trans ((ConfigEntry.walk7 cmp).trans last)) (T:=fun d => Fread.size d = 28 ∧ Fread.dst d = d.rsp+200) _
      (fun en h => configGame classifier diag en rules h.1 h.2)
    intro k result
    obtain ⟨pc,item⟩ := e.item.configEntry local_.1 result one regs ptr room.lower room.upper room.write move
    refine ⟨pc,item,move.2.1,?_⟩
    change word args 7 = word args 4+200
    rw [move.1,move.2.2.2.2.1,ptr,e.shape.2.1,←show slot w = word w 4 - 8 from rfl,
      (e.item.returnSlot post regs).1,show c.rsp = _ from e.regs.rsp]; bv_omega
  · obtain ⟨w,go,keep⟩ := count6Short o.values o.store [] one
    have le : D ≤ fread3 l D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
    exact (shortGame e rules post fr ag run only diag one keep (ConfigEntry.walk6 go)).weaken
      (Nat.le_trans (Nat.add_le_add le (by decide +kernel : (max 1 (Fn.read_checkpoint.counts 6).length) ≤ 192)) (Nat.le_max_right _ _))

include classifier diag in
theorem magicGame (e : Entry a 3 0 0x401faf c ds x) (rules : LocalRules)
    (local_ : LocalWord 20 c) (room : ConfigRoom c (word c.args 12) 488) : ReaderGame l (fread1 l D) x := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    rw [local_.2,toNat_add_ofNat e.item.room.window.high (by decide)]; omega
  apply freadGame rules e.actual e.item e.mem e.regs (enterRead ..) e.ret (body:=Fn.read_checkpoint.b3 place_read_checkpoint) rfl
    (.inl ⟨28,by decide,local_.2,local_.1 ▸ (by decide)⟩)
    (limit:=4) (budget:=b3 l D) (by change (Fread.size c).toNat ≤ _; rw [local_.1]; decide)
  intro now y o rs post fr ag run only
  by_cases one : word o.values 0 = 1
  · obtain ⟨v,test,keep⟩ := count3Full o.values o.store [] one
    obtain ⟨read,val⟩ := e.item.magicAfterTest local_ post one keep
    obtain ⟨w,cmp,cmpKeep⟩ := magicOk v o.store [] read val
    have regs := HeaderRegs.tests keep cmpKeep (by decide)
    have saved := testRegs keep cmpKeep (by decide)
    obtain ⟨args,move,last⟩ := ConfigEntry.callWalk (HeaderCall.version (v:=w)) (e.item.returnSlot post regs).2
    apply ReaderGame.weaken (b:=fread2 l D + ((max 1 (Fn.read_checkpoint.counts 5).length) + (max 1 (Fn.read_checkpoint.counts 4).length) + (max 1 (Fn.read_checkpoint.counts 3).length)))
    case le => exact Nat.le_trans (Nat.add_le_add_left (by decide +kernel : (max 1 (Fn.read_checkpoint.counts 5).length) + (max 1 (Fn.read_checkpoint.counts 4).length) + (max 1 (Fn.read_checkpoint.counts 3).length) ≤ 192) _) (Nat.le_max_right _ _)
    apply advanceGame e rules post fr ag run only upper one HeaderCall.version .version regs saved move
      ((ConfigEntry.walk3 test).trans ((ConfigEntry.walk4 cmp).trans last)) (T:=fun d => LocalWord 24 d ∧ ConfigRoom d (word d.args 12) 488) _
      (fun en h => versionGame classifier diag en rules h.1 h.2)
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
    have le : D ≤ fread2 l D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
    exact (shortGame e rules post fr ag run only diag one keep (ConfigEntry.walk3 go)).weaken
      (Nat.le_trans (Nat.add_le_add le (by decide +kernel : (max 1 (Fn.read_checkpoint.counts 3).length) ≤ 192)) (Nat.le_max_right _ _))

end

theorem entry : LocalRules → ∀ (l : Launch) (D : Nat),
    Continues l (headerEntryAt .classifier) (ReaderBudget.fread4 l D) →
    Continues l (diagnosticAt 24) D →
    Continues l (headerEntryAt .magic) (ReaderBudget.fread1 l D) := by
  rintro rules l D classifier diag ds x t ⟨ds0,H0,p,pages,n,o,rs,first,c,atT,ctx,origin,close,owner,closeContext,apart,native,nz,opened,hist,item,
    mem,ret,regs,en,layout,path,gs,source,local_,room⟩
  cases Option.some.inj (en.symm.trans (enterRead ..))
  let a : Anchor l ds0 H0 p pages first := ⟨ctx,origin,close,owner,closeContext,apart,n,o,rs,native,nz,opened⟩
  exact magicGame classifier diag (a:=a) ⟨atT,hist,item,mem,ret,regs,layout,path,gs,source⟩ rules local_ room

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry
