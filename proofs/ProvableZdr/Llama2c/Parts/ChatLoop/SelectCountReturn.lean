import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers

import ProvableZdr.Llama2c.Musl.Fmt.CutFree

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SelectCountReturn
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem offsets :
    (0 :: Linux.Decode.tableVals Img.Fn.chat.fn.code.offsets).all (fun off =>
      MallocReach.ordinaryPC (Img.place_chat.base + BitVec.ofNat 64 off)) = true := by decide +kernel

private theorem chatPC {u base s} (h : ThreadAt Img.instrs base u s) (fn : u.fn = "chat") :
    MallocReach.ordinaryPC s.RIP = true := by
  obtain ⟨e,found,rip⟩ := h.rip
  rw [fn] at found
  cases Option.some.inj ((show Img.image.entry "chat" = some ⟨Img.Fn.chat.fn,Img.place_chat⟩ from rfl).symm.trans found)
  rw [rip]
  exact List.all_eq_true.mp offsets _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

private theorem inBlock {u : Thread KernelData} {n} (l : Launch)
    (fn : u.fn = "chat") (stack : u.stack = mainCaller)
    (within : u.index + n ≤ (Img.Fn.chat.counts u.label).length)
    (keeps : BodyKeeps u.cursor.body) (apart : Basic.Space.FilesApart u.cursor.store) :
    PurePath l u n := by
  intro i a b lt path go
  induction path generalizing n with
  | zero =>
    have files : Files _ _ := And.intro apart ⟨rfl,fun _ _ _ _ => rfl⟩
    exact ⟨fn ▸ Or.inl (by decide),fn ▸ True.intro,⟨[],stack,by simp [ChatFrames]⟩,
      fn ▸ (by decide : "chat" ≠ "main"),fun h => chatPC h fn,(keeps.next files go).2⟩
  | @succ i u v a move path ih =>
    have found : Img.image.func u.fn = some (Img.Fn.chat.ir Img.place_chat) := fn ▸ ForwardSite.lookup
    have inside : u.index+1 < (Img.Fn.chat.counts u.label).length := by omega
    rw [Thread.step_inside found inside] at move
    split at move
    · rename_i c moved
      cases move
      have files : Files u.cursor.store u.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
      have kept := keeps.advance moved files
      apply ih (n := n-1) fn stack _ kept.1 kept.2.1 (by omega) go
      change u.index + 1 + (n-1) ≤ (Img.Fn.chat.counts u.label).length
      omega
    · cases move


/-- Split a prefix exactly where the count block transfers control. -/
private theorem across {l : Launch} {a : Thread KernelData} {n size : Nat}
    (fn : a.fn = "chat") (stack : a.stack = mainCaller)
    (len : (Img.Fn.chat.counts a.label).length - a.index = size) (pos : 0 < size)
    (keeps : BodyKeeps a.cursor.body) (apart : Basic.Space.FilesApart a.cursor.store)
    (tail : ∀ b, a.blockStep Img.image = .next b → PurePath l b (n-size)) :
    PurePath l a n := by
  intro i u v hi path edge
  by_cases short : i < size
  · exact inBlock l fn stack (n := size) (by omega) keeps apart short path edge
  have lookup : Img.image.func a.fn = some (Img.Fn.chat.ir Img.place_chat) := fn ▸ ForwardSite.lookup
  obtain ⟨k,z,bound,lead,same⟩ := stepsN_blockStep a lookup
  change k ≤ (Img.Fn.chat.counts a.label).length - a.index at bound
  have more := Musl.Fmt.Cuts.stepsPrefix lead (path.trans (.succ edge (.zero _))) (by omega)
  generalize h : i+1-k = j at more
  cases j with
  | zero => omega
  | succ j =>
    cases more with
    | succ next _ =>
      have transfer := same.symm.trans next
      have whole := StepsN.of_blockStep lookup transfer
      change StepsN Img.image (max 1 ((Img.Fn.chat.counts a.label).length-a.index)) a _ at whole
      rw [len,Nat.max_eq_right pos] at whole
      exact tail _ transfer (by omega) (Musl.Fmt.Cuts.stepsPrefix whole path (by omega)) edge

open Img.Fn.chat
private theorem keeps11 : BodyKeeps (b11 Img.place_chat) := by check_file_body b11
private theorem keeps12 : BodyKeeps (b12 Img.place_chat) := by check_file_body b12
private theorem keeps13 : BodyKeeps (b13 Img.place_chat) := by check_file_body b13
private theorem keeps33 : BodyKeeps (b33 Img.place_chat) := by check_file_body b33
private theorem keeps34 : BodyKeeps (b34 Img.place_chat) := by check_file_body b34
private theorem keeps35 : BodyKeeps (b35 Img.place_chat) := by check_file_body b35
private theorem keeps36 : BodyKeeps (b36 Img.place_chat) := by check_file_body b36

private abbrev atBlock (b : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"chat",b,0,⟨v,body,m⟩,mainCaller⟩

private theorem from12 {l v m} (apart : Basic.Space.FilesApart m) :
    PurePath l (atBlock 12 (b12 Img.place_chat) v m) 4 := by
  apply across rfl rfl (size := 2) rfl (by decide) keeps12 apart
  intro b go
  simp only [atBlock,Thread.blockStep_enter ForwardSite.lookup,b12_eval] at go
  split at go <;> try contradiction
  simp only [Thread.transfer_jump_local,Thread.enter_of_func ForwardSite.lookup] at go
  cases go
  exact inBlock l rfl rfl (show 0+2 ≤ (counts 13).length by decide) keeps13 apart

private theorem from34 {l v m} (apart : Basic.Space.FilesApart m) :
    PurePath l (atBlock 34 (b34 Img.place_chat) v m) 6 := by
  apply across rfl rfl (size := 2) rfl (by decide) keeps34 apart
  intro b go
  simp only [atBlock,Thread.blockStep_enter ForwardSite.lookup,b34_eval] at go
  split at go <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func ForwardSite.lookup] at go
  all_goals cases go
  · exact inBlock l rfl rfl (show 0+4 ≤ (counts 36).length by decide) keeps36 apart
  · exact inBlock l rfl rfl (show 0+4 ≤ (counts 35).length by decide) keeps35 apart

private theorem countPath {l v m} (again : Bool) (apart : Basic.Space.FilesApart m) :
    PurePath l (Assistant.count again v m mainCaller) 7 := by
  cases again
  · apply across rfl rfl (size := 3) rfl (by decide) keeps11 apart
    intro b go
    simp only [Assistant.count,Assistant.countLabel,Bool.false_eq_true,↓reduceIte,
      Thread.blockStep_enter ForwardSite.lookup,b11_eval] at go
    split at go <;> try contradiction
    split at go <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func ForwardSite.lookup] at go
    all_goals cases go
    · exact inBlock l rfl rfl (show 0+4 ≤ (counts 13).length by decide) keeps13 apart
    · exact from12 apart
  · apply across rfl rfl (size := 1) rfl (by decide) keeps33 apart
    intro b go
    simp only [Assistant.count,Assistant.countLabel,↓reduceIte,
      Thread.blockStep_enter ForwardSite.lookup,b33_eval] at go
    split at go <;> try contradiction
    simp only [Thread.transfer_jump_local,Thread.enter_of_func ForwardSite.lookup] at go
    cases go
    exact from34 apart

private theorem memoryTimes {l ds H tokens m k J ph epoch user pos}
    (per : ChatPersistent l (atPrefix l ds) m)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) m J ph epoch user pos)
    (time : TimersExpired m k) :
    Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) k J ph epoch user pos := by
  induction time with
  | refl => exact mem
  | @expire m _ file desc st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    have visit : ChatVisitHeap l (atPrefix l ds) m J := mem.facts
    exact ih (per.afterTimers one) ⟨mem.toPipeMemoryAt.afterTimers one,
      (visit.afterLocal (m' := expiredKernel m file st dl tm) (W := []) per rfl rfl
        (by simp) (fun _ _ _ => rfl)).1, mem.reserve.transport rfl rfl⟩
private theorem loadTimes {m k addr bits} (time : TimersExpired m k) :
    memLoad k addr bits = memLoad m addr bits := by
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem spentTimes {m k} (time : TimersExpired m k) (l : Launch) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

end ProvableZdr.Llama2c.Parts.ChatLoop.SelectCountReturn

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Select the first or subsequent model input at the count return. -/
theorem selectCount {l ds H}
    (pure : PureTransport l ds) :
    SelectCount l ds H := by
  intro t again p x h
  obtain ⟨v,m,ph,epoch,user,limit,visits,_,count,mem,spent,run,mark⟩ := h
  have store : m = x.machine.external := (ScratchDepth.Interior.running_relation mark.agrees run).store
  obtain ⟨w,⟨n,bound,path⟩,sel⟩ := mem.toPipeMemoryAt.select count mainCaller
  cases n with
  | zero => cases again <;> cases path
  | succ n =>
    have safe : PurePath l (Assistant.count again v m mainCaller) 7 := SelectCountReturn.countPath (l := l) (v := v) again (store.symm ▸ mark.phys.kernel.filesApart)
    have seg := pure mark.cursor run path (fun lt hops edge => safe (by omega) hops edge)
    obtain ⟨live,start,step⟩ := seg
    refine ⟨live,start,fun h => ⟨(step h).1,fun stop go eff => ?_⟩⟩
    rcases (step h).2 stop go eff with more | ⟨cur,active,time⟩
    · exact .inl more
    · rename_i q y
      have elapsed : LinuxUserProofs.VM.TimersExpired m y.machine.external := by
        cases again <;> exact time
      have per := store.symm ▸ mark.persistent
      have mem' := SelectCountReturn.memoryTimes (ds := ds) (H := H) per mem elapsed
      have slot := mark.sorted
      rw [←store] at slot
      have mark' := cur.mark (per.afterTimers elapsed) mem'.heap
        (by rw [SelectCountReturn.loadTimes elapsed]; exact slot)
      refine .inr ⟨t.tokens,Assistant.computeSite again,t.pos,true,w,y.machine.external,t.J,
        ph,epoch,user,limit,?_,mem',?_,?_,mark'.loopCut visits⟩
      · exact {sel with count := (sel.count.trans (SelectCountReturn.loadTimes elapsed).symm)}
      · rwa [SelectCountReturn.spentTimes elapsed]
      · cases again <;> exact active

end ProvableZdr.Llama2c.Parts.ChatLoop
