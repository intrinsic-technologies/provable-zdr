import ProvableZdr.Llama2c.ReadCheckpoint.ConfigRoom
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderCalls
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalItems
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTestWords

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint Musl.Stdio

abbrev headerItemCost (width tail : Nat) := 64+(64+(144*width+100)+(tail+1))

/-- The count and content tests precede the single stack store at the
    next fread CALL. The caller's other registers retain their exact values. -/
def HeaderPush (o : Fdopen.Out) (d : Call) (pc : Ptr) : Prop :=
  ∃ w i bi bj dst n, HeaderCall w i bi bj pc dst n ∧ HeaderRegs o.values w ∧
    RegistersKeptBut [2,19] o.values w ∧ FreadArgs dst (BitVec.ofNat 64 n) w d.args ∧
    d.mem = memStore o.store (slot w) pc

private theorem testSaved {v w x changes} (test : RegistersKeptBut [19] v w)
    (again_ : RegistersKeptBut changes w x) (allowed : ∀ i ∈ changes, i ∈ [2,19]) :
    RegistersKeptBut [2,19] v x := by
  intro i hi
  exact (again_ i (fun changed => hi (allowed _ changed))).trans
    (test i (fun changed => hi (List.mem_cons_of_mem 2 changed)))

theorem TimerItem.groupWalkWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 36) (size : Fread.size c=1)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, word o.values 0 = 1 → HeaderPush o d 0x40204c → TimerItem d above initial inode pages body 37 →
      LocalWord 28 d → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 13 (b13 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q (headerItemCost 4 b) acc
      (block 11 (b11 Img.place_read_checkpoint) o.values o.store stack) := by
  by_cases one : word o.values 0=1
  · obtain ⟨w,step,keep⟩ := count11Full _ _ stack one
    have regs := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
    have slot := (it.returnSlot post regs).2
    have call := HeaderCall.segment (L:=L) obs acc stack (HeaderCall.group (v:=w)) task slot
      (fun args move => (it.groupEntry size post one regs move).2.ready)
      (fun args out rs move result after_ => by
        apply next _ out rs one ⟨w,_,_,_,_,_,HeaderCall.group,regs,testSaved keep (changes:=[]) (fun _ _ => rfl) (by decide),move,rfl⟩ (it.groupEntry size post one regs move).2 _ result after_
        refine ⟨move.2.1,?_⟩
        change word args 7=word args 4+36
        rw [move.1,move.2.2.2.2.1]; bv_omega)
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 11 _ lookup rfl) path call).mono (by
      change max 1 ((counts 11).length-0) + (64+(144*4+100)+(b+1)) ≤ headerItemCost 4 b
      have len : max 1 ((counts 11).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)
  · obtain ⟨w,step,keep⟩ := count11Short _ _ stack one
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 11 _ lookup rfl) path (short w keep one)).mono (by
      change max 1 ((counts 11).length-0) + b ≤ headerItemCost 4 b
      have len : max 1 ((counts 11).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)

theorem TimerItem.groupWalk {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 36) (size : Fread.size c=1)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, TimerItem d above initial inode pages body 37 →
      LocalWord 28 d → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 13 (b13 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q (headerItemCost 4 b) acc
      (block 11 (b11 Img.place_read_checkpoint) o.values o.store stack) :=
  it.groupWalkWith obs acc stack size post task short (fun d out rs _ _ => next d out rs)

theorem TimerItem.classifierWalkWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 8) (size : Fread.size c=28)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, word o.values 0 = 1 → HeaderPush o d 0x40202b → TimerItem d above initial inode pages body 36 →
      Fread.size d=1 → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 11 (b11 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q (headerItemCost 1 b) acc
      (block 9 (b9 Img.place_read_checkpoint) o.values o.store stack) := by
  by_cases one : word o.values 0=1
  · obtain ⟨w,step,keep⟩ := count9Full _ _ stack one
    have regs := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
    have slot := (it.returnSlot post regs).2
    have call := HeaderCall.segment (L:=L) obs acc stack (HeaderCall.classifier (v:=w)) task slot
      (fun args move => (it.classifierEntry size post one regs move).2.ready)
      (fun args out rs move result after_ => next _ out rs one ⟨w,_,_,_,_,_,HeaderCall.classifier,regs,testSaved keep (changes:=[]) (fun _ _ => rfl) (by decide),move,rfl⟩ (it.classifierEntry size post one regs move).2
        move.2.1 result after_)
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 9 _ lookup rfl) path call).mono (by
      change max 1 ((counts 9).length-0) + (64+(144*1+100)+(b+1)) ≤ headerItemCost 1 b
      have len : max 1 ((counts 9).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)
  · obtain ⟨w,step,keep⟩ := count9Short _ _ stack one
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 9 _ lookup rfl) path (short w keep one)).mono (by
      change max 1 ((counts 9).length-0) + b ≤ headerItemCost 1 b
      have len : max 1 ((counts 9).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)

theorem TimerItem.classifierWalk {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 8) (size : Fread.size c=28)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, TimerItem d above initial inode pages body 36 →
      Fread.size d=1 → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 11 (b11 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q (headerItemCost 1 b) acc
      (block 9 (b9 Img.place_read_checkpoint) o.values o.store stack) :=
  it.classifierWalkWith obs acc stack size post task short (fun d out rs _ _ => next d out rs)

theorem TimerItem.versionWalkWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 0) (loc : LocalWord 20 c)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    (cfg : ConfigRoom c (word c.args 12) above)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, word o.values 0 = 1 → HeaderPush o d 0x401fde → TimerItem d above initial inode pages body 4 →
      LocalWord 24 d → ConfigRoom d (word d.args 12) above → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 6 (b6 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q ((64+headerItemCost 4 b)) acc
      (block 3 (b3 Img.place_read_checkpoint) o.values o.store stack) := by
  by_cases one : word o.values 0=1
  · obtain ⟨w,step,keep⟩ := count3Full _ _ stack one
    obtain ⟨read,value⟩ := it.magicAfterTest loc post one keep
    obtain ⟨x,cmp,again_⟩ := magicOk w _ stack read value
    have regs := HeaderRegs.tests keep again_ (by decide)
    have slot := (it.returnSlot post regs).2
    have call := HeaderCall.segment (L:=L) obs acc stack (HeaderCall.version (v:=x)) task slot
      (fun args move => (it.versionEntry loc.1 post one regs move).2.ready)
      (fun args out rs move result after_ => by
        let d := laterCall 0x401fde x args o.store
        have fp := (it.versionEntry loc.1 post one regs move).2
        have rsp : d.rsp = c.rsp := move.2.2.2.2.1.trans (it.returnSlot post regs).1
        have rx : word args 12 = word c.args 12 := (congrArg (Value.get 64)
          ((move.2.2.2.2.2.get 12 (by decide) (by decide)).trans ((again_.get 12 (by decide) (by decide)).trans
          (keep.get 12 (by decide) (by decide))))).trans (returnedABI post).1.2.2.2.2.1
        have addr : Fread.dst d=d.rsp+32 := by
          change word args 7=word args 4+32
          rw [move.1,move.2.2.2.2.1]; bv_omega
        have view := (KeptBytes.store o.store (ReadCheckpoint.slot x) (0x401fde : Ptr)).space.trans (it.returnedState post).view
        exact next d out rs one ⟨x,_,_,_,_,_,HeaderCall.version,regs,testSaved keep again_ (by decide),move,rfl⟩ fp ⟨move.2.1,addr⟩
          ⟨rsp ▸ rx ▸ cfg.lower,rsp ▸ rx ▸ cfg.upper,rx ▸ Musl.Stdio.Exit.writableOfSpace view cfg.write⟩ result after_)
    have checked := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup cmp
    have comparison := CallsInvariant.steps (fun at_ => at_ "read_checkpoint" _ 4 _ lookup rfl) checked call
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 3 _ lookup rfl) path comparison).mono (by
      change max 1 ((counts 3).length-0) + (max 1 ((counts 4).length-0) + (64+(144*4+100)+(b+1))) ≤ (64+headerItemCost 4 b)
      have len : max 1 ((counts 3).length-0) ≤ 64 := by decide
      have bound : max 1 ((counts 4).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)
  · obtain ⟨w,step,keep⟩ := count3Short _ _ stack one
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 3 _ lookup rfl) path (short w keep one)).mono (by
      change max 1 ((counts 3).length-0) + b ≤ (64+headerItemCost 4 b)
      have len : max 1 ((counts 3).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)

theorem TimerItem.versionWalk {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 0) (loc : LocalWord 20 c)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    (cfg : ConfigRoom c (word c.args 12) above)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, TimerItem d above initial inode pages body 4 →
      LocalWord 24 d → ConfigRoom d (word d.args 12) above → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 6 (b6 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q ((64+headerItemCost 4 b)) acc
      (block 3 (b3 Img.place_read_checkpoint) o.values o.store stack) :=
  it.versionWalkWith obs acc stack loc post task cfg short (fun d out rs _ _ => next d out rs)

theorem TimerItem.configWalkWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 4) (loc : LocalWord 24 c)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    (cfg : ConfigRoom c (word c.args 12) above)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, word o.values 0 = 1 → HeaderPush o d 0x40200a → TimerItem d above initial inode pages body 8 →
      Fread.size d=28 → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 9 (b9 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q ((64+headerItemCost 28 b)) acc
      (block 6 (b6 Img.place_read_checkpoint) o.values o.store stack) := by
  by_cases one : word o.values 0=1
  · obtain ⟨w,step,keep⟩ := count6Full _ _ stack one
    obtain ⟨read,value⟩ := it.versionAfterTest loc post one keep
    obtain ⟨x,cmp,again_⟩ := versionOk w _ stack read value
    have regs := HeaderRegs.tests keep again_ (by decide)
    have slot := (it.returnSlot post regs).2
    have r12 : word x 12=word c.args 12 :=
      (congrArg (Value.get 64) ((again_.get 12 (by decide) (by decide)).trans
        (keep.get 12 (by decide) (by decide)))).trans (returnedABI post).1.2.2.2.2.1
    have call := HeaderCall.segment (L:=L) obs acc stack (HeaderCall.config (v:=x)) task slot
      (fun args move => (it.configEntry loc.1 post one regs r12 cfg.lower cfg.upper cfg.write move).2.ready)
      (fun args out rs move result after_ => next _ out rs one ⟨x,_,_,_,_,_,HeaderCall.config,regs,testSaved keep again_ (by decide),move,rfl⟩ (it.configEntry loc.1 post one regs r12 cfg.lower cfg.upper cfg.write move).2
        move.2.1 result after_)
    have checked := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup cmp
    have comparison := CallsInvariant.steps (fun at_ => at_ "read_checkpoint" _ 7 _ lookup rfl) checked call
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 6 _ lookup rfl) path comparison).mono (by
      change max 1 ((counts 6).length-0) + (max 1 ((counts 7).length-0) + (64+(144*28+100)+(b+1))) ≤ (64+headerItemCost 28 b)
      have len : max 1 ((counts 6).length-0) ≤ 64 := by decide
      have bound : max 1 ((counts 7).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)
  · obtain ⟨w,step,keep⟩ := count6Short _ _ stack one
    have path := StepsN.of_blockStep (F := ir Img.place_read_checkpoint) lookup step
    exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 6 _ lookup rfl) path (short w keep one)).mono (by
      change max 1 ((counts 6).length-0) + b ≤ (64+headerItemCost 28 b)
      have len : max 1 ((counts 6).length-0) ≤ 64 := by decide
      dsimp [headerItemCost]; omega)

theorem TimerItem.configWalk {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log}
    (it : TimerItem c above initial inode pages body 4) (loc : LocalWord 24 c)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    (cfg : ConfigRoom c (word c.args 12) above)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (next : ∀ d o' rs, TimerItem d above initial inode pages body 8 →
      Fread.size d=28 → Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs)
        (block 9 (b9 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q ((64+headerItemCost 28 b)) acc
      (block 6 (b6 Img.place_read_checkpoint) o.values o.store stack) :=
  it.configWalkWith obs acc stack loc post task cfg short (fun d out rs _ _ => next d out rs)

/-- Blocks 3–13 of read_checkpoint. Each short item transfers to block 24
    with the current FILE and native post. The complete path returns the
    group item with the observations accumulated across all four calls. -/
theorem TimerItem.headerWalk {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o log} (it : TimerItem c above initial inode pages body 0)
    (loc : LocalWord 20 c) (cfg : ConfigRoom c (word c.args 12) above)
    (post : Fread.Timer.regularSpec.post c o log) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ acc' pos d o' rs w, TimerItem d above initial inode pages body pos →
      Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      RegistersKeptBut [19] o'.values w → word o'.values 0≠1 →
      CallsSegment L tid obs Q b acc' (block 24 (b24 Img.place_read_checkpoint) w o'.store stack))
    (next : ∀ acc' d o' rs, TimerItem d above initial inode pages body 37 → LocalWord 28 d →
      Fread.Timer.regularSpec.post d o' rs → CallsTaskEntry o'.store tid →
      CallsSegment L tid obs Q b acc' (block 13 (b13 Img.place_read_checkpoint) o'.values o'.store stack)) :
    CallsSegment L tid obs Q (64+headerItemCost 4 (64+headerItemCost 28 (headerItemCost 1 (headerItemCost 4 b)))) acc
      (block 3 (b3 Img.place_read_checkpoint) o.values o.store stack) := by
  apply it.versionWalk obs acc stack loc post task cfg
  · intro w k z; exact (short _ _ _ _ _ w it post task k z).mono (by unfold headerItemCost; omega)
  intro d o' rs ver word cfg' p t
  apply ver.configWalk obs _ stack word p t cfg'
  · intro w k z; exact (short _ _ _ _ _ w ver p t k z).mono (by unfold headerItemCost; omega)
  intro d o' rs cfgItem size p t
  apply cfgItem.classifierWalk obs _ stack size p t
  · intro w k z; exact (short _ _ _ _ _ w cfgItem p t k z).mono (by unfold headerItemCost; omega)
  intro d o' rs cls size p t
  exact cls.groupWalk obs _ stack size p t (fun w => short _ _ _ _ _ w cls p t) (fun d o rs => next _ d o rs)

theorem TimerItem.groupTest {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial inode pages body o rs} (it : TimerItem c above initial inode pages body 37)
    (loc : LocalWord 28 c) (post : Fread.Timer.regularSpec.post c o rs)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0≠1 →
      CallsSegment L tid obs Q b acc (block 24 (b24 Img.place_read_checkpoint) w o.store stack))
    (full : ∀ w, RegistersKeptBut [19] o.values w → word o.values 0=1 →
      Readable o.store (word w 4+28) 4 → memLoad o.store (word w 4+28) 32=64 →
      CallsSegment L tid obs Q b acc (block 14 (b14 Img.place_read_checkpoint) w o.store stack)) :
    CallsSegment L tid obs Q (64+b) acc (block 13 (b13 Img.place_read_checkpoint) o.values o.store stack) := by
  by_cases one : word o.values 0=1
  · obtain ⟨w,path,keep⟩ := count13Full _ _ stack one
    obtain ⟨read,group⟩ := it.groupAfterTest loc post one keep
    exact (CallsInvariant.steps (fun at_ => at_ "read_checkpoint" _ 13 _ lookup rfl)
      (StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup path) (full w keep one read group)).mono
      (Nat.add_le_add_right (by decide : max 1 ((counts 13).length-0)≤64) _)
  · obtain ⟨w,path,keep⟩ := count13Short _ _ stack one
    exact (CallsInvariant.steps (fun at_ => at_ "read_checkpoint" _ 13 _ lookup rfl)
      (StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup path) (short w keep one)).mono
      (Nat.add_le_add_right (by decide : max 1 ((counts 13).length-0)≤64) _)

end ProvableZdr.Llama2c.ReadCheckpoint
