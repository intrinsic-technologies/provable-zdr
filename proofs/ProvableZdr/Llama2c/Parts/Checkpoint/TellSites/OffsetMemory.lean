import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.HeaderCells
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekTell

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Basic Llama2c.Calls Llama2c.ReadCheckpoint FileReader

private theorem keptPipes {k m W} (kept : KeptBytes k m W) : m.pipes = k.pipes := by
  obtain ⟨_,eqn⟩ := kept.eq; rw [eqn]

private theorem timerPipes {k m} (time : TimersExpired k m) : m.pipes = k.pipes := by
  induction time with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem seekPipes {a o rs} (p : Seek.Timer.Post a o rs) : o.store.pipes = a.caller.mem.pipes := by
  obtain ⟨_,_,_,s,tid,args,start,early,inc,cur,_,_,_,_,_,_,_,resumed,back,late⟩ := p
  let d := (Seek.Timer.afterExpiry a.desc early).afterPhase inc cur
  have res : (Seek.resulting d args.arg3).pipes = s.external.pipes := by unfold Seek.resulting; split <;> rfl
  exact (timerPipes late).trans ((congrArg KernelData.pipes back.eq_tasks).trans
    (res.trans ((congrArg KernelData.pipes inc.eq_tasks).trans (timerPipes early))))

theorem fseekPipes {a o rs} (p : Fseek.Public.Timer.Post a o rs) : o.store.pipes = a.caller.mem.pipes := by
  obtain ⟨_,_,core,tail,_,_,_,inner,_,mid,child,post,late⟩ := p
  have outer : core.mem.pipes = a.caller.mem.pipes := tail.memory ▸ keptPipes (Fflush.pushFrame a.caller)
  have cb := seekPipes post
  change mid.store.pipes = inner.mem.pipes at cb
  rw [child.memory] at cb
  exact (timerPipes late).trans ((keptPipes ((KeptBytes.store mid.store (Fseek.fp core)
    (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
    (KeptBytes.store _ (Fseek.fp core + 8) (0 : BitVec 128)))).trans
      (cb.trans ((keptPipes (Fseek.linkedFrame core)).trans outer)))

theorem ftellPipes {a o rs} (p : Ftell.Public.Timer.Post a o rs) : o.store.pipes = a.caller.mem.pipes := by
  obtain ⟨_,_,core,tail,_,_,_,inner,_,mid,child,post,late⟩ := p
  have outer : core.mem.pipes = a.caller.mem.pipes := tail.memory ▸ keptPipes (Fflush.pushFrame a.caller)
  have cb := seekPipes post
  change mid.store.pipes = inner.mem.pipes at cb
  rw [child.memory] at cb
  exact (timerPipes late).trans (cb.trans ((keptPipes (Ftell.linkedFrame core)).trans outer))

/-- Loads in the reader frame and in the shutdown globals avoid the scratch and FILE. -/
structure OffsetCell (sp fp ptr : Ptr) (bytes : Nat) : Prop where
  stack : NumDisjoint (ptr,bytes) (sp - 32,40)
  file : NumDisjoint (ptr,bytes) (fp,Musl.Stdio.fileBytes)

theorem offsetCellLocal {c initial ino pages body pos} (it : TimerItem c 488 initial ino pages body pos)
    {off bytes : Nat} (lo : 8 ≤ off) (hi : off+bytes ≤ 488) (start : off < 488) :
    OffsetCell c.rsp (Fread.fp c) (c.rsp+BitVec.ofNat 64 off) bytes := by
  have win := it.room.window
  have addr := toNat_add_ofNat win.high (i:=off) start
  have base : (c.rsp-2208).toNat = c.rsp.toNat-2208 := win.base
  have low := win.low
  constructor
  · right; change (c.rsp-32).toNat+40 ≤ _
    rw [show (c.rsp-32).toNat = _ from win.at_ (k:=32) (by decide),addr]; omega
  · apply NumDisjoint.within _ (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from
      ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩) it.room.offStack.symm
    change (c.rsp-2208).toNat ≤ _ ∧ _ ≤ (c.rsp-2208).toNat+(2208+488)
    dsimp only at *; rw [base,addr]; omega

theorem offsetCellStatic {c initial ino pages body pos} (it : TimerItem c 488 initial ino pages body pos)
    {ptr bytes} (sub : Within (ptr,bytes) (BitVec.ofNat 64 dataBase,dataLen))
    (below : ptr.toNat+bytes ≤ dataBase+dataLen) :
    OffsetCell c.rsp (Fread.fp c) ptr bytes := by
  constructor
  · left; change ptr.toNat+bytes ≤ (c.rsp-32).toNat
    have h := it.below
    rw [show (c.rsp-32).toNat = _ from it.room.window.at_ (k:=32) (by decide)]; omega
  · exact NumDisjoint.within sub (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩) it.statics

theorem postSeekLoad {a o rs sp fp ptr bits} (ready : Fseek.Public.Timer.Ready a)
    (post : Fseek.Public.Timer.Post a o rs) (rsp : a.caller.rsp = sp) (file : Fseek.fp a.caller = fp)
    (win : Window a.caller.mem sp 2208 488) (rd : Readable a.caller.mem ptr (bits/8))
    (owned : fp.toNat+Musl.Stdio.fileBytes ≤ Memory.userLimit) (cell : OffsetCell sp fp ptr (bits/8)) :
    memLoad o.store ptr bits = memLoad a.caller.mem ptr bits := by
  apply (TimerReader.fseekSurvives ready post).load (Frame.Mapped.of_readable rd)
  intro r mem; rcases List.mem_cons.mp mem with rfl | tail
  · change Apart a.caller.mem ptr _ (a.caller.rsp-32) 32
    rw [rsp]; apply win.injective.apart rd.1 (win.readAt (k:=32) (n:=32) (by decide) (by decide)).1
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within (sp-32,32) (sp-32,40) from ⟨Nat.le_refl _,by dsimp; omega⟩) cell.stack
  · obtain rfl := List.mem_singleton.mp tail
    change Apart a.caller.mem ptr _ (Fseek.fp a.caller) Musl.Stdio.fileBytes
    rw [file]; exact win.injective.apart rd.1 owned cell.file

theorem postTellLoad {a o rs sp fp ptr bits} (ready : Ftell.Public.Timer.Ready a)
    (post : Ftell.Public.Timer.Post a o rs) (rsp : a.caller.rsp = sp)
    (win : Window a.caller.mem sp 2208 488) (rd : Readable a.caller.mem ptr (bits/8))
    (cell : OffsetCell sp fp ptr (bits/8)) :
    memLoad o.store ptr bits = memLoad a.caller.mem ptr bits := by
  apply (TimerReader.ftellSurvives ready post).load (Frame.Mapped.of_readable rd)
  intro r mem; obtain rfl := List.mem_singleton.mp mem
  change Apart a.caller.mem ptr _ (a.caller.rsp-24) 24
  rw [rsp]; apply win.injective.apart rd.1 (win.readAt (k:=24) (n:=24) (by decide) (by decide)).1
  apply NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ _ cell.stack
  change (sp-32).toNat ≤ (sp-24).toNat ∧ (sp-24).toNat+24 ≤ (sp-32).toNat+40
  rw [show (sp-32).toNat = _ from win.at_ (k:=32) (by decide),show (sp-24).toNat = _ from win.at_ (k:=24) (by decide)]
  have low := win.low; omega

theorem pushSlotLoad {sp fp ptr bits k} (pc : Ptr)
    (win : Window k sp 2208 488) (rd : Readable k ptr (bits/8)) (cell : OffsetCell sp fp ptr (bits/8)) :
    memLoad (memStore k sp pc) ptr bits = memLoad k ptr bits := by
  apply (KeptBytes.store k sp pc).load_disj win.injective rd.1
  intro r mem; obtain rfl := List.mem_singleton.mp mem
  refine ⟨by change sp.toNat+8 ≤ _; have := win.high; omega,?_⟩
  apply NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ _ cell.stack
  change (sp-32).toNat ≤ sp.toNat ∧ sp.toNat+8 ≤ (sp-32).toNat+40
  rw [show (sp-32).toNat = _ from win.at_ (k:=32) (by decide)]
  have low := win.low; omega

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
