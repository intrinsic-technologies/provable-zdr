import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderWalk

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.read_checkpoint Musl.Stdio

/-- Starting byte offset, successor offset, and native return address. -/
inductive HeaderOrder : Nat → Nat → Ptr → Prop where
  | version : HeaderOrder 0 4 0x401fde
  | config : HeaderOrder 4 8 0x40200a
  | classifier : HeaderOrder 8 36 0x40202b
  | group : HeaderOrder 36 37 0x40204c

/-- Every edge is one successful native fread and the tests/push that admit
    its successor. The observations are indexed at entry to each call. -/
inductive HeaderReads {α : Type} (obs : KernelState → Decision → List α) (first : Call) (acc : List α)
    (above : Nat) (initial : KernelState) (inode : FileId) (pages : ReadFileVector.Pages) (body : List UInt8) :
    Nat → Call → List α → Prop where
  | start : HeaderReads obs first acc above initial inode pages body 0 first acc
  | read {c prior pos o rs d nextPos pc} (past : HeaderReads obs first acc above initial inode pages body pos c prior)
      (entry : TimerItem c above initial inode pages body pos) (post : Fread.Timer.regularSpec.post c o rs)
      (one : word o.values 0 = 1) (order : HeaderOrder pos nextPos pc) (push : HeaderPush o d pc) :
      HeaderReads obs first acc above initial inode pages body nextPos d (prior ++ callsObserved obs rs)

theorem HeaderPush.space {c above initial id pages body pos o rs d pc}
    (it : TimerItem c above initial id pages body pos) (post : Fread.Timer.regularSpec.post c o rs)
    (p : HeaderPush o d pc) : Memory.space d.mem = Memory.space c.mem ∧ d.rsp = c.rsp ∧ Fread.fp d = Fread.fp c := by
  obtain ⟨w,_,_,_,_,_,_,regs,_,args,mem⟩ := p
  obtain ⟨sp,_⟩ := it.returnSlot post regs
  exact ⟨mem ▸ (KeptBytes.store o.store (slot w) pc).space.trans (it.returnedState post).view,
    args.2.2.2.2.1.trans sp,args.2.2.2.1.trans (regs.file.trans ((TimerItem.returnedABI post).1.2.2.1.trans it.rbx))⟩

theorem HeaderReads.space {α : Type} {obs : KernelState → Decision → List α} {first acc above initial id pages body pos c log}
    (walk : HeaderReads obs first acc above initial id pages body pos c log) :
    Memory.space c.mem = Memory.space first.mem ∧ c.rsp = first.rsp ∧ Fread.fp c = Fread.fp first := by
  induction walk with
  | start => exact ⟨rfl,rfl,rfl⟩
  | read _ entry post _ _ push ih =>
    obtain ⟨mem,sp,fp⟩ := push.space entry post
    exact ⟨mem.trans ih.1,sp.trans ih.2.1,fp.trans ih.2.2⟩

/-- Run the four calls after the magic-word fread. Both the short-read and
    group-size continuations receive the specific preceding calls and log. -/
theorem TimerItem.headerTrace {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {c above initial id pages body o rs} (entry : TimerItem c above initial id pages body 0)
    (loc : LocalWord 20 c) (cfg : ConfigRoom c (word c.args 12) above)
    (post : Fread.Timer.regularSpec.post c o rs) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ prior d pos out log w, HeaderReads obs c acc above initial id pages body pos d prior →
      TimerItem d above initial id pages body pos → Fread.Timer.regularSpec.post d out log → CallsTaskEntry out.store tid →
      RegistersKeptBut [19] out.values w → word out.values 0 ≠ 1 →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs log) (block 24 (b24 Img.place_read_checkpoint) w out.store stack))
    (next : ∀ prior d out log, HeaderReads obs c acc above initial id pages body 37 d prior →
      TimerItem d above initial id pages body 37 → LocalWord 28 d → Fread.Timer.regularSpec.post d out log →
      CallsTaskEntry out.store tid → CallsSegment L tid obs Q b (prior ++ callsObserved obs log)
        (block 13 (b13 Img.place_read_checkpoint) out.values out.store stack)) :
    CallsSegment L tid obs Q (64+headerItemCost 4 (64+headerItemCost 28 (headerItemCost 1 (headerItemCost 4 b)))) (acc ++ callsObserved obs rs)
      (block 3 (b3 Img.place_read_checkpoint) o.values o.store stack) := by
  have initialReads : HeaderReads obs c acc above initial id pages body 0 c acc := .start
  apply entry.versionWalkWith obs _ stack loc post task cfg
  · intro w keep bad; exact (short _ _ _ _ _ w initialReads entry post task keep bad).mono (by unfold headerItemCost; omega)
  intro d o₁ log₁ one edge ver word cfg' p₁ t₁
  have h₁ := initialReads.read entry post one .version edge
  apply ver.configWalkWith obs _ stack word p₁ t₁ cfg'
  · intro w keep bad; exact (short _ _ _ _ _ w h₁ ver p₁ t₁ keep bad).mono (by unfold headerItemCost; omega)
  intro d₂ o₂ log₂ one edge cfgItem size p₂ t₂
  have h₂ := h₁.read ver p₁ one .config edge
  apply cfgItem.classifierWalkWith obs _ stack size p₂ t₂
  · intro w keep bad; exact (short _ _ _ _ _ w h₂ cfgItem p₂ t₂ keep bad).mono (by unfold headerItemCost; omega)
  intro d₃ o₃ log₃ one edge cls size p₃ t₃
  have h₃ := h₂.read cfgItem p₂ one .classifier edge
  apply cls.groupWalkWith obs _ stack size p₃ t₃ (fun w => short _ _ _ _ _ w h₃ cls p₃ t₃)
  intro d₄ o₄ log₄ one edge group localWord pg tg
  exact next _ _ _ _ (h₃.read cls p₃ one .group edge) group localWord pg tg

end ProvableZdr.Llama2c.ReadCheckpoint
