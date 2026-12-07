import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Tell
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.OffsetMemory
namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Basic Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
set_option maxRecDepth 14000
section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    {e : Entry a 13 37 0x40204c c ds x} {now z o rs w args seek}
    {s : AtSeek e now z o rs w args seek} {q y mid log v tell}

/-- The concrete FILE and caller stack remain fixed through both offset calls. -/
theorem AtTell.regs (t : AtTell s q y mid log v tell) :
    tell.caller.rsp = c.rsp ∧ Ftell.fp tell.caller = Fread.fp c ∧ ReaderCallEntry l ds0 tell.caller.args := by
  have slotEq : slot mid.values = seek.caller.rsp := by unfold slot; rw [t.post.1.1.2.1]; bv_omega
  have sp : tell.caller.rsp = c.rsp := t.caller ▸ t.move.2.1.trans (slotEq.trans s.inputs.rsp)
  refine ⟨sp,?_,sp.trans e.regs.rsp,?_⟩
  · rw [t.caller]; exact t.move.1.trans (t.post.1.1.2.2.1.trans (s.inputs.rbx.trans s.inputs.same))
  · rw [t.caller]
    exact (congrArg (Value.get 64) (t.move.2.2.get 53 (by decide) (by decide))).trans
      ((congrArg Prod.fst t.post.1.1.2.2.2.2.2.2.2.2).trans s.inputs.regs.fs)

theorem AtTell.told {out replies} (t : AtTell s q y mid log v tell) (loc : LocalWord 28 c)
    (post : Ftell.Public.Timer.spec.post tell out replies) :
    ∀ k, TimersExpired out.store k → ToldAt p pages 488 blank [] [] {out with store:=k} := by
  intro k time
  obtain ⟨n,opened,r,result,nz,fst⟩ := a.opened
  have zeroLog (rs : List (KernelState × Decision)) : callsObserved blank rs = [] := by
    induction rs with
    | nil => rfl
    | cons hd tl ih => exact ih
  refine ⟨n,opened,r,first,tell,[],replies,result,nz,fst,?_,t.ready,t.id,t.offset,t.length,
    t.zero,ftellPostTime post time,by simp [zeroLog]⟩
  rw [zeroLog,List.append_nil]
  exact ⟨[],c,o,rs,log,e.reads,e.item,loc,s.post,
    ⟨w,args,seek,mid,v,s.keep,s.one,s.move,s.caller,s.ready,t.post,t.move,t.caller⟩,by simp [zeroLog]⟩

theorem AtTell.registers {out replies} (t : AtTell s q y mid log v tell)
    (post : Ftell.Public.Timer.spec.post tell out replies) :
    slot out.values = c.rsp ∧
    (∀ (j : Nat) (hj : j < Reg.count), j ∈ [5,12,13,14,15,53] → word out.values j hj = word c.args j hj) ∧
    (savedControls out.values).2 = (savedControls c.args).2 ∧ out.values[22].get 1 = 0 := by
  have same {f : Call} {out} (abi : f.Returns out) :
      ∀ (j : Nat) (hj : j < Reg.count), j ∈ [5,12,13,14,15,53] → word out.values j hj = word f.args j hj := by
    intro j hlt hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    obtain ⟨_,bp,r12,r13,r14,r15,controls⟩ := abi.2.2
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact bp | exact r12 | exact r13 | exact r14 | exact r15 | exact congrArg Prod.fst controls
  have rb := (TimerItem.returnedABI s.post).1
  have sk := t.post.1.1
  have tl := post.1.1
  have ks (i : Nat) (lt : i < Reg.count) (h1 : i ∉ [19]) (h2 : i ∉ [0,2,4,6,7]) :
      args[i] = o.values[i] := (s.move.2.2.2.2.get i lt h2).trans (s.keep.get i lt h1)
  have hold (i : Nat) (lt : i < Reg.count) (clean : i ∉ [4,7]) := t.move.2.2.get i lt clean
  have sa := congrArg Call.args s.caller
  have ta := congrArg Call.args t.caller
  change seek.caller.args = args at sa
  change tell.caller.args = v at ta
  refine ⟨?_,?_,?_,?_⟩
  · unfold slot; rw [tl.2.1,t.regs.1]; bv_omega
  · intro j hlt hj
    have facts : ∀ j ∈ ([5,12,13,14,15,53] : List Nat), j < Reg.count ∧ j ∉ [19] ∧ j ∉ [0,2,4,6,7] ∧ j ∉ [4,7] := by decide
    obtain ⟨lt,h1,h2,h3⟩ := facts j hj
    rw [same tl j hlt hj,ta,show word v j hlt = word mid.values j hlt from congrArg (Value.get 64) (hold j lt h3),
      same sk j hlt hj,sa,show word args j hlt = word o.values j hlt from congrArg (Value.get 64) (ks j lt h1 h2),same rb j hlt hj]
  · have h := (congrArg Prod.snd tl.2.2.2.2.2.2.2.2)
    rw [ta] at h
    have h' := (congrArg Prod.snd sk.2.2.2.2.2.2.2.2)
    rw [sa] at h'
    unfold savedControls at h h' ⊢
    rw [h,hold 39 (by decide) (by decide),h',ks 39 (by decide) (by decide) (by decide)]
    exact (congrArg Prod.snd rb.2.2.2.2.2.2.2.2 : (savedControls o.values).2 = (savedControls c.args).2)
  · rw [post.2,ta,hold 22 (by decide) (by decide),t.post.2,sa,ks 22 (by decide) (by decide) (by decide)]
    exact (TimerItem.returnedABI s.post).2

theorem AtTell.cells {out replies} (t : AtTell s q y mid log v tell)
    (post : Ftell.Public.Timer.spec.post tell out replies) :
    Memory.space out.store = Memory.space o.store ∧ out.store.pipes = o.store.pipes ∧
    ∀ ptr bits, Readable o.store ptr (bits/8) → OffsetCell c.rsp (Fread.fp c) ptr (bits/8) →
      memLoad out.store ptr bits = memLoad (Llama2c.ReadCheckpoint.groupWord w o.store) ptr bits := by
  have sp : slot w = c.rsp := (e.item.returnSlot s.post (HeaderRegs.tests s.keep (changed:=[]) (fun _ _ => rfl) (by decide))).1
  have midsp : slot mid.values = c.rsp := by unfold slot; rw [t.post.1.1.2.1,s.inputs.rsp]; bv_omega
  have glob := KeptBytes.store o.store (0x417324 : Ptr) (memLoad o.store (word w 4+28) 32)
  have sf : KeptBytes o.store seek.caller.mem _ := s.caller ▸ seekFrame w args o.store
  have tf : KeptBytes mid.store tell.caller.mem [(slot mid.values,8)] := by rw [t.caller]; exact KeptBytes.store mid.store (slot mid.values) (0x402077 : Ptr)
  have sv := (TimerReader.seekOffset s.ready t.post.1).view
  have tv := (TimerReader.tellOffset post.1).view
  have midView := sv.trans sf.space
  have base := e.item.room.window.of_space (e.item.returnedState s.post).view
  have pipes {k m W} (h : KeptBytes k m W) : m.pipes=k.pipes := by obtain ⟨_,eqn⟩ := h.eq; rw [eqn]
  refine ⟨tv.trans (tf.space.trans midView),(ftellPipes post.1).trans ((pipes tf).trans
    ((fseekPipes t.post.1).trans (pipes sf))),?_⟩
  intro ptr bits rd cell
  have rdMid := Musl.Stdio.Exit.readableOfSpace midView rd
  rw [postTellLoad t.ready post.1 t.regs.1 (base.of_space (tf.space.trans midView)) (tf.readable rdMid) cell]
  rw [t.caller]
  change memLoad (memStore mid.store (slot mid.values) (0x402077 : Ptr)) ptr bits = _
  rw [midsp,pushSlotLoad _ (base.of_space midView) rdMid cell]
  have buf := e.item.room.allocated.1
  have cap : (Fread.fp c).toNat+Musl.Stdio.fileBytes ≤ Memory.userLimit :=
    Nat.le_trans (Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _) buf
  rw [postSeekLoad s.ready t.post.1 s.inputs.rsp s.inputs.same (base.of_space sf.space) (sf.readable rd) cap cell,s.caller]
  change memLoad (memStore _ (slot w) (0x40206f : Ptr)) ptr bits = _
  rw [sp,pushSlotLoad _ (base.of_space glob.space) (glob.readable rd) cell]
end
end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
