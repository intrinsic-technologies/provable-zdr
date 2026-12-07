import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderFrame
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderModeWrites
import ProvableZdr.Llama2c.Musl.Stdio.FdopenAlloc

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem checkpointLinksAfterFopen {a : Fdopen.Context} {mid nominal out : Fdopen.Out} {H}
    (init : Fdopen.InitializedAt a mid nominal H) (empty : a.old=0)
    (same : word out.values 0=word nominal.values 0) (success : word out.values 0≠0)
    (elapsed : TimersExpired nominal.store out.store) :
    Linked out.store 0 (memLoad out.store ListAdd.head 64) [⟨word out.values 0,.checkpoint⟩] := by
  rcases init.2.2 with ⟨zero,_,_⟩|⟨_,_,opened,_⟩
  · exact (success (same.trans zero)).elim
  · have load := Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1
    rw [same]
    exact ⟨(load _ _).trans opened.head,(load _ _).trans opened.prev,(load _ _).trans (opened.next.trans empty)⟩

private theorem callbackRetained {c above initial id pages body pos n m prior a out log}
    (it : TimerItem c above initial id pages body pos) (errno : Musl.errnoSlotOf c.args c.mem=0x4180ac)
    (past : Fread.Timer.History c n m prior) (lt : n.toNat < (Fread.size c).toNat)
    (step : Fread.Timer.RefillStep c n m a out log) :
    RegularRetained c.mem (Fread.fp c) [⟨Fread.fp c,.checkpoint⟩] (ReadFile.footprint a.caller a.buf) := by
  let h := it.room
  obtain ⟨mid,mode,v,regs,child⟩ := step.oriented
  have atMode := (it.state.timerHistory h it.whole it.ready.entry it.below it.statics past).2
  have live := atMode.oriented h mode child
  have ready := step.ready
  have errOff := it.state.errnoFile
  change NumDisjoint (Musl.errnoSlotOf c.args c.mem,4) _ at errOff
  rw [errno] at errOff
  have fs := callbackFS regs child
  have buf : a.buf=checkpointBuf c := by
    have b := ready.input.buffer; rw [child.file,live.file.buf] at b; exact b.symm
  have room := h.callbackAccess child live.view lt it.whole (fs ▸ live.tls)
    (fs ▸ live.tpFile) (fs ▸ live.tpErrno) (fs ▸ live.errnoFile)
  have err := (callbackPreparedTls (buf:=checkpointBuf c) child (h.window.of_space live.view) (fs ▸ live.tls)).2
  rw [fs,live.errnoEntry,errno] at err
  apply regularWrites h.window h.allocated.1 h.offStack it.below it.statics errOff
  intro x hx
  rcases callbackFootprintWithLinks h child lt x (buf ▸ hx) with stack|dest|file|rfl
  · left; unfold Within; dsimp only; rw [h.window.base]
    have low := h.window.low; omega
  · left; unfold Within; dsimp only; rw [h.window.base]
    have low := h.window.low; have lo := h.destLow; have hi := h.destHigh; omega
  · exact .inr (.inl file)
  · right; right; rw [fs,err]

theorem TimerItem.linkAtReturn {c above initial id pages body pos o rs}
    (it : TimerItem c above initial id pages body pos) (errno : Musl.errnoSlotOf c.args c.mem=0x4180ac)
    (post : Fread.Timer.regularSpec.post c o rs) (off : Nat) (member : off ∈ [104,112]) :
    field o.store (Fread.fp c) off 64 = field c.mem (Fread.fp c) off 64 := by
  let fp := Fread.fp c
  let files : List OpenFileSlot := [⟨fp,.checkpoint⟩]
  have choice : off = 104 ∨ off = 112 := by simpa using member
  have bound : off + 8 ≤ Musl.Stdio.fileBytes := by rcases choice with rfl|rfl <;> decide
  have low := (fileAccessOf it.state.file it.room.window.injective).readAt off 8 bound (by decide)
  have err := it.state.errnoFile
  change NumDisjoint (Musl.errnoSlotOf c.args c.mem,4) _ at err
  rw [errno] at err
  have modeGeom := regularWrites it.room.window it.room.allocated.1 it.room.offStack it.below it.statics err it.room.modeParts
  have apart {ws k} (geom : RegularRetained c.mem fp files ws) (view : Memory.space k = Memory.space c.mem) :
      ∀ w ∈ ws, Apart k (fp+BitVec.ofNat 64 off) 8 w.1 w.2 := fun w hw =>
    Apart.of_space' view (geom.links ⟨fp,.checkpoint⟩ (by simp [files]) off member w hw)
  have modeEq {m out} (mode : Fread.ModeResult c m out) (view : Memory.space m = Memory.space c.mem) :
      field out.store fp off 64 = field m fp off 64 :=
    mode.exactFrame.load low.1 (apart modeGeom view)
  have refill {n m log a out rs} (past : Fread.Timer.History c n m log)
      (lt : n.toNat < (Fread.size c).toNat) (step : Fread.Timer.RefillStep c n m a out rs) :
      field out.store fp off 64 = field m fp off 64 := by
    obtain ⟨mid,mode,_,_,child⟩ := step.oriented
    have view := (it.state.timerHistory it.room it.whole it.ready.entry it.below it.statics past).2.view
    have link : KeptBytes mid.store a.caller.mem [(Fread.childSlot c,8)] := child.memory ▸ KeptBytes.store ..
    have v := mode.exactFrame.space.trans view
    have back := (ReadFile.timerPostMemory step.result step.ready).2 _ 64 low.1
      (apart (callbackRetained it errno past lt step) (link.space.trans v))
    apply back.trans
    apply Eq.trans _ (modeEq mode view)
    exact link.load low.1 (fun w hw => List.mem_singleton.mp hw ▸ apart modeGeom v _ List.mem_cons_self)
  have hist {n m log} (past : Fread.Timer.History c n m log) : field m fp off 64 = field c.mem fp off 64 := by
    induction past with
    | start buf =>
      apply buf.fieldEq it.ready.entry (it.room.retained it.below it.statics) it.state.file
        (.inr (.inr (.inr ⟨⟨fp,.checkpoint⟩,by simp [fp],rfl⟩))) _ _ (by decide) bound
      exact .inr (by rcases choice with rfl|rfl <;> decide)
    | next past step nz ih =>
      obtain ⟨_,_,_,_,child⟩ := step.oriented
      have le := (it.state.timerHistory it.room it.whole it.ready.entry it.below it.statics past).1
      have lt := Nat.lt_of_le_of_ne le (fun eq => step.ready.input.positive (by rw [child.count,BitVec.eq_of_toNat_eq eq.symm,BitVec.sub_self]; rfl))
      exact (refill past lt step).trans ih
  obtain ⟨nominal,_,result,_,elapsed,_⟩ := post
  apply (Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 _ 64).trans
  cases result with
  | full past _ => exact hist past
  | sticky past _ stop _ =>
    obtain ⟨_,mode,_,store⟩ := stop
    rw [store]
    exact (modeEq mode (it.state.timerHistory it.room it.whole it.ready.entry it.below it.statics past).2.view).trans (hist past)
  | stopped past lt step _ store _ => rw [store]; exact (refill past lt step).trans (hist past)

theorem TimerItem.linksAtPush {c above initial id pages body pos o rs w}
    (it : TimerItem c above initial id pages body pos) (errno : Musl.errnoSlotOf c.args c.mem=0x4180ac)
    (post : Fread.Timer.regularSpec.post c o rs) (regs : HeaderRegs o.values w) (pc : Ptr)
    (head : Readable c.mem ListAdd.head 8)
    (links : Linked c.mem 0 (memLoad c.mem ListAdd.head 64) [⟨Fread.fp c,.checkpoint⟩]) :
    let k := memStore o.store (slot w) pc
    Linked k 0 (memLoad k ListAdd.head 64) [⟨Fread.fp c,.checkpoint⟩] := by
  obtain ⟨h,p,n⟩ := links
  let push := KeptBytes.store o.store (slot w) pc
  have slotEq := (it.returnSlot post regs).1
  have returned := it.returnedState post
  have win := it.room.window.of_space returned.view
  have low := it.below
  have depth := it.room.window.low
  have headAfter := it.staticLoad post (bits:=64) head (by unfold Within; decide) (errno ▸ by decide)
  have headPush : memLoad (memStore o.store (slot w) pc) ListAdd.head 64 = memLoad o.store ListAdd.head 64 := by
    apply push.load head.1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [slotEq]
    apply win.injective.apart head.1 (it.locals.sub (Nat.le_refl _) (by omega : c.rsp.toNat+8≤c.rsp.toNat+96)).1
    left; change 0x4177c0+8 ≤ c.rsp.toNat
    change 0x416fc0+0x1048≤c.rsp.toNat-2208 at low; omega
  have access := fileAccessOf returned.file win.injective
  have sep := Apart.of_space' returned.view (it.room.stackFile (k:=0) (n:=8) (by decide) (by have := it.localsFit; omega))
  have link (off : Nat) (member : off ∈ [104,112]) :
      field (memStore o.store (slot w) pc) (Fread.fp c) off 64=field c.mem (Fread.fp c) off 64 := by
    have fit : off+8≤232 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl <;> decide
    apply Eq.trans _ (it.linkAtReturn errno post off member)
    apply push.load (access.readAt off 8 fit (by decide)).1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [slotEq]; simpa using (access.apartFrame sep off 8 fit (by decide)).symm
  exact ⟨headPush.trans (headAfter.trans h),(link 104 (by decide)).trans p,(link 112 (by decide)).trans n⟩

end ProvableZdr.Llama2c.ReadCheckpoint
