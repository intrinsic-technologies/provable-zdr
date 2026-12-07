import ProvableZdr.Llama2c.Musl.Stdio.FopenTrace

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem kernelPhase {a b tid ptr token} (h : OpenEntry.KernelRoom a ptr token) (phase : PhaseChanged a b tid)
    (cur : a.current=some tid) : Nonempty (OpenEntry.KernelRoom b ptr token) := by
  have sel := (phase.memory cur).1.trans h.selected
  have tbl := Close.phase_table phase cur
  have nk := phase.noKvm h.noKvm
  have avail : OpenLookup.Available b (if token then 4 else 3) := fun tab found => h.available tab (tbl.symm.trans found)
  obtain ⟨t,p,found,_,_,rfl⟩ := phase
  have old : a.currentTask?=some t := by simp [KernelData.currentTask?,cur,found]
  have updated : (a.setTask tid {t with phase:=p}).currentTask?=some {t with phase:=p} := by
    simp [KernelData.currentTask?,cur,task?_setTask]
  have process : (a.setTask tid {t with phase:=p}).currentProcess?=a.currentProcess? := by
    rw [KernelData.currentProcess?,updated,KernelData.currentProcess?,old]; rfl
  have cwd : (a.setTask tid {t with phase:=p}).currentFsContext?=a.currentFsContext? := by
    rw [KernelData.currentFsContext?,updated,KernelData.currentFsContext?,old]; rfl
  exact ⟨⟨_,h.proc,h.limit,h.space,h.table,h.ctx,updated,process.trans h.process,h.descriptorLimit,sel,tbl.trans h.descriptors,
    cwd.trans h.cwd,h.mapped,nk,h.path,avail⟩⟩

abbrev input (c : Call) := OpenEntry.requestMem c
abbrev normalInput (c : Call) := memStore (input c) (slot c (6 : Slot)) normPC

/-- The errno helper uses the thread pointer and three particular scratch words.
Its normalizer contract is needed only at the release stack and FS base. -/
structure ErrorRoom (c : Call) : Prop where
  normalizer : ∀ u : Regs, word u 4=slot c (6 : Slot) → word u 53=word c.args 53 →
    Musl.SyscallRetErrorOk image.code (u,normalInput c)
  away : ∀ i : Slot, i.val≤4 → Apart (input c) (slot c i) 8 (Musl.errnoSlot (normalInput c) (word c.args 53)) 4

structure ReplyMemory (c : Call) (m : KernelData) : Prop where
  space : m.currentSpace?=(input c).currentSpace?
  backing : m.backing=(input c).backing

theorem ReplyMemory.after {c k tid m raw ckpt tok token dst z}
    (first : PhaseChanged (input c) m tid) (cur : m.current=some tid)
    (out : OpenEntry.Returned m token ckpt tok raw k) (last : PhaseChanged k dst tid) (eq : z=dst) : ReplyMemory c z := by
  subst z
  have mem := memory out
  have from_ := first.memory (first.current.symm.trans cur)
  have to_ := last.memory (mem.1.trans cur)
  exact ⟨to_.1.trans (mem.2.2.2.2.2.trans from_.1),to_.2.trans (mem.2.2.2.1.trans from_.2)⟩

private theorem sameStore {n : Nat} {a b : KernelData} (space : b.currentSpace?=a.currentSpace?) (backing : b.backing=a.backing)
    (p : Ptr) (v : BitVec n) : (memStore b p v).currentSpace?=(memStore a p v).currentSpace? ∧
      (memStore b p v).backing=(memStore a p v).backing := by
  unfold memStore
  generalize List.range (n/8)=indices
  induction indices generalizing a b with
  | nil => exact ⟨space,backing⟩
  | cons i rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · change (LinuxUser.Machine.Platform.writeByte b _ _).currentSpace?=(LinuxUser.Machine.Platform.writeByte a _ _).currentSpace?
      unfold LinuxUser.Machine.Platform.writeByte; rw [space]; split <;> exact space
    · change (LinuxUser.Machine.Platform.writeByte b _ _).backing=(LinuxUser.Machine.Platform.writeByte a _ _).backing
      unfold LinuxUser.Machine.Platform.writeByte; rw [space]; split <;> simp only [backing]


set_option maxRecDepth 4096 in
theorem geom {c m v} (h : OpenEntry.Room c) (e : ErrorRoom c) (r : Saved c v) (eq : ReplyMemory c m) :
    NormRoom v m ∧ Footer c m ∧ Writable code m (slot c (6 : Slot)) 8 ∧
      ∀ i : Slot, i.val≤4 → ∀ x∈normRanges v m, Apart m (slot c i) 8 x.1 x.2 := by
  have reg : word v 4-8=slot c (6 : Slot) := by rw [r.sp]; unfold slot; dsimp; bv_omega
  have fs : word v 53=word c.args 53 := congrArg Prod.fst r.ctrl
  have current := congrArg (·.getD {}) eq.space
  have held := save_kept c (OpenEntry.requestSpills c) c.mem
  have view : Memory.space m=Memory.space c.mem := current.trans held.space
  have rd := h.room.read (6 : Slot)
  have wr := h.room.write (6 : Slot) (by decide)
  have link : Writable code m (slot c (6 : Slot)) 8 := ⟨wr.1,Accessible.of_space' view wr.2.1,fun a ha => Apart.of_space' view (wr.2.2 a ha)⟩
  have spilledView : Memory.space (spilled v m)=Memory.space (normalInput c) :=
    (space_memStore ..).trans (current.trans (space_memStore ..).symm)
  have same : (spilled v m).currentSpace?=(normalInput c).currentSpace? ∧ (spilled v m).backing=(normalInput c).backing := by
    unfold spilled normalInput; rw [reg]; exact sameStore eq.space eq.backing _ _
  have errno : Musl.errnoSlot (spilled v m) (word v 53)=Musl.errnoSlot (normalInput c) (word c.args 53) := by
    unfold Musl.errnoSlot; rw [fs,Musl.memLoad_of_memory same.1 same.2]
  refine ⟨⟨reg ▸ ⟨rd.1,Accessible.of_space' view rd.2⟩,reg ▸ link,?_⟩,(footer h).ofMemory eq.space eq.backing,link,?_⟩
  · intro _ u sp fs'
    have ok := e.normalizer u (sp.trans reg) (fs'.trans fs)
    have slotEq : Musl.errnoSlot (spilled v m) (word u 53)=Musl.errnoSlot (normalInput c) (word u 53) := by
      rw [fs',fs]; exact fs ▸ errno
    rcases ok with ⟨low,saved,call_,thread,slot_,as_,al_,ap_⟩
    have reads {a n} (old : Readable (normalInput c) a n) : Readable (spilled v m) a n :=
      ⟨old.1,Accessible.of_space' spilledView old.2⟩
    have writes {a n} (old : Writable image.code (normalInput c) a n) : Writable image.code (spilled v m) a n :=
      ⟨old.1,Accessible.of_space' spilledView old.2.1,fun a h => Apart.of_space' spilledView (old.2.2 a h)⟩
    refine ⟨low,⟨writes saved.1,reads saved.2⟩,⟨writes call_.1,reads call_.2⟩,reads thread,?_,
      fun a ha w hw => Apart.of_space' spilledView (as_ a ha w hw),
      fun a ha w hw => Apart.of_space' spilledView (al_ a ha w hw),?_⟩
    · change Writable _ _ (Musl.errnoSlot _ (word u 53)) 4; rw [slotEq]; exact writes slot_
    intro a ha w hw; change w∈[(_,4)] at hw
    rw [show (Musl.errnoSlot (spilled v m) (u[53].get 64))=Musl.errnoSlot (normalInput c) (u[53].get 64) from slotEq] at hw
    exact Apart.of_space' spilledView (ap_ a ha w hw)
  · intro i hi x hx
    have loc (j : Slot) (hj : 4<j.val) := Apart.of_space' view (h.room.apart i j (by intro a; subst j; omega))
    have s8 : word v 4-8-16=slot c (8 : Slot) := by rw [r.sp]; unfold slot; dsimp; bv_omega
    have s10 : word v 4-8-32=slot c (10 : Slot) := by rw [r.sp]; unfold slot; dsimp; bv_omega
    rw [reg] at s8 s10
    simp only [normRanges,reg,s8,s10,errno,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact loc 6 (by decide)
    · exact loc 8 (by decide)
    · exact loc 10 (by decide)
    · exact Apart.of_space' current (e.away i hi)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
