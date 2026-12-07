import ProvableZdr.Llama2c.Musl.Fn.ExitDrainedGame
import ProvableZdr.Llama2c.Musl.Fn.ExitSlots

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Musl.Stdio

/-- The unlocked FILE globals are disjoint from the stack, exit lock and destructor flag. -/
theorem Geometry.writesApart {files c} (g : Geometry files c) (s : Slots c)
    (stack : StackApart c.mem files [(c.rsp-1024,1024)]) : StackApart c.mem files (writes c) := by
  have low := s.read.1
  have base := s.offset 1024 (by decide)
  have inner := s.offset 64 (by decide)
  change (c.rsp-1024).toNat=_ at base
  change (c.rsp-64).toNat=_ at inner
  have size := s.low.1
  have sub {p n} (h : Apart c.mem p n (c.rsp-1024) 1024) : Apart c.mem p n (c.rsp-64) 64 :=
    h.sub low (by omega) (by omega)
  constructor
  · intro r hr w hw
    rcases List.mem_cons.mp hw with rfl|static
    · exact sub (stack.cells r hr _ List.mem_cons_self)
    · exact g.ioApart.cells r hr w static
  · intro p hp w hw
    rcases List.mem_cons.mp hw with rfl|static
    · exact sub (stack.streams p hp _ List.mem_cons_self)
    · exact g.ioApart.streams p hp w static

/-- The same shutdown stack and global layout serves drained exits and
    exits at which stdout alone may hold pending bytes. -/
structure WindowFacts (x : ExitCtx) (drain : BitVec 64 → Prop) : Prop where
  invariant : StdioInv x.session (FileHeap.owns x.heap) x.files x.phase x.caller.mem
  windows : ∀ p, Musl.Stdio.Exit.Represented x.files p → FileAccess x.caller.mem p ∧
    ExitFile.consumed x.caller.mem p ∧ (drain p → ExitFile.drained x.caller.mem p)
  stackRead : Readable x.caller.mem (exitStack x.caller).1 exitStackBytes
  stackWrite : Writable image.code x.caller.mem (exitStack x.caller).1 exitStackBytes
  stackApart : StackApart x.caller.mem x.files [exitStack x.caller]
  unarmed : NoArmedTimer x.caller.mem

structure StdioSite (y : Musl.Stdio.Exit.CleanContext) (drain : BitVec 64 → Prop) : Prop where
  invariant : y.inv y.caller.mem
  room : StackWords.Room 4 y.caller
  away : StackApart y.caller.mem y.files (Musl.Stdio.Exit.scratch y.caller)
  windows : ∀ p, Musl.Stdio.Exit.Represented y.files p → FileAccess y.caller.mem p ∧
    ExitFile.consumed y.caller.mem p ∧ (drain p → ExitFile.drained y.caller.mem p)
  enter : Musl.Stdio.Exit.Entry y.caller
  apart : ∀ ptr∈Musl.Stdio.Exit.externalCells y.files, ∀ i : Musl.Stdio.Exit.Slot, Apart y.caller.mem ptr 8 (StackWords.slot y.caller i) 8
  ret : y.caller.Returnable
  unarmed : NoArmedTimer y.caller.mem

structure ShutdownLayout (x : ExitCtx) (c : ExitCall) (drain : BitVec 64 → Prop) : Prop where
  fini : ∀ w m, View c w m → ∀ a, a[4]=⟨64,word w 4-8⟩ → Crt.FiniArray.Layout ⟨a,push w m 17⟩
  stdio : ∀ w m, View c w m → ∀ a, a[4]=⟨64,word w 4-8⟩ →
    let y := cleanContext a (push w m 19) x.session x.heap x.files x.phase
    StdioSite y drain ∧ written x.session y.caller.mem=written x.session x.caller.mem ∧
      outputUsed x.session y.caller.mem=outputUsed x.session x.caller.mem

private theorem afterWindows {x : ExitCtx} {m W drain} (frame : KeptBytes x.caller.mem m W) (h : WindowFacts x drain)
    (away : StackApart x.caller.mem x.files W) {p} (rep : Musl.Stdio.Exit.Represented x.files p) :
    FileAccess m p ∧ ExitFile.consumed m p ∧ (drain p → ExitFile.drained m p) := by
  obtain ⟨file,consume,drained⟩ := h.windows p rep
  have same (off : Nat) (fit : off+8≤232) : field m p off 64=field x.caller.mem p off 64 := by
    apply frame.load (file.readAt off 8 fit (by decide)).1
    intro r hr; exact (file.apartFrame (away.streams p rep r hr).symm off 8 fit (by decide)).symm
  have local_ : FileAccess m p := ⟨frame.readable file.read,frame.writable file.write,by
    unfold Injective; rw [frame.space]; exact file.injective⟩
  exact ⟨local_,(same 8 (by decide)).trans (consume.trans (same 16 (by decide)).symm),
    fun hp => (same 40 (by decide)).trans ((drained hp).trans (same 56 (by decide)).symm)⟩

theorem Slots.apartSlot {c : ExitCall} (s : Slots c) {p n}
    (apart : Apart c.mem p n (c.rsp-64) 64) {i : Nat} (fits : i≤6) : Apart c.mem p n (siteSlot c i) 8 := by
  have ⟨lo,hi,cap⟩ := s.inScratch i fits
  exact apart.sub cap lo hi

theorem Slots.scratchApart {files} {c : ExitCall} {a : Call} {W} (s : Slots c) (aSp : a.rsp=c.rsp-16) (frame : KeptBytes c.mem a.mem W)
    (away : StackApart c.mem files (writes c)) : StackApart a.mem files (Musl.Stdio.Exit.scratch a) := by
  have shrink {p n} (wide : Apart c.mem p n (c.rsp-64) 64) (r) (member : r∈Musl.Stdio.Exit.scratch a) : Apart a.mem p n r.1 r.2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    dsimp only
    rw [slotAt aSp]
    exact Apart.of_space' frame.space (s.apartSlot wide (by omega))
  exact ⟨fun r hr => shrink (away.cells r hr _ List.mem_cons_self),fun p hp => shrink (away.streams p hp _ List.mem_cons_self)⟩

private theorem externalApart {x : ExitCtx} {c : ExitCall} {a : Call} {W drain} (h : WindowFacts x drain) (mem : c.mem=x.caller.mem)
    (s : Slots c) (aSp : a.rsp=c.rsp-16) (frame : KeptBytes c.mem a.mem W) (away : StackApart c.mem x.files (writes c)) :
    ∀ ptr∈Musl.Stdio.Exit.externalCells x.files, ∀ i : Musl.Stdio.Exit.Slot, Apart a.mem ptr 8 (StackWords.slot a i) 8 := by
  intro ptr hp i
  rw [slotAt aSp]
  apply Apart.of_space' frame.space
  apply s.apartSlot (i:=i.val) (fits:=by omega)
  rcases List.mem_append.mp hp with fixed|dynamic
  · have fixedWords : ∀ ptr∈([ListAdd.head]++Musl.Stdio.Exit.refs.map Prod.fst), (ptr,64)∈Refill.globalWords := by
      intro ptr member
      simp only [Musl.Stdio.Exit.refs,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl <;> decide
    simpa only [Nat.reduceDiv] using (away.cells (ptr,64) (fixedWords ptr fixed) (c.rsp-64,64) List.mem_cons_self)
  · obtain ⟨f,member,rfl⟩ := List.mem_map.mp dynamic
    have rep : Musl.Stdio.Exit.Represented x.files f.ptr := .inr (.inr (.inr ⟨f,member,rfl⟩))
    have access : FileAccess c.mem f.ptr := mem ▸ (h.windows _ rep).1
    exact (access.apartFrame (away.streams f.ptr rep _ List.mem_cons_self).symm 112 8 (by decide) (by decide)).symm

/-- The linked destructor table and its writable stack at the actual post-weak-hook
continuation of exit. The geometry suffices before stdio shutdown is initialized. -/
theorem Geometry.finiLayout {files c w m} (g : Geometry files c) (slots : Slots c)
    (v : View c w m) (a : Regs) (sp : a[4] = ⟨64,word w 4-8⟩)
    (slotWr : Writable image.code m (word w 4-8) 8) : Crt.FiniArray.Layout ⟨a,push w m 17⟩ := by
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  let child : Call := ⟨a,push w m 17⟩
  have addr : child.rsp=c.rsp-16 := by
    change a[4].get 64 = _
    rw [sp, Value.get_mk64,v.sp]; bv_omega
  have fr : KeptBytes c.mem child.mem (writes c) := v.pushFrame low 17
  have globals := g.globals.afterWrites fr g.tableApart g.weakApart
  have sep {p n} (h : Apart c.mem p n (c.rsp-64) 64) (i : Fin 7) : Apart child.mem p n (Crt.FiniArray.slot child i) 8 := by
    unfold Crt.FiniArray.slot; rw [slotAt addr]; exact Apart.of_space' fr.space (slots.apartSlot h (by omega))
  exact ⟨slots.returnable v sp slotWr (by decide +kernel : (pc 17).toNat<Memory.userLimit),
    slots.room fr addr (Nat.le_refl 6),globals.array,globals.flag,globals.weak,
    fun i _ => sep (g.tableApart _ List.mem_cons_self) i, fun i _ => sep (g.weakApart _ List.mem_cons_self) i,
    fun i _ => (sep g.flagApart i).symm⟩

/-- All local game premises follow from fixed entry geometry. No
    after-callback or quantified intermediate store needs certification. -/
theorem Geometry.shutdown {x : ExitCtx} {c drain} (g : Geometry x.files c) (h : WindowFacts x drain)
    (args : c.args=x.caller.args) (mem : c.mem=x.caller.mem) (entry : Entry c) : ShutdownLayout x c drain := by
  have sameSp : c.rsp=x.caller.rsp := congrArg (fun v : Regs => v[4].get 64) args
  have slots : Slots c := ⟨by rw [mem,sameSp]; exact h.stackRead,by rw [mem,sameSp]; exact h.stackWrite,g.stackSlots⟩
  have low : StackLow c := ⟨Nat.le_trans (by decide) slots.low.1,slots.low.2⟩
  have wide := g.writesApart slots (by rw [mem,sameSp]; exact h.stackApart)
  have slotWr {w m} (v : View c w m) : Writable image.code m (word w 4-8) 8 := by
    have eq : word w 4-8=c.rsp-16 := by rw [v.sp]; bv_omega
    exact eq ▸ v.frame.writable (entry.push (c.rsp-16,8) (by simp)).2
  have stack {w m} (v : View c w m) {a : Regs} (atSp : a[4]=⟨64,word w 4-8⟩) (i : Nat) :
      (Call.mk a (push w m i)).rsp=c.rsp-16 := by
    change a[4].get 64=_; rw [atSp,Value.get_mk64,v.sp]; bv_omega
  constructor
  · intro w m v a sp
    exact g.finiLayout slots v a sp (slotWr v)
  · intro w m v a sp
    let y := cleanContext a (push w m 19) x.session x.heap x.files x.phase
    have addr : y.caller.rsp=c.rsp-16 := stack v sp 19
    have fr : KeptBytes c.mem y.caller.mem (writes c) := v.pushFrame low 19
    have fr' : KeptBytes x.caller.mem y.caller.mem (writes c) := mem ▸ fr
    have wide' : StackApart x.caller.mem x.files (writes c) := mem ▸ wide
    have inv := h.invariant.afterStack fr' wide'
    have away := slots.scratchApart addr fr wide
    have room := slots.room (a:=y.caller) fr addr (by decide : 4≤6)
    have enter : Musl.Stdio.Exit.Entry y.caller := by
      refine ⟨room,inv.needLocks,?_⟩
      intro i
      rw [slotAt addr]
      have local_ : Apart c.mem ListAdd.need 1 (c.rsp-64) 64 := by
        simpa only [Nat.reduceDiv] using (wide.cells (ListAdd.need,8) (by decide) (c.rsp-64,64) List.mem_cons_self)
      exact Apart.of_space' fr.space (slots.apartSlot local_ (by omega))
    have writtenEq : written x.session y.caller.mem=written x.session x.caller.mem := by
      obtain ⟨_,eq⟩ := fr'.eq; rw [eq]; rfl
    refine ⟨⟨inv,room,away,fun p rep => afterWindows fr' h wide' rep,enter,externalApart h mem slots addr fr wide,
      slots.returnable v sp (slotWr v) (by decide +kernel : (pc 19).toNat<Memory.userLimit),?_⟩,writtenEq,?_⟩
    · obtain ⟨_,eq⟩ := fr'.eq; apply h.unarmed.of_openFiles; rw [eq]
    · unfold outputUsed
      rw [writtenEq,Musl.Stdio.KeptBytes.pending fr' h.invariant.staticOut (wide'.streams _ (.inr (.inl rfl))),
        Musl.Stdio.KeptBytes.pending fr' h.invariant.staticErr (wide'.streams _ (.inr (.inr (.inl rfl))))]

theorem Geometry.layout {x : ExitCtx} {c} (g : Geometry x.files c) (h : ProvableZdr.Llama2c.ExitReady x)
    (args : c.args=x.caller.args) (mem : c.mem=x.caller.mem) (entry : Entry c) : DrainedLayout x c := by
  have facts : WindowFacts x (fun _ => True) :=
    ⟨h.invariant,fun p hp => ⟨(h.windows p hp).1,(h.windows p hp).2.2,fun _ => (h.windows p hp).2.1⟩,
      h.stackRead,h.stackWrite,h.stackApart,h.unarmed⟩
  have layout := g.shutdown facts args mem entry
  refine ⟨layout.fini,?_,g.process⟩
  intro w m v a sp
  obtain ⟨y,_,_⟩ := layout.stdio w m v a sp
  exact ⟨y.invariant,⟨y.room,y.away,fun p hp => ⟨(y.windows p hp).1,(y.windows p hp).2.2 trivial,(y.windows p hp).2.1⟩⟩,
    y.enter,y.apart,y.ret,y.unarmed⟩

/-- Strengthening the individual call precondition with entry geometry closes
    the drained shutdown contract for every caller satisfying that precondition. -/
def checkedReady (x : ExitCtx) : Prop :=
  ProvableZdr.Llama2c.ExitReady x ∧ ∃ c : ExitCall, c.args=x.caller.args ∧ c.mem=x.caller.mem ∧ Entry c ∧ Geometry x.files c

theorem checkedExit : SatisfiesCalls image "exit" (withReady checkedReady) := by
  apply satisfiesOfLayout
  intro x ready
  obtain ⟨h,c,args,mem,entry,g⟩ := ready
  exact ⟨h,c,args,mem,entry,g.layout h args mem entry⟩

/-- Recover B's exact spec if its public entry precondition supplies the geometry. -/
theorem satisfiesOfGeometry (inputs : ∀ (x : ExitCtx), ProvableZdr.Llama2c.ExitReady x →
    ∃ c : ExitCall, c.args=x.caller.args ∧ c.mem=x.caller.mem ∧ Entry c ∧ Geometry x.files c) :
    SatisfiesCalls image "exit" exitSpec := by
  apply satisfiesOfLayout (P:=ProvableZdr.Llama2c.ExitReady)
  intro x h
  obtain ⟨c,args,mem,entry,g⟩ := inputs x h
  exact ⟨h,c,args,mem,entry,g.layout h args mem entry⟩

/-- Setup may retain every earlier diagnostic reply while using the empty
    shutdown transcript at the actual exit. -/
theorem silentContract : SatisfiesCalls image "exit" (silentSpec ProvableZdr.Llama2c.ExitReady) := by
  apply silentOfLayout
  intro x h
  obtain ⟨c,args,mem,entry,g⟩ := h.entry
  exact ⟨h,c,args,mem,entry,g.layout h args mem entry⟩

/-- B's public drained exit contract, including setup's status-one path. -/
theorem drainedContract : SatisfiesCalls image "exit" exitSpec :=
  satisfiesOfGeometry fun _ h => h.entry

end ProvableZdr.Llama2c.Exit.History
