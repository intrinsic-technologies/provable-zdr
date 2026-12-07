import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointOpenLocks
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderLinks
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng

/-- The head cell and both link fields belong to the single FILE returned
    by this fopen, including after the push at the magic-word call. -/
theorem FileOrigin.magicLinks {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    {n o r first} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) (first_ : First o first) :
    Linked first.mem 0 (memLoad first.mem ListAdd.head 64) [⟨Fread.fp first,.checkpoint⟩] := by
  have before := checkpointLinksAfterFopen opened.initialized origin.empty opened.same nz (opened.times nz)
  obtain ⟨_,_,alloc⟩ := checkpointOpenedAllocation p.heap opened.initialized opened.same nz (opened.times nz)
  obtain ⟨w,regs,args,mem⟩ := first_
  have f := origin.openFrame opened nz
  have locks := p.openLocks opened nz
  have sp : slot w = slot o.values := congrArg (fun a : Value => a.get 64 - 8) (regs.get 4 (by decide) (by decide))
  have ptr : Fread.fp first = word o.values 0 := args.2.2.2.1.trans (congrArg (Value.get 64) (regs.get 0 (by decide) (by decide)))
  let fp := word o.values 0
  have fr : KeptBytes o.store first.mem [(slot w,8)] := mem ▸ KeptBytes.store ..
  have wr := f.locals.sub (b:=slot o.values) (Nat.le_refl _) (by omega : (slot o.values).toNat+8 ≤ (slot o.values).toNat+96)
  have window : InWindow (slot o.values) 2208 488 (slot w,8) := ⟨0,by decide,(by decide : 8 ≤ 0+488),by simpa using sp⟩
  have away := alloc.apart (windowRange (slot o.values) 2208 488) f.layout.stackForeign
  have fieldKept (off : Nat) (pos : off+8 ≤ 232) : field first.mem fp off 64 = field o.store fp off 64 := by
    have addr := toNat_add_ofNat alloc.read.1 (i:=off) (by change off < 1264; omega)
    change (fp+BitVec.ofNat 64 off).toNat = fp.toNat+off at addr
    have lim : fp.toNat+1264 ≤ Memory.userLimit := alloc.read.1
    apply fr.load_disj f.window.injective (by change (fp+BitVec.ofNat 64 off).toNat+8 ≤ _; rw [addr]; omega)
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    refine ⟨sp ▸ wr.1,NumDisjoint.within ?_ (HeapHere.within f.window window) away⟩
    change fp.toNat ≤ _ ∧ _ + 8 ≤ fp.toNat+1264
    rw [addr]; omega
  have head : memLoad first.mem ListAdd.head 64 = memLoad o.store ListAdd.head 64 := by
    apply fr.load locks.head.1.1
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    rw [sp]; apply f.window.injective.apart locks.head.1.1 wr.1
    left; change 0x4177c0+8 ≤ (slot o.values).toNat; have floor := f.layout.stackBase; omega
  obtain ⟨h,prev,next⟩ := before
  rw [ptr]
  exact ⟨head.trans h,(fieldKept 104 (by decide)).trans prev,(fieldKept 112 (by decide)).trans next⟩

theorem ListWords.afterItem {c above initial id pages body pos o rs w} {pc : Ptr}
    (words : ListWords c.mem) (it : TimerItem c above initial id pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) (regs : HeaderRegs o.values w)
    (errno : Musl.errnoSlotOf c.args c.mem = 0x4180ac) :
    ListWords (memStore o.store (slot w) pc) := by
  let push := KeptBytes.store o.store (slot w) pc
  have live := it.returnedState post
  have view := push.space.trans live.view
  have keep {a : Ptr} {bits} (rd : Readable c.mem a (bits/8))
      (part : Within (a,bits/8) (BitVec.ofNat 64 dataBase,dataLen)) :
      memLoad (memStore o.store (slot w) pc) a bits = memLoad c.mem a bits := by
    apply Eq.trans _ (it.staticLoad post rd part (errno ▸ by decide))
    apply push.load rd.1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    rw [(it.returnSlot post regs).1]
    apply (it.room.window.injective.of_space live.view).apart rd.1
      (it.locals.sub (Nat.le_refl _) (by omega : c.rsp.toNat+8 ≤ c.rsp.toNat+96)).1
    left; exact Nat.le_trans part.2 (Nat.le_trans it.below (Nat.sub_le ..))
  exact ⟨⟨Musl.Stdio.Exit.readableOfSpace view words.need.1,(keep (bits:=8) words.need.1 (by unfold Within; decide)).trans words.need.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace view words.lock.1,(keep (bits:=32) words.lock.1 (by unfold Within; decide)).trans words.lock.2⟩,
    ⟨Musl.Stdio.Exit.readableOfSpace view words.head.1,Musl.Stdio.Exit.writableOfSpace view words.head.2⟩⟩

/-- All five header entries use the same singleton FILE list and zero locks. -/
theorem FileOrigin.headerList {l} {p : FileMalloc l} {pages} (origin : FileOrigin p pages)
    (entry : HeapHere p.a.E p.a.H p.a.tp p.a.keep p.a.caller.mem p.a.caller.rsp 1120 488)
    (keep : p.a.keep = openKeep p.a.caller 488)
    {n o r first} (opened : p.openResult n o r) (nz : word o.values 0 ≠ 0) (first_ : First o first)
    {α : Type} {obs : KernelState → Decision → List α} {base pos c log}
    (walk : HeaderReads obs first base 488 l.initial l.ports.model pages l.body pos c log) :
    ListWords c.mem ∧ Linked c.mem 0 (memLoad c.mem ListAdd.head 64) [⟨Fread.fp c,.checkpoint⟩] := by
  induction walk with
  | start => exact ⟨origin.magicLocks opened nz first_,origin.magicLinks opened nz first_⟩
  | @read c prior pos out rs d nextPos pc past it post _ _ push ih =>
    obtain ⟨heap,fs,_⟩ := origin.headerHeap entry keep opened nz first_ past
    have ep : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
      change memLoad c.mem (word c.args 53) 64 + 52 = _
      rw [fs,heap.errno.2.1,origin.layout.tpEq]; rfl
    obtain ⟨_,_,fp⟩ := push.space it post
    obtain ⟨w,_,_,_,_,_,_,regs,_,_,mem⟩ := push
    rw [fp,mem]
    exact ⟨ih.1.afterItem (pc:=pc) it post regs ep,it.linksAtPush ep post regs pc ih.1.head.1 ih.2⟩

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
