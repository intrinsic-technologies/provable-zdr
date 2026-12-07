import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadTransport

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

open Llama2c.BuildTokenizer.Machine.BackFacts

open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Llama2c.BuildTokenizer Llama2c.Calls Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private theorem pushAllocBytes {l entry H₀ ds J} {s y : KernelState} {val : BitVec 64}
    (frame : TokFrame l entry H₀ ds J s 72)
    (stored : y.external = memStore s.external (reg (atPrefix l entry) .rsp - 80) val)
    {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) :
    BytesKept s.external y.external [(q, m)] := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have fr : KeptBytes s.external y.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have inv := frame.heap.inv
  have w := frame.heap.window
  have rdQ := (FileHeap.allocationAccess inv ownQ).1
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have rd80 := w.readAt (k := 1056) (n := 8) (by decide) (by decide)
  have sub80 : Within (S - 80, 8) (root - 32712, 32712 + 56) := Llama2c.Calls.HeapHere.within w ⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, eq80⟩
  have dj : NumDisjoint (q, m) (S - 80, 8) :=
    NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub80 (alloc_foreign inv ownQ frame.layout.stackForeign)
  intro r hr idx hidx
  obtain rfl := List.mem_singleton.mp hr
  have posB := toNat_add_ofNat rdQ.1 hidx
  have subB : Within (q + BitVec.ofNat 64 idx, 1) (q, m) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
  apply fr.bytes _ (by rw [posB]; have := rdQ.1; omega)
  intro w' hw'; obtain rfl := List.mem_singleton.mp hw'
  exact w.injective.apart (by rw [posB]; have := rdQ.1; omega) (eq80 ▸ rd80.1)
    (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩ dj)

open Llama2c.Main.Cleanup

private theorem descriptorTimers {a b : KernelData} {inode : FileId}
    (h : DescriptorIs a 3 (.file inode)) (times : TimersExpired a b) :
    DescriptorIs b 3 (.file inode) := by
  obtain ⟨table, e, f, sel, slot, seen, target⟩ := h
  exact ⟨table,e,f,(Musl.Stdio.expiredSelection times).1.trans sel,slot,
    Musl.Stdio.expiredRegular times seen target,target⟩

structure CloseMemory (l : Launch) (J K : HeapState) (old next : KernelData) (base fp : Ptr) : Prop where
  allocs : ∀ r : Range, r ∈ K.allocs ↔ r ∈ J.allocs ∧ r.1 ≠ fp
  kept : BytesKept old next K.allocs
  zero : (Memory.space next).mappingAt? 0 = none
  fd : DescriptorIs next 3 (.file l.ports.model)
  mapping : MappedModel l K next (modelBase old base)

theorem closeMemory {l entry H₀ ds J fp p k w y finish z K out next}
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (land : Landing l ds p k w y)
    (post : TokFclosePost l (ds ++ p) J (tokFcloseContext l ⟨w,y.machine.external⟩ J) finish z K out)
    (descriptor : DescriptorIs y.machine.external 3 (.file l.ports.model) →
      DescriptorIs z.machine.external 3 (.file l.ports.model))
    (mapping : MappedModel l K z.machine.external (modelBase y.machine.external (word w 4 + 88)))
    (elapsed : TimersExpired z.machine.external next) :
    CloseMemory l J K (atPrefix l ds).external next (reg (atPrefix l entry) .rsp + 8) fp := by
  let s := atPrefix l ds
  let S := reg (atPrefix l entry) .rsp
  let base := S + 8
  let root := S + 8 + 968
  let c : Call := ⟨w,y.machine.external⟩
  have v4 : word (regs l ds) 4 = S - 72 :=
    (argsOf_get64 _ 4 (by decide)).trans head.frame.rsp
  have slotEq : Build.slot (regs l ds) = S - 80 := by
    unfold Build.slot
    rw [v4]; bv_omega
  have sp : c.rsp = root - 1056 := by
    change word w 4 = _
    rw [land.args.stack,slotEq]; dsimp [root]; bv_omega
  have fpEq : Fclose.fp c = fp := land.args.file.trans
    ((argsOf_get64 _ 12 (by decide)).trans head.registers.2.2.1)
  have stored : y.machine.external = memStore k (S - 80) (0x4044db#64) := by
    rw [land.store]; unfold Build.pushed; rw [slotEq]; rfl
  obtain ⟨moved,_⟩ := head.frame.timers extra.physical.safe land.timers
  have push : KeptBytes k y.machine.external [(S - 80,8)] := stored ▸ KeptBytes.store _ _ _
  have allocs (r : Range) : r ∈ K.allocs ↔ r ∈ J.allocs ∧ r.1 ≠ fp := by
    rw [post.allocs,List.mem_filter,bne_iff_ne]
    change (_ ∧ r.1 ≠ Fclose.fp c) ↔ _
    rw [fpEq]
  refine ⟨allocs,?_,?_,?_,?_⟩
  · rintro ⟨q,n⟩ own i hi
    have before := pushAllocBytes moved stored ((allocs _).mp own).1
    exact (timersMemByteEq elapsed _).trans ((post.keptAllocs _ own i hi).trans
      ((before (q,n) List.mem_cons_self i hi).trans (timersMemByteEq land.timers _)))
  · rw [timersSpaceEq elapsed,timersSpaceEq post.timesAfterFree]
    rcases post.retired 0 with same|unmapped
    · rw [same,post.preFreeSpace]
      change (Memory.space y.machine.external).mappingAt? 0 = none
      rw [push.space,timersSpaceEq land.timers]
      exact extra.zero
    · exact unmapped
  · apply descriptorTimers _ elapsed
    apply descriptor
    change DescriptorIs y.machine.external 3 _
    obtain ⟨tab,e,f,ht,he,hf,hd⟩ := moved.built.descriptor
    obtain ⟨_,hs⟩ := push.eq
    rw [hs]
    exact ⟨tab,e,f,ht,he,hf,hd⟩
  · have baseEq : c.rsp + 88 = base := by rw [sp]; dsimp [root,base]; bv_omega
    have map := mapping
    change MappedModel l K z.machine.external (modelBase c.mem (c.rsp + 88)) at map
    rw [baseEq] at map
    have cell : base + 80 + 272 = root - 616 := by dsimp [base,root]; bv_omega
    have value : modelBase c.mem base = modelBase s.external base := by
      unfold modelBase
      rw [cell]
      apply Eq.trans _ (timersMemLoadEq land.timers _ _)
      apply push.load (moved.heap.window.readAt (k := 616) (n := 8) (by decide) (by decide)).1
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      rw [show S - 80 = root - 1056 by dsimp [root]; bv_omega]
      exact moved.heap.window.apartAt (k := 616) (k' := 1056) (n := 8) (n' := 8)
        (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
    rw [value] at map
    exact ⟨map.1,map.2.1,map.2.2.1,map.2.2.2.1,readableTimers map.2.2.2.2 elapsed⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects
