import ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals.Memory

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Musl.Stdio Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Llama2c.Main
open Llama2c.Calls

set_option maxRecDepth 1300
set_option maxHeartbeats 120000

local instance (r v : Range) : Decidable (NumDisjoint r v) := by unfold NumDisjoint; infer_instance

theorem returnContents {l entry H₀ ds J s m K}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (fr : TokFrame l entry H₀ ds J s 72)
    (mem : ReturnMemory l J (reg (atPrefix l entry) .rsp + 8) s.external m)
    (heap : let B := reg (atPrefix l entry) .rsp + 8
            HeapHere (heapEnv l) K 0x418078 (samplerKeep m B) m (B+968) 32712 56)
    (pointer : let B := reg (atPrefix l entry) .rsp + 8
               memLoad m (B+8) 64 = memLoad (atPrefix l entry).external (B+8) 64) :
    let B := reg (atPrefix l entry) .rsp + 8
    Mode.Inputs m B (memLoad m (B+8) 64) ∧
      memLoad m (B-1729) 8 = 0 ∧ memLoad m (B-1217) 8 = 0 := by
  intro B
  let root := B+968
  let q := memLoad (atPrefix l entry).external (B+8) 64
  change memLoad m (B+8) 64 = q at pointer
  have win := heap.window
  have old := slot.mode
  change Mode.Inputs _ B q at old
  have floor : 0x419000 ≤ root.toNat-32712 := fr.layout.stackBase
  have low : 32712 ≤ root.toNat := win.low
  have high : root.toNat ≤ q.toNat := slot.argvHigh
  have baseN : B.toNat = root.toNat-968 := by
    rw [show B = root-968 by dsimp [root]; bv_omega]
    exact win.at_ (k:=968) (by decide)
  have preserved {r : Range} (member : r ∈ frameKeep (atPrefix l entry))
      (side : r.1.toNat+r.2 ≤ 0x419000 ∨ B.toNat ≤ r.1.toNat ∨
        r=(B-1729,1) ∨ r=(B-1217,1))
      (head : NumDisjoint r (ListAdd.head,8)) : BytesKept (atPrefix l entry).external m [r] := by
    intro a ha
    have eq : a = r := List.mem_singleton.mp ha
    subst a
    have off := fr.heap.keepOff r member
    have hi := (fr.heap.keepMapped r member).1
    have kept := mem.byte (fun g hg => keepRange_apart (off.1 g hg)) (by omega) side head off.2.1 off.2.2
    exact fun i hi => (kept i hi).trans (fr.kept r member i hi)
  have string {p : Ptr} {bs : List UInt8} {n : Nat} (size : bs.length+1 = n)
      (member : (p,n) ∈ frameKeep (atPrefix l entry)) (after : (p,n) ∈ samplerKeep m B)
      (side : p.toNat+n ≤ 0x419000 ∨ B.toNat ≤ p.toNat)
      (head : NumDisjoint (p,n) (ListAdd.head,8)) (c : CString (atPrefix l entry).external p bs) :
      CString m p bs := by
    have rd := heap.keepMapped _ after
    have kept := preserved member (side.imp_right Or.inl) head
    refine ⟨c.1,rd.sub (Nat.le_refl _) (by change p.toNat + (bs.length+1) ≤ p.toNat + max 1 n; omega),?_⟩
    intro j hj
    have fit : j < bs.length+1 := by simpa using hj
    exact (FileHeap.fieldKept (off:=j) (bits:=8) kept List.mem_cons_self (by omega)).trans (c.2.2 j hj)
  have qm : (q,5) ∈ frameKeep (atPrefix l entry) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have qa : (q,5) ∈ samplerKeep m B := by rw [←pointer]; simp [samplerKeep]
  have arg := string (bs:=Mode.Test.chat.bytes) (n:=5) (by decide +kernel) qm qa
    (.inr (by omega)) (Or.inr (by change 0x4177c0+8≤q.toNat; omega)) old.argument
  have genSize : Llama2c.Main.Mode.Test.generate.bytes.length+1 = 9 := by decide +kernel
  have chatSize : Llama2c.Main.Mode.Test.chat.bytes.length+1 = 5 := by decide +kernel
  have lit (t : Mode.Test) : CString m t.literal t.bytes := by
    apply string (n:=t.bytes.length+1) rfl _ _ _ _ (old.literal t)
    · cases t <;> simp [frameKeep,genSize,chatSize]
    · cases t <;> simp [samplerKeep,genSize,chatSize]
    · apply Or.inl; cases t <;> decide +kernel
    · cases t <;> decide +kernel
  have br : B = root-968 := by dsimp [root]; bv_omega
  have link : B-8 = root-976 := by dsimp [root]; bv_omega
  have inputs : Mode.Inputs m B q :=
    ⟨win.injective,old.low,by rw [br]; exact win.readAt (k:=968) (by decide) (by decide),
      by rw [link]; exact win.readAt (k:=976) (by decide) (by decide),
      by rw [link]; exact win.writeAt (k:=976) (by decide) (by decide),pointer,arg,lit,old.argApart,old.litApart⟩
  refine ⟨by rw [pointer]; exact inputs,?_,?_⟩
  · have addr : (B-1729).toNat=root.toNat-2697 := by
      rw [show B-1729 = root-2697 by dsimp [root]; bv_omega]; exact win.at_ (k:=2697) (by decide)
    have kept := preserved (r:=(B-1729,1)) (by simp [frameKeep,B]) (.inr (.inr (.inl rfl)))
      (Or.inr (by change 0x4177c0+8 ≤ (B-1729).toNat; omega))
    apply Eq.trans _ slot.sentinels.1
    simpa only [field,BitVec.add_zero] using
      (FileHeap.fieldKept (off:=0) (bits:=8) kept List.mem_cons_self (by decide))
  · have addr : (B-1217).toNat=root.toNat-2185 := by
      rw [show B-1217 = root-2185 by dsimp [root]; bv_omega]; exact win.at_ (k:=2185) (by decide)
    have kept := preserved (r:=(B-1217,1)) (by simp [frameKeep,B]) (.inr (.inr (.inr rfl)))
      (Or.inr (by change 0x4177c0+8 ≤ (B-1217).toNat; omega))
    apply Eq.trans _ slot.sentinels.2
    simpa only [field,BitVec.add_zero] using
      (FileHeap.fieldKept (off:=0) (bits:=8) kept List.mem_cons_self (by decide))

theorem returnStdio {l entry H₀ ds J s} {dst : KernelState}
    (fr : TokFrame l entry H₀ ds J s 72)
    (mem : ReturnMemory l J (reg (atPrefix l entry) .rsp + 8) s.external dst.external)
    (pr : Pristine l s) (pipe : ∀ id ∈ [l.ports.source,l.ports.sink],
      Llama2c.pipeBytes dst id = Llama2c.pipeBytes s id) :
    BeforeChat dst.external ∧ Pristine l dst := by
  let files : List Ptr := [stdin,stdout,stderr]
  have bounds : ∀ f ∈ ([stdin,stdout,stderr] : List Ptr), 0x416fa0 ≤ f.toNat ∧ f.toNat+Musl.Stdio.fileBytes ≤ 0x416fa0+0x1220 ∧
      NumDisjoint (f,Musl.Stdio.fileBytes) (ListAdd.head,8) ∧ NumDisjoint (f,Musl.Stdio.fileBytes) (ctxAddr,ctxSize) ∧
      NumDisjoint (f,Musl.Stdio.fileBytes) (0x4180ac,4) := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide +kernel
  have kept (f) (hf : f ∈ files) : BytesKept s.external dst.external [(f,Musl.Stdio.fileBytes)] := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨lo,hi,h,c,e⟩ := bounds f hf
    have ff : FileHeap.Foreign (heapEnv l) f Musl.Stdio.fileBytes := ⟨_,fr.layout.dataSeg,lo,hi⟩
    exact mem.byte (regionGap fr.heap.inv ff) (Nat.le_trans hi (by decide))
      (.inl (Nat.le_trans hi (by decide))) h c e
  have fieldEq (f) (hf : f ∈ files) (off bits : Nat) (fit : off+bits/8 ≤ Musl.Stdio.fileBytes) :
      field dst.external f off bits = field s.external f off bits :=
    FileHeap.fieldKept (kept f hf) List.mem_cons_self fit
  have before := fr.beforeChat.ofFields (fieldEq stdin (by decide) 8 64 (by decide))
    (fieldEq stdin (by decide) 16 64 (by decide)) (fieldEq stderr (by decide) 144 32 (by decide))
  refine ⟨before,pr.ofFields (pipe l.ports.source (by simp)) (pipe l.ports.sink (by simp)) before.empty ?_⟩
  intro f hf off ho
  exact fieldEq f (List.mem_cons_of_mem _ hf) off 64 (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl <;> decide)

end ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals
