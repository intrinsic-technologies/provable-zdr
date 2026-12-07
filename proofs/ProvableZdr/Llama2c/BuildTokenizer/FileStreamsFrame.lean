import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordFile
import ProvableZdr.Llama2c.BuildTokenizer.FileReadRoom

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint (FreadFileRoom RegularFileRoom StdioLayout)

/-- Writes in toread or __stdio_read. FILE writes avoid the list links at
    offsets 104 and 112. errno is at the fixed release TLS address. -/
def StreamWrite (c : Call) (above : Nat) (r : Range) : Prop :=
  Within r (windowRange c.rsp 2208 above) ∨ Within r (Fread.dst c,(Fread.size c).toNat) ∨
  (Within r (Fread.fp c,allocationBytes) ∧
    (r.1.toNat+r.2≤(Fread.fp c).toNat+104 ∨ (Fread.fp c).toNat+120≤r.1.toNat)) ∨
  r=((0x4180ac:Ptr),4)

theorem retainStreamsRoom {E tp c above W} (h : FreadFileRoom c above .tokenizer)
    (dl : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit)
    (gap : NumDisjoint (Fread.dst c,(Fread.size c).toNat) (Fread.fp c,allocationBytes))
    (geo : StdioLayout E tp c.rsp 2208 above)
    (dest : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.dst c,(Fread.size c).toNat))
    (data : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.fp c,allocationBytes))
    (covered : ∀ w∈W,StreamWrite c above w) : RegularRetained c.mem (Fread.fp c) [⟨Fread.fp c,.tokenizer⟩] W := by
  have base := geo.stackBase
  have top := h.window.high
  have low := h.window.low
  have fl := h.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at fl
  change 0x416fa0+0x1220≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+1264≤0x416fa0 at data
  change 0x416fa0+0x1220≤(Fread.dst c).toNat ∨ (Fread.dst c).toNat+(Fread.size c).toNat≤0x416fa0 at dest
  have span {y : Range} (inside : Within y (windowRange c.rsp 2208 above)) :
      c.rsp.toNat-2208≤y.1.toNat ∧ y.1.toNat+y.2≤c.rsp.toNat+above := by
    change (c.rsp-BitVec.ofNat 64 2208).toNat≤y.1.toNat ∧ y.1.toNat+y.2≤(c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above) at inside
    rw [h.window.base] at inside; omega
  have bounds (w : Range) (hw : w∈W) :
      w.1.toNat+w.2≤Memory.userLimit ∧ (0x418008≤w.1.toNat ∨ w.1.toNat+w.2≤0x416fc0) := by
    rcases covered w hw with st|out|⟨file,_⟩|rfl
    · have := span st; omega
    · change (Fread.dst c).toNat≤w.1.toNat ∧ w.1.toNat+w.2≤(Fread.dst c).toNat+(Fread.size c).toNat at out
      omega
    · change (Fread.fp c).toNat≤w.1.toNat ∧ w.1.toNat+w.2≤(Fread.fp c).toNat+1264 at file
      omega
    · decide
  have globals := stackApartData h.window.injective bounds
  have outside := h.offStack
  change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at outside
  rw [h.window.base] at outside
  change (Fread.dst c).toNat+(Fread.size c).toNat≤(Fread.fp c).toNat ∨
    (Fread.fp c).toNat+1264≤(Fread.dst c).toNat at gap
  constructor
  · constructor
    · intro eq; rw [eq] at data; exact (by decide : ¬(0x416fa0+0x1220≤stdin.toNat ∨ stdin.toNat+1264≤0x416fa0)) data
    constructor
    · intro eq; rw [eq] at data; exact (by decide : ¬(0x416fa0+0x1220≤stdout.toNat ∨ stdout.toNat+1264≤0x416fa0)) data
    · intro eq; rw [eq] at data; exact (by decide : ¬(0x416fa0+0x1220≤stderr.toNat ∨ stderr.toNat+1264≤0x416fa0)) data
  · exact globals.cells
  · rintro p (a|b|c|⟨f,hf,rfl⟩) ne
    · exact globals.streams _ (.inl a)
    · exact globals.streams _ (.inr (.inl b))
    · exact globals.streams _ (.inr (.inr (.inl c)))
    · obtain rfl := List.mem_singleton.mp hf; exact (ne rfl).elim
  · intro f hf off ho w hw
    obtain rfl := List.mem_singleton.mp hf
    have num : off=104 ∨ off=112 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ho
    have addr := toNat_add_ofNat h.allocated.1 (i:=off) (by change off<1264; omega)
    change Apart c.mem (Fread.fp c+BitVec.ofNat 64 off) 8 w.1 w.2
    apply h.window.injective.apart (by rw [addr]; omega) (bounds w hw).1
    change (Fread.fp c+BitVec.ofNat 64 off).toNat+8≤w.1.toNat ∨ w.1.toNat+w.2≤(Fread.fp c+BitVec.ofNat 64 off).toNat
    rw [addr]
    rcases covered w hw with st|out|⟨_,away⟩|rfl
    · have := span st; omega
    · change (Fread.dst c).toNat≤w.1.toNat ∧ w.1.toNat+w.2≤(Fread.dst c).toNat+(Fread.size c).toNat at out; omega
    · omega
    · change (Fread.fp c).toNat+off+8≤0x4180ac ∨ 0x4180ac+4≤(Fread.fp c).toNat+off; omega

theorem retainStreams {E tp c above W} (h : RegularFileRoom c above .tokenizer)
    (geo : StdioLayout E tp c.rsp 2208 above)
    (dest : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.dst c,(Fread.size c).toNat))
    (data : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.fp c,allocationBytes))
    (covered : ∀ w∈W,StreamWrite c above w) : RegularRetained c.mem (Fread.fp c) [⟨Fread.fp c,.tokenizer⟩] W :=
  retainStreamsRoom h.toFreadFileRoom h.destWrite.1 h.destFile geo dest data covered

theorem modeFileStreamWrite {c above} (h : FreadFileRoom c above .tokenizer) {r : Range}
    (within_ : r∈Fread.modePhysical c) : StreamWrite c above r := by
  have stack (k : Nat) (depth : k≤2208) (fit : 8≤k+above) : StreamWrite c above (c.rsp-BitVec.ofNat 64 k,8) :=
    .inl (HeapHere.within h.window ⟨k,depth,fit,rfl⟩)
  have field (off n : Nat) (before : off+n≤104 ∨ 120≤off) (small : off<1264) (fits : off+n≤1264) :
      StreamWrite c above (Fread.fp c+BitVec.ofNat 64 off,n) := by
    have addr := toNat_add_ofNat h.allocated.1 (i:=off) small
    right; right; left
    change ((Fread.fp c).toNat≤(Fread.fp c+BitVec.ofNat 64 off).toNat ∧
      (Fread.fp c+BitVec.ofNat 64 off).toNat+n≤(Fread.fp c).toNat+1264) ∧
      ((Fread.fp c+BitVec.ofNat 64 off).toNat+n≤(Fread.fp c).toNat+104 ∨
       (Fread.fp c).toNat+120≤(Fread.fp c+BitVec.ofNat 64 off).toNat)
    rw [addr]; omega
  simp only [Fread.modePhysical,List.mem_cons,List.not_mem_nil,or_false] at within_
  rcases within_ with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stack 80 (by decide) (by omega)
  · have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; rw [BitVec.sub_sub]; rfl
    rw [link]; exact stack 88 (by decide) (by omega)
  · exact field 136 4 (by decide) (by decide) (by decide)
  · exact field 56 8 (by decide) (by decide) (by decide)
  · exact field 32 16 (by decide) (by decide) (by decide)
  · exact field 8 16 (by decide) (by decide) (by decide)

theorem modeStreamWrite {c above} (h : RegularFileRoom c above .tokenizer) {r : Range}
    (within_ : r∈Fread.modePhysical c) : StreamWrite c above r :=
  modeFileStreamWrite h.toFreadFileRoom within_

end ProvableZdr.Llama2c.BuildTokenizer.File
