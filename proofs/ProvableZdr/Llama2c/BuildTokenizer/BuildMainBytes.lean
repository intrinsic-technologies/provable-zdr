import ProvableZdr.Llama2c.BuildTokenizer.BuildMainTables
import ProvableZdr.Llama2c.BuildTokenizer.BytePieceFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open BytePieces

private theorem mainGuard {caller c v tp} (regs : AtScores caller c v tp) : slot v=caller.rsp-1056 := by
  unfold slot; rw [regs.stack]; bv_omega

private theorem mainObjectOffset {caller c v tp} (regs : AtScores caller c v tp)
    (off : Nat) (fit : off≤600) : word v 5+BitVec.ofNat 64 off=caller.rsp-BitVec.ofNat 64 (600-off) := by
  have eq : (600-off)+off=600 := by omega
  have val := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at val
  rw [regs.object]; bv_omega

/-- The vector copies write inside the 544-byte tokenizer; the only other
    destination is the return guard for fopen. -/
theorem mainOpenRanges {v : Regs} {x : Range} (member : x∈openRanges v) :
    (∃ off n : Nat, off+n≤544 ∧ x=(word v 5+BitVec.ofNat 64 off,n)) ∨ x=(slot v,8) := by
  let p := word v 5
  let inside (x : Range) := ∃ off n : Nat, off+n≤544 ∧ x=(p+BitVec.ofNat 64 off,n)
  have vec (i : Nat) (hi : i<32) : inside (dest p i,16) := ⟨32+16*i,16,by omega,rfl⟩
  have copies (i n : Nat) (bound : i+n≤32) {y : Range} (h : y∈ranges p i n) : inside y := by
    induction n generalizing i with
    | zero => contradiction
    | succ n ih =>
      rcases List.mem_cons.mp h with rfl | more
      · exact vec i (by omega)
      · exact ih (i+1) (by omega) more
  change x∈initialRanges p++ranges p 5 7++ranges p 12 7++ranges p 19 7++ranges p 26 6++[(slot v,8)] at member
  simp only [initialRanges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((((a | b) | d) | e) | f) | last
  · rcases a with (one | two | three | four) | more
    · exact .inl ⟨8,8,by decide,one⟩
    · exact .inl (two ▸ vec 0 (by decide))
    · exact .inl ⟨16,8,by decide,three⟩
    · exact .inl (four ▸ vec 1 (by decide))
    · exact .inl (copies 2 3 (by decide) more)
  · exact .inl (copies 5 7 (by decide) b)
  · exact .inl (copies 12 7 (by decide) d)
  · exact .inl (copies 19 7 (by decide) e)
  · exact .inl (copies 26 6 (by decide) f)
  · exact .inr last

/-- Addresses of every store from the second malloc return through the
    fopen guard, expressed in the frozen main frame. -/
theorem mainOpenWrites {caller c v tp below above} (regs : AtScores caller c v tp)
    (deep : 2080≤below) {x : Range} (member : x∈openRanges v) :
    InWindow caller.rsp below above x := by
  rcases mainOpenRanges member with ⟨off,n,fit,rfl⟩|rfl
  · exact ⟨600-off,by omega,by dsimp only; omega,mainObjectOffset regs _ (by omega)⟩
  · exact ⟨1056,by omega,by change 8≤_; omega,mainGuard regs⟩

theorem mainOpenRoom {caller c E H tp keep below above v m}
    (heap : HeapHere E H tp keep m caller.rsp below above) (regs : AtScores caller c v tp)
    (deep : 2080≤below) (ro : RodataAtLaunch m) : BytePieces.Room m (word v 5) := by
  have wr (off n : Nat) (fit : off+n≤544) : Writable Img.code m (word v 5+BitVec.ofNat 64 off) n := by
    rw [mainObjectOffset regs off (by omega)]
    exact heap.window.writeAt (by omega) (by omega)
  refine ⟨fun i => ?_,fun i => wr _ _ (by have := i.isLt; omega),wr 8 8 (by decide),wr 16 8 (by decide)⟩
  have bound := i.isLt
  have addr : (rom i.val).toNat=0x4134b0+16*i.val := Nat.mod_eq_of_lt (by omega)
  exact ro.access _ 16 (by rw [addr]; omega) (by rw [addr]; omega)

theorem mainByteLayout {caller c E H tp keep below above v m}
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above)
    (heap : HeapHere E H tp keep m caller.rsp below above) (regs : AtScores caller c v tp)
    (deep : 2080≤below) : BytePieces.Layout m (word v 5) (slot v) := by
  have low := heap.window.low
  have top := heap.window.high
  have high := layout.stackBase
  have nums : (word v 5).toNat=caller.rsp.toNat-600 := by rw [regs.object]; exact heap.window.at_ (by omega : 600≤below)
  have guard : (slot v).toNat=caller.rsp.toNat-1056 := by rw [mainGuard regs]; exact heap.window.at_ (by omega : 1056≤below)
  have obj : Writable Img.code m (word v 5) 544 := by rw [regs.object]; exact heap.window.writeAt (by omega : 600≤below) (by decide)
  exact ⟨obj,heap.window.injective,by
    change _≤(0x4134b0:BitVec 64).toNat ∨ (0x4134b0:BitVec 64).toNat+512≤_
    exact .inr (by change 0x4134b0+512≤(word v 5).toNat; omega),by omega,by unfold NumDisjoint; dsimp only; omega⟩

/-- The actual memory at fopen has the complete byte fallback table and
    preserves the heap and the empty stdio list across all 35 stores. -/
theorem mainOpenBytes {caller c E H tp keep below above v m session phase}
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above)
    (heap : HeapHere E H tp keep m caller.rsp below above) (regs : AtScores caller c v tp)
    (deep : 2080≤below) (ro : RodataAtLaunch m) (streams : StdioInv session (FileHeap.owns H) [] phase m) :
    HeapHere E H tp keep (openedMem v m) caller.rsp below above ∧
    StdioInv session (FileHeap.owns H) [] phase (openedMem v m) ∧ Prefix (openedMem v m) (word v 5) 32 := by
  have fr := openFrame v m
  have part := fun x hx => mainOpenWrites (above:=above) (x:=x) regs deep hx
  have low := heap.window.low
  have top := heap.window.high
  have high := layout.stackBase
  have area := mainByteLayout layout heap regs deep
  refine ⟨heap.kept fr part,streams.afterStack fr ?_,openedPrefix v m area (sources ro)⟩
  apply Llama2c.Calls.stackApartData heap.window.injective
  intro x hx
  obtain ⟨j,hj,hn,at_⟩ := part x hx
  rw [at_,heap.window.at_ hj]; exact ⟨by omega,.inl (by omega)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
