import ProvableZdr.Llama2c.ChatLoop.Decode.ScanReturn

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs Musl.Stdio.Formats Musl.Fmt
open Compute.Greedy (Site)

private theorem field {m v} (room : Room v m) {n width} (space : Memory.space n=Memory.space m)
    (i : Nat) (pos : 0<width/8) (last : i+width/8≤104) :
    Readable n (word v 4+BitVec.ofNat 64 i) (width/8) := by
  have r := (room.ofSpace space).readAt (1120+i) (width/8) (by omega) pos
  rw [plus] at r; exact r

private theorem skip {m v} (room : Room v m) {n w r} (space : Memory.space n=Memory.space m) (i j : Nat)
    (value : BitVec w) (keep : 0<r/8 ∧ i+r/8≤104) (store : 0<w/8 ∧ j+w/8≤104)
    (dj : i+r/8≤j ∨ j+w/8≤i) :
    memLoad (memStore n (word v 4+BitVec.ofNat 64 j) value) (word v 4+BitVec.ofNat 64 i) r =
      memLoad n (word v 4+BitVec.ofNat 64 i) r := by
  have eq := (room.ofSpace space).load_store_apart (1120+i) (1120+j) (r:=r) value (by omega) (by omega)
    keep.1 store.1 (by omega)
  rw [plus,plus] at eq; exact eq

private theorem hit {m v} (room : Room v m) {n w} (space : Memory.space n=Memory.space m) (i : Nat) (val : BitVec w)
    (bounds : w%8=0 ∧ w≤128 ∧ 0<w/8 ∧ i+w/8≤104) :
    memLoad (memStore n (word v 4+BitVec.ofNat 64 i) val) (word v 4+BitVec.ofNat 64 i) w=val := by
  have eq := (room.ofSpace space).load_store_self (1120+i) bounds.1 bounds.2.1 (by omega) bounds.2.2.1 val
  rw [plus] at eq; exact eq

/-- Removing the return-address push and the scanner's two write ranges
    recovers every positive-width load in the spill window [64,80). -/
private theorem preserved {m n v s bos width} (room : Room v m) (i : Nat)
    (lo : 64≤i) (hi : i+width/8≤80) (pos : 0<width/8)
    (frame : KeptBytes (call s bos v m).mem n [(word v 4+96,1),(bottom v,sscanfFrame)]) :
    memLoad n (word v 4+BitVec.ofNat 64 i) width=memLoad (spills s bos v m) (word v 4+BitVec.ofNat 64 i) width := by
  have mem := (spillsFrame s bos v m).space
  have callMem := (callFrame s bos v m).space
  have rd := field room callMem i pos (by omega)
  have away (j len : Nat) (fits : j+len≤1224) (positive : 0<len)
      (bounds : 1120+i+width/8≤j ∨ j+len≤1120+i) :
      Apart m (word v 4+BitVec.ofNat 64 i) (width/8) (bottom v+BitVec.ofNat 64 j) len := by
    have eq := room.apartAt (1120+i) (width/8) j len (by omega) fits pos positive bounds
    rw [plus] at eq; exact eq
  have out := away 1216 1 (by decide) (by decide) (by omega)
  have scratch := away 0 1112 (by decide) (by decide) (by omega)
  have ret := away 1112 8 (by decide) (by decide) (by omega)
  rw [plus v 96] at out
  rw [pushAddr] at ret
  simp only [BitVec.add_zero] at scratch
  apply Eq.trans (frame.load rd.1 _) (memLoad_memStore_apart_kernel _ (pc s bos) rd.1 (Apart.of_space' mem ret))
  intro r member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact Apart.of_space' callMem out
  · exact Apart.of_space' callMem scratch

/-- The caller's hardware spills and the protected callee frame give exactly
    the piece pointer and selected token that the four return blocks reload.
    The later BOS path saved its token in the earlier leading-space block. -/
theorem recovered {s bos v m n u} (room : Room v m) (sp : word u 4=word v 4)
    (earlier : s=.subsequent → bos=true → memLoad m (word v 4+72) 32=(word v 1).setWidth 32)
    (frame : KeptBytes (call s bos v m).mem n [(word v 4+96,1),(bottom v,sscanfFrame)]) :
    Saved s bos u n (Filter.pointer s v) ((word v 1).setWidth 32) := by
  have space := frame.space.trans (callFrame s bos v m).space
  have ptrKeep := preserved (width:=64) room (pieceOff s bos) (by cases s <;> cases bos <;> decide)
    (by cases s <;> cases bos <;> decide) (by decide) frame
  have tokKeep := preserved (width:=32) room (tokenOff bos) (by cases bos <;> decide)
    (by cases bos <;> decide) (by decide) frame
  refine ⟨sp ▸ field (width:=64) room space (pieceOff s bos) (by decide) (by cases s <;> cases bos <;> decide),?_,
    fun _ => sp ▸ field (width:=32) room space (tokenOff bos) (by decide) (by cases bos <;> decide),?_⟩
  · rw [sp,ptrKeep]
    cases s <;> cases bos <;> simp only [pieceOff,spills,Filter.pointer]
    all_goals exact hit room (by simp [space_memStore]) _ _ (by decide)
  · intro sub; subst s; rw [sp,tokKeep]
    cases bos with
    | false =>
      have step := skip (r:=32) room (space_memStore m (word v 4+64) ((word v 1).setWidth 32))
        64 72 (word v 7) (by decide) (by decide) (by decide)
      exact step.trans (hit room rfl 64 ((word v 1).setWidth 32) (by decide))
    | true =>
      exact (skip (r:=32) room rfl 72 64 (word v 7) (by decide) (by decide) (by decide)).trans (earlier rfl rfl)

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
