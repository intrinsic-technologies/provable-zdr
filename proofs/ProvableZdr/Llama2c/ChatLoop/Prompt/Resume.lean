import ProvableZdr.Llama2c.ChatLoop.Prompt.Ready

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Fmt
set_option maxRecDepth 12000

private theorem filledSlots {s v m} (e : Entry s v m) :
    let sp := word v 4
    memLoad (filled s sp m) (sp+48) 64=sp+1168 ∧ memLoad (filled s sp m) (sp+56) 64=sp+96 := by
  let sp := word v 4
  have room : Room m sp := e.room
  have skip {n i j width} (value : BitVec width) (space : Memory.space n=Memory.space m)
      (bounds : i+8≤2320 ∧ j+width/8≤2320 ∧ 0<width/8 ∧ (i+8≤j ∨ j+width/8≤i)) :
      memLoad (memStore n (atOff sp j) value) (atOff sp i) 64=memLoad n (atOff sp i) 64 := by
    have h := (room.ofSpace space).load_store_apart (1328+i) (1328+j) (r:=64) value (by omega) (by omega)
      (by decide) bounds.2.2.1 (by omega)
    rw [offset,offset] at h; exact h
  have hit {n i} (value : BitVec 64) (space : Memory.space n=Memory.space m) (fit : i+8≤2320) :
      memLoad (memStore n (atOff sp i) value) (atOff sp i) 64=value := by
    have h := (room.ofSpace space).load_store_self (1328+i) (by decide : 64%8=0) (by decide) (by omega) (by decide) value
    rw [offset] at h; exact h
  change memLoad (filled s sp m) (atOff sp 48) 64=sp+1168 ∧ memLoad (filled s sp m) (atOff sp 56) 64=sp+96
  cases s with
  | first =>
    let a := memStore m (atOff sp 112) (93 : BitVec 16)
    let b := memStore a (atOff sp 48) (sp+1168)
    let c := memStore b (atOff sp 56) (sp+96)
    have sa : Memory.space a=Memory.space m := space_memStore ..
    have sb : Memory.space b=Memory.space m := (space_memStore ..).trans sa
    have sc : Memory.space c=Memory.space m := (space_memStore ..).trans sb
    exact ⟨(skip (i:=48) (j:=96) (chunk 2) sc (by decide)).trans
      ((skip (i:=48) (j:=56) (sp+96) sb (by decide)).trans (hit (i:=48) (sp+1168) sa (by decide))),
      (skip (i:=56) (j:=96) (chunk 2) sc (by decide)).trans (hit (i:=56) (sp+96) sb (by decide))⟩
  | repeatUser =>
    have sa := space_memStore m (atOff sp 112) (93 : BitVec 16)
    have kept (i : Nat) (at_ : i=48 ∨ i=56) :
        memLoad (filled .repeatUser sp m) (atOff sp i) 64=memLoad m (atOff sp i) 64 := by
      exact (skip (i:=i) (j:=96) (chunk 2) sa (by omega)).trans
        (skip (i:=i) (j:=112) (93 : BitVec 16) rfl (by omega))
    exact ⟨(kept 48 (.inl rfl)).trans (e.repeatDst rfl),(kept 56 (.inr rfl)).trans (e.repeatFmt rfl)⟩
  | system =>
    let a := memStore m (atOff sp 56) (sp+96)
    let b := memStore a (atOff sp 96) (chunk 0)
    let c := memStore b (atOff sp 112) (chunk 1)
    let d := memStore c (atOff sp 127) (0x5d54534e492f5b : BitVec 64)
    have sa : Memory.space a=Memory.space m := space_memStore ..
    have sb : Memory.space b=Memory.space m := (space_memStore ..).trans sa
    have sc : Memory.space c=Memory.space m := (space_memStore ..).trans sb
    have sd : Memory.space d=Memory.space m := (space_memStore ..).trans sc
    exact ⟨hit (i:=48) (sp+1168) sd (by decide),(skip (i:=56) (j:=48) (sp+1168) sd (by decide)).trans
      ((skip (i:=56) (j:=127) (0x5d54534e492f5b : BitVec 64) sc (by decide)).trans
        ((skip (i:=56) (j:=112) (chunk 1) sb (by decide)).trans
          ((skip (i:=56) (j:=96) (chunk 0) sa (by decide)).trans (hit (i:=56) (sp+96) rfl (by decide)))))⟩

/-- Both pointers in chat's loop frame survive sprintf's actual scratch and
    destination writes. The next encode and subsequent prompt builds reload them. -/
theorem resumeSlots {s v a m sys user n} (e : Entry s v m) (pass : Passed s v a) (src : Sources s v m sys user)
    (frame : let c := activation s v a m sys user
      KeptBytes c.mem n [Musl.Fmt.Print.output c,Musl.Fmt.Print.scratch c]) :
    memLoad n (word v 4+48) 64=word v 4+1168 ∧ memLoad n (word v 4+56) 64=word v 4+96 := by
  let sp := word v 4
  let c := activation s v a m sys user
  let len := (s.format.render (firstArg s sys user) user).length+1
  have room : Room m sp := e.room
  have sz : len≤1057 := by
    cases s <;> simp only [len,Site.format,firstArg,Musl.Stdio.Formats.rendered_size] <;> simp <;>
      have := src.sysLen <;> have := src.userLen <;> omega
  have rsp : c.rsp=sp-8 := pass.rsp
  have pushAt : base sp+BitVec.ofNat 64 1320=sp-8 := by unfold base; bv_omega
  have scratch : Musl.Fmt.Print.scratch c=(base sp,1320) := by
    unfold Musl.Fmt.Print.scratch; rw [rsp]; unfold base sprintfFrame; congr 1; bv_omega
  have dst : Musl.Fmt.Print.output c=(sp+1168,len) := Prod.ext pass.dst rfl
  change KeptBytes c.mem n [Musl.Fmt.Print.output c,Musl.Fmt.Print.scratch c] at frame
  rw [scratch,dst] at frame
  have space : Memory.space c.mem=Memory.space m := (space_memStore ..).trans (filledSpace s sp m)
  have keep (i : Nat) (loc : i+8≤1168) : memLoad n (atOff sp i) 64=memLoad (filled s sp m) (atOff sp i) 64 := by
    have rd := room.readAt (1328+i) 8 (by omega) (by decide)
    have sep (j k : Nat) (fit : j+k≤3648) (positive : 0<k) (disjoint : 1328+i+8≤j ∨ j+k≤1328+i) :=
      room.apartAt (1328+i) 8 j k (by omega) fit (by decide) positive disjoint
    have out := sep (1328+1168) len (by omega) (Nat.succ_pos _) (by omega)
    have sc := sep 0 1320 (by decide) (by decide) (by omega)
    have push := sep 1320 8 (by decide) (by decide) (by omega)
    rw [offset] at rd sc push; rw [offset,offset] at out; rw [pushAt] at push
    simp only [BitVec.add_zero] at sc
    apply Eq.trans (frame.load rd.1 _) (memLoad_memStore_apart_kernel _ s.pc rd.1 (Apart.of_space' (filledSpace s sp m) push))
    intro r member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact Apart.of_space' space out
    · exact Apart.of_space' space sc
  have slots := filledSlots e
  exact ⟨(keep 48 (by decide)).trans slots.1,(keep 56 (by decide)).trans slots.2⟩

end ProvableZdr.Llama2c.ChatLoop.Prompt
