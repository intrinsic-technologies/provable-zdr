import ProvableZdr.Llama2c.Main.Exit.WriterRoom
import ProvableZdr.Llama2c.Musl.Stdio.WriteFileFields

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Musl.Stdio WriteRequest Llama2c.Calls StackWords

set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

/-- The FILE fields changed by the two writers, their TLS errno word and the
    stack below the saved callback Img.link at exit RSP minus 48. -/
def staticChanges : List Range := [(stdout,4),(stdout+32,16),(stdout+56,8),(stdout+72,8),(stdout+144,4),(0x4180ac,4)]

def WriterChange (rsp : Ptr) (w : Range) : Prop :=
  w ∈ staticChanges ∨ ∃ d, 48 ≤ d ∧ d ≤ 32712 ∧ w.2 ≤ d-48 ∧ w.1=rsp-BitVec.ofNat 64 d

inductive Watched (rsp : Ptr) (p : Ptr) (n : Nat) : Prop
  | fixed (hi : p.toNat+n≤0x419000) (apart : ∀ w∈staticChanges, NumDisjoint (p,n) w)
  | stack (d : Nat) (shallow : d≤48) (fits : n≤d+56) (at_ : p=rsp-BitVec.ofNat 64 d)

macro "static_away" : tactic => `(tactic| (unfold staticChanges NumDisjoint; decide +kernel))

theorem Watched.fixedPart {rsp a n p k} (hi : a.toNat+n≤0x419000)
    (away : ∀ w∈staticChanges, NumDisjoint (a,n) w)
    (lo : a.toNat≤p.toNat) (stop : p.toNat+k≤a.toNat+n) : Watched rsp p k := by
  refine .fixed (Nat.le_trans stop hi) ?_
  intro w member
  rcases away w member with left | right
  · exact .inl (Nat.le_trans stop left)
  · exact .inr (Nat.le_trans right lo)

structure WriterKept (rsp : Ptr) (m k : KernelData) : Prop where
  space : Memory.space k=Memory.space m
  load : ∀ p bits, Watched rsp p (bits/8) → memLoad k p bits=memLoad m p bits

theorem WriterKept.trans {rsp m k z} (one : WriterKept rsp m k) (two : WriterKept rsp k z) :
    WriterKept rsp m z := ⟨two.space.trans one.space,fun p n h => (two.load p n h).trans (one.load p n h)⟩

theorem WriterKept.memory {rsp} {m k : KernelData} (hs : k.currentSpace?=m.currentSpace?) (hb : k.backing=m.backing) :
    WriterKept rsp m k := ⟨congrArg (·.getD {}) hs,fun p n _ => Musl.memLoad_of_memory hs hb p n⟩

theorem WriterKept.frame {rsp m k W} (a : StreamArea rsp m) (fr : KeptBytes m k W)
    (changes : ∀ w∈W, WriterChange rsp w) : WriterKept rsp m k := by
  have low {w : Range} (h : w∈staticChanges) : w.1.toNat+w.2≤0x419000 := by
    have all : ∀ w∈staticChanges, w.1.toNat+w.2≤0x419000 := by decide
    exact all _ h
  refine ⟨fr.space,?_⟩
  intro p bits watch
  cases watch with
  | fixed hi apart =>
    have bound := Nat.le_trans hi (by decide : 0x419000≤Memory.userLimit)
    apply fr.load bound
    intro w hw
    rcases changes w hw with at_ | ⟨d,_,top,len,addr⟩
    · exact a.window.injective.apart bound (Nat.le_trans (low at_) (by decide)) (apart w at_)
    · exact a.window.outApart ⟨bound,.inl (Nat.le_trans hi a.floor)⟩ ⟨d,top,by omega,addr⟩
  | stack i short fits eq =>
    subst p
    apply fr.load (a.window.readAt (k:=i) (by omega) fits).1
    intro w hw
    rcases changes w hw with at_ | ⟨d,bottom,top,len,addr⟩
    · have below := low at_
      exact (a.window.outApart (x:=(rsp-BitVec.ofNat 64 i,bits/8))
        ⟨Nat.le_trans below (by decide),.inl (Nat.le_trans below a.floor)⟩ ⟨i,by omega,fits,rfl⟩).symm
    · rw [addr]
      exact a.window.apartAt (k:=i) (k':=d) (by omega) top fits (by omega) (by omega)

theorem StreamArea.kept {rsp m k} (a : StreamArea rsp m) (fr : WriterKept rsp m k) : StreamArea rsp k := by
  have fs := fr.load 0x418078 64 (.fixed (by decide) (by static_away))
  have er : errnoSlot k 0x418078 = errnoSlot m 0x418078 := by unfold errnoSlot; rw [fs]
  refine ⟨a.window.of_space fr.space,a.floor,⟨Musl.Stdio.Exit.readableOfSpace fr.space a.tls.fsRead,a.tls.fsOut,?_,?_⟩,fs.trans a.word⟩
  · rw [er]; exact Musl.Stdio.Exit.writableOfSpace fr.space a.tls.errnoWrite
  · rw [er]; exact a.tls.errnoOut

private theorem wordBelow {rsp : Ptr} {depth off} (depthLow : 48≤depth) (depthHigh : depth≤80)
    (offLow : 8≤off) (offHigh : off≤144) :
    WriterChange rsp (rsp-BitVec.ofNat 64 depth-BitVec.ofNat 64 off,8) := by
  refine .inr ⟨depth+off,by omega,by omega,by dsimp; omega,?_⟩
  dsimp only; rw [BitVec.sub_sub,BitVec.ofNat_add]

private theorem savedBelow (c : Call) (i : WriteRequest.Slot × Ptr) (mem : i∈spills c) : 1≤i.1.val := by
  have all : ∀ i∈spills c, 1≤i.1.val := by
    simp [spills,saved,vectors,Fin.isValue] <;> decide
  exact all i mem

theorem preparedKept {rsp depth} {c : Call} (a : StreamArea rsp c.mem) (sp : c.rsp=rsp-BitVec.ofNat 64 depth)
    (lo : 48≤depth) (hi : depth≤80) : WriterKept rsp c.mem (prepared c) := by
  apply WriterKept.frame a (frame c)
  intro r hr
  obtain ⟨pair,member,rfl⟩ := List.mem_map.mp hr
  have pos := savedBelow c pair member
  have cap := pair.1.isLt
  change WriterChange rsp (c.rsp-BitVec.ofNat 64 (8*pair.1.val),8)
  rw [sp]
  exact wordBelow lo hi (by omega) (by omega)

theorem replyKept {rsp depth} {c : Call} {v m o} (area : StreamArea rsp c.mem)
    (sp : c.rsp=rsp-BitVec.ofNat 64 depth) (lo : 48≤depth) (hi : depth≤80) (file : file c=stdout)
    (fs : word c.args 53=0x418078) (scratch : Scratch c)
    (hs : m.currentSpace?=(prepared c).currentSpace?) (hb : m.backing=(prepared c).backing)
    (live : Loop c (iovAddr c) (iovCount c) (buffered c+count c) v) (post : Returned c v m o) :
    WriterKept rsp c.mem o.store := by
  have prep := preparedKept area sp lo hi
  have a := area.kept prep
  have before := prep.trans (WriterKept.memory hs hb)
  refine before.trans (WriterKept.frame (area.kept before) post.precise ?_)
  intro w member
  rcases List.mem_append.mp member with err | stream
  · have allowed := scratch.replyRanges live.sp (congrArg Prod.fst live.controls) hs hb w err
    simp only [errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with rfl | rfl | rfl | rfl
    · have at_ : linkSlot c=c.rsp-112 := by unfold linkSlot; bv_omega
      rw [at_,sp]; exact wordBelow (off:=112) lo hi (by decide) (by decide)
    · have at_ : linkSlot c-16=c.rsp-128 := by unfold linkSlot; bv_omega
      rw [at_,sp]; exact wordBelow (off:=128) lo hi (by decide) (by decide)
    · have at_ : linkSlot c-32=c.rsp-144 := by unfold linkSlot; bv_omega
      rw [at_,sp]; exact wordBelow (off:=144) lo hi (by decide) (by decide)
    · rw [fs,a.errno]; exact .inl (by decide)
  · simp only [fileWrites,List.mem_cons,List.not_mem_nil,or_false] at stream
    rcases stream with rfl | rfl | rfl <;> rw [file] <;> exact .inl (by decide)

end ProvableZdr.Llama2c.Main.Exit
