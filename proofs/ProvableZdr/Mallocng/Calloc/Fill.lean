import ProvableZdr.Llama2c.Musl.Stdio.FileClearLoop
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Mallocng.Layout

/-! The zero-filling memset calls made by calloc span at most one page each. -/

namespace ProvableZdr.Mallocng.Calloc.Fill

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs Range StepsLe ExecWithin KeptBytes CalleeSavedKept image_code)
open ProvableZdr.Llama2c.Musl.Stdio.FileClear (block lookup)

abbrev dst (c : Call) := word c.args 7
abbrev size (c : Call) := word c.args 2
abbrev len (c : Call) := (size c).toNat
abbrev writes (c : Call) : List Range := [(dst c,len c)]
abbrev Frame (c : Call) (m : KernelData) := KeptBytes c.mem m (writes c)

structure Entry (c : Call) : Prop where
  write : Writable image.code c.mem (dst c) (len c)
  small : len c ≤ 4096
  aligned : (dst c).toNat % 16 = 0
  byte : (word c.args 6).setWidth 8 = 0
  df : c.args[22].get 1 = 0
  ret : c.Returnable
  apart : Apart c.mem c.rsp 8 (dst c) (len c)

abbrev Fits (c : Call) (a : BitVec 64) (k : Nat) := Within (a,k) (dst c,len c)

theorem Entry.head {c} (e : Entry c) {a k : Nat} (hi : a+k ≤ len c) :
    Fits c (dst c + BitVec.ofNat 64 a) k := by
  have low := e.write.1
  have at_ := toNat_add_small (a:=dst c) (c:=a) (by unfold Memory.userLimit at low; omega)
  exact ⟨by dsimp only; rw [at_]; omega,by dsimp only; rw [at_]; omega⟩

theorem Entry.tail {c} (e : Entry c) {a k : Nat} (end_ : k ≤ a) (start : a ≤ len c) :
    Fits c (dst c + size c - BitVec.ofNat 64 a) k := by
  have bound := e.write.1
  have at_ : (dst c + size c).toNat = (dst c).toNat + len c := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]; change (dst c).toNat + (size c).toNat ≤ 2^47 at bound; omega
  have small : a < 2^64 := by have := (size c).isLt; omega
  have eq := ProvableZdr.Llama2c.rsp_sub_toNat (a := dst c + size c) (k := a) (by rw [at_]; omega)
  exact ⟨by dsimp only; rw [eq,at_]; omega,by dsimp only; rw [eq,at_]; omega⟩

theorem placed {c m a k} (e : Entry c) (h : Frame c m) (fit : Fits c a k) :
    Writable image.code m a k := h.writable (e.write.sub fit.1 fit.2)

theorem stored {c m a n} (e : Entry c) (h : Frame c m) (val : BitVec n) (fit : Fits c a (n/8)) :
    Frame c (memStore m a val) := h.extend (KeptBytes.store m a val) (List.mem_singleton_self _) fit.1 fit.2 e.write.1

theorem retWord {c m} (e : Entry c) (h : Frame c m) :
    Readable m c.rsp 8 ∧ memLoad m c.rsp 64 = c.ret :=
  ⟨h.readable e.ret.1,h.load e.ret.1.1 (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact e.apart)⟩

structure Live (c : Call) (v : Regs) : Prop where
  dst : word v 7 = dst c
  len : word v 2 = size c
  ax : word v 0 = 0
  byte : (word v 6).setWidth 8 = 0
  sp : word v 4 = c.rsp
  df : v[22] = c.args[22]
  saved : CalleeSavedKept c.args v

theorem cmp_le {k : Nat} (a b : BitVec k) :
    ((cmpSpec a b).CF || (cmpSpec a b).ZF) = decide (a.toNat ≤ b.toNat) := by
  rw [Refine.cmpSpec_CF,cmpSpec_ZF]
  by_cases lt : a.toNat < b.toNat
  · simp [lt,Nat.le_of_lt lt]
  · by_cases eq : a = b
    · subst b; simp
    · have ne : a.toNat ≠ b.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
      have gt : ¬ a.toNat ≤ b.toNat := by omega
      simp [lt,eq,gt]

theorem size32 {c} (e : Entry c) : ((size c).setWidth 32).toNat = len c := by
  have n := e.small
  change (size c).toNat ≤ 4096 at n
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]

macro "fill_jump" : tactic => `(tactic| (simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,
  Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]; rfl))

def Post (c : Call) (o : CFG.Output Value KernelData Reg.count) :=
  c.Returns o ∧ word o.values 0 = dst c ∧ Frame c o.store ∧ o.values[22] = c.args[22]

theorem finish {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) :
    ∃ o, ExecWithin image 2 (block 8 Fn.memset.b8 v m) o ∧ Post c o := by
  obtain ⟨read,pc⟩ := retWord e h
  have top := live.sp; unfold word at top
  have step : ∃ o, (block 8 Fn.memset.b8 v m).blockStep image = .done o ∧ Post c o := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b8_eval,top,pc,ite_eq_left (And.intro read e.ret.2)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,live.saved⟩,live.dst,h,live.df⟩
  obtain ⟨o,done_,end_⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),end_⟩

end ProvableZdr.Mallocng.Calloc.Fill
