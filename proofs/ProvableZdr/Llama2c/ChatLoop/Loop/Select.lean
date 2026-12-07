import ProvableZdr.Llama2c.ChatLoop.Loop.State
import ProvableZdr.Llama2c.ChatLoop.Assistant.Accounting

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)

/-- The count load and the ordinary selection copy both produce the inputs
    for exactly one model call. On a fresh turn one forced token remains. -/
structure Selected (c : Context) (s : Site) (pos : Nat) (fresh : Bool) (v : Regs) (m : KernelData) : Prop where
  position : (ForwardSite.position s v).toNat = pos
  token : (ForwardSite.token s v).toNat < 32000
  stack : word v 4 = Alloc.sp c.caller
  sampler : word v 13 = word c.caller.args 2
  controls : savedControls v = savedControls c.caller.args
  df : v[22].get 1 = 0
  count : Assistant.length v = memLoad m (Alloc.sp c.caller+92) 32
  indexBound : (Assistant.index v).toNat ≤ (Assistant.length v).toNat
  forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat

private theorem slot {c m H timer user} (h : Storage c m H timer user) (i n : Nat) (fit : i+n≤2384) (nz : 0<n) :
    Readable m (Alloc.sp c.caller+BitVec.ofNat 64 i) n := by
  have addr : Alloc.sp c.caller-8+BitVec.ofNat 64 (8+i)=Alloc.sp c.caller+BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add]; bv_omega
  exact addr ▸ h.room.readAt (8+i) n (by omega) nz

theorem selectNextFromStorage {c pos v m memoryAt outputAt H timer user}
    (state : State c pos v m memoryAt outputAt) (mem : Storage c m H timer user) (position : (word v 5).setWidth 32 = BitVec.ofNat 32 pos)
    (bound : pos < 512) (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 6 (Assistant.choose v m st) ((ForwardSite.block .subsequent w m).withStack st) ∧
      Selected c .subsequent pos false w m := by
  let n := (Assistant.length v).toNat
  let i := (Assistant.index v).toNat
  have array : Assistant.array v m=c.tokens := by unfold Assistant.array; rw [state.stack]; exact mem.array
  have tokens : Assistant.Tokens m (Assistant.array v m) n := by
    dsimp only [n]; rw [array,state.count]; exact mem.tokensValid
  have small : i < 2^31 := Nat.lt_of_le_of_lt state.indexBound tokens.length
  have inVocab : (ForwardSite.token .subsequent v).toNat < 32000 := by
    change ((word v 15).setWidth 32).toNat < 32000
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := state.nextToken; omega)]
    exact state.nextToken
  obtain ⟨w, path, keep, bp, count, index, _, chosen⟩ := Assistant.nextToken v m st
    (i:=i) (n:=n) (by simp [i]) (by simp [n]) small (state.stack ▸ slot mem 8 8 (by decide) (by decide))
    tokens (fun _ => inVocab)
  have len : Assistant.length w = Assistant.length v := congrArg (fun r : Value => (r.get 64).setWidth 32) count
  have inc : (if i<n then i+1 else i) ≤ n := by have : i≤n := state.indexBound; split <;> omega
  refine ⟨w,path,?_,chosen,(congrArg (Value.get 64) keep.stack).trans state.stack,
    (congrArg (Value.get 64) keep.sampler).trans state.sampler,keep.controls.trans state.controls,
    keep.df ▸ state.df,len.trans state.count,?_,fun h => nomatch h⟩
  · change ((w[5].get 64).setWidth 32).toNat = pos
    rw [bp, show (v[5].get 64).setWidth 32=BitVec.ofNat 32 pos from position, BitVec.toNat_ofNat]
    omega
  · rw [index,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (if i<n then i+1 else i)<2^32)]
    exact inc

theorem selectNext {c pos v m} (state : State c pos v m) (position : (word v 5).setWidth 32 = BitVec.ofNat 32 pos)
    (bound : pos < 512) (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 6 (Assistant.choose v m st) ((ForwardSite.block .subsequent w m).withStack st) ∧
      Selected c .subsequent pos false w m := by
  obtain ⟨_,_,mem⟩ := state.memory
  exact selectNextFromStorage state mem.toStorage position bound st

/-- Values required on a successful encode and assistant printf return at the
    actual token-count block. The two-token minimum is used by the output cap. -/
structure CountEntry (c : Context) (again : Bool) (pos : Nat) (v : Regs) (m : KernelData) : Prop where
  position : (if again then ((word v 5).setWidth 32).toNat else 0) = pos
  two : 2 ≤ (memLoad m (Alloc.sp c.caller+92) 32).toNat
  stack : word v 4 = Alloc.sp c.caller
  sampler : word v 13 = word c.caller.args 2
  controls : savedControls v = savedControls c.caller.args
  df : v[22].get 1 = 0
  first : again=false → word v 14 = c.tokens
  reset : again=true → Assistant.index v = 0

theorem selectFreshFromStorage {c again pos v m H timer user} (mem : Storage c m H timer user) (start : CountEntry c again pos v m)
    (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 7 (Assistant.count again v m st) ((ForwardSite.block (Assistant.computeSite again) w m).withStack st) ∧
      Selected c (Assistant.computeSite again) pos true w m := by
  obtain ⟨w, path, picked⟩ := Assistant.fresh again v m st mem.tokensValid start.two
    (by rw [start.stack]; simp) (start.stack ▸ slot mem 92 4 (by decide) (by decide))
    start.first (fun yes => ⟨start.reset yes, start.stack ▸ slot mem 8 8 (by decide) (by decide),
      by unfold Assistant.array; rw [start.stack]; exact mem.array⟩)
  have count : Assistant.length w = memLoad m (Alloc.sp c.caller+92) 32 := by simpa using picked.count
  have more : (Assistant.index w).toNat < (Assistant.length w).toNat := count ▸ picked.pending
  exact ⟨w,path,by rw [picked.position]; cases again <;> exact start.position,picked.vocabulary,
    (congrArg (Value.get 64) picked.kept.stack).trans start.stack,
    (congrArg (Value.get 64) picked.kept.sampler).trans start.sampler,picked.kept.controls.trans start.controls,
    picked.kept.df ▸ start.df,count,Nat.le_of_lt more,fun _ => more⟩

theorem selectFresh {c again pos v m H phase} (mem : MemoryAt c m H phase) (start : CountEntry c again pos v m)
    (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 7 (Assistant.count again v m st) ((ForwardSite.block (Assistant.computeSite again) w m).withStack st) ∧
      Selected c (Assistant.computeSite again) pos true w m :=
  selectFreshFromStorage mem.toStorage start st

end ProvableZdr.Llama2c.ChatLoop.Loop
