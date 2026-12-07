import ProvableZdr.Llama2c.Musl.Fn.QsortLocals
import ProvableZdr.Llama2c.Musl.Fn.SiftCall
import ProvableZdr.Llama2c.Img.Evals480

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree StackWords

/-- Both build-loop calls to sift save the head and rank in the same locations. -/
def siftPC (pair : Bool) : BitVec 64 := if pair then 0x4107cc else 0x4106db

def siftMem (t : Header) (u : Tree) (m : KernelData) (pair : Bool) :=
  memStore (memStore (memStore m (t.sp+44) (BitVec.ofNat 32 u.rank)) (t.sp+32)
    (cell t.base u.root)) (t.sp-8) (siftPC pair)

def siftChild (t : Header) (u : Tree) (keys : Nat → List UInt8) (w : Regs) (m : KernelData) :
    Sift.SiftCall := ⟨⟨w,m⟩,t.base,u,keys⟩

noncomputable abbrev siftSite (pair : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  block (if pair then 16 else 4) (if pair then Fn.__qsort_r.b16 else Fn.__qsort_r.b4) v m s

def siftResume (pair : Bool) := if pair then 17 else 5

theorem Stack.localWrite {c} (stk : Stack c) (off n : Nat) (inside : off+n ≤ 888) :
    Writable code c.mem ((header c).sp + BitVec.ofNat 64 off) n := by
  have a := stk.localNat (show off ≤ 888 by omega)
  have b := stk.bot
  have lo := stk.low
  apply stk.write.sub <;> omega

structure SiftDispatch (t : Header) (u : Tree) (keys : Nat → List UInt8) (v w : Regs)
    (m : KernelData) : Prop where
  args : Sift.Args (siftChild t u keys w m)
  sp : word w 4 = t.sp-8
  lp : word w 9 = t.sp+64
  saved : CalleeSavedKept v w
  df : w[22] = v[22]

set_option maxRecDepth 8192 in
/-- Execute either direct CALL, including the two spills, the actual return
address, and all six sift arguments. The incoming continuation is arbitrary. -/
theorem dispatchSift {c : Call} {u mask v m W} (pair : Bool) (keys : Nat → List UInt8)
    (s : List (Frame KernelData)) (stk : Stack c) (frame : KeptBytes c.mem m W)
    (fixed : Fixed c m) (live : Live (header c) u mask v) :
    let t := header c
    let z := siftMem t u m pair
    ∃ w, (siftSite pair v m s).blockStep image = .ofOption (Thread.enterFn image "sift" w z
        (.call "__qsort_r" (siftResume pair) (some ⟨64,siftPC pair⟩) :: s)) ∧
      SiftDispatch t u keys v w z := by
  let t := header c
  have sp : v[4].get 64 = t.sp := live.sp
  have rank : (v[10].get 64).setWidth 32 = BitVec.ofNat 32 u.rank := live.rank
  have hd : v[7].get 64 = cell t.base u.root := live.head
  have rankWr : Writable code m (t.sp+44) 4 := frame.writable (stk.localWrite 44 4 (by decide))
  have headWr : Writable code m (t.sp+32) 8 := frame.writable (stk.localWrite 32 8 (by decide))
  have pcWr : Writable code m (t.sp-8) 8 := by
    have eq : t.sp-8 = slot c (112 : Slot) := by change c.rsp-888-8=c.rsp-896; bv_omega
    rw [eq]; exact frame.writable (stk.room.write 112 (by decide))
  have cmp := fixed.comparator
  have ctx := fixed.context
  change Readable m (t.sp+8) 8 ∧ memLoad m (t.sp+8) 64 = _ at cmp
  change Readable m (t.sp+16) 8 ∧ memLoad m (t.sp+16) 64 = _ at ctx
  cases pair <;> simp only [siftSite,siftResume,siftPC,Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [Fn.__qsort_r.b4_eval] | rw [Fn.__qsort_r.b16_eval]
    dsimp only
    simp only [sp,rank,hd,image_code,cmp.1,ctx.1,writable_memStore_iff,rankWr,headWr,pcWr,
      ↓reduceIte,cmp.2,ctx.2,Thread.transfer_call_fn]
    refine ⟨_,rfl,⟨⟨live.head,live.width,rfl,rfl,?_⟩,rfl,live.lp,CalleeSavedKept.refl _,rfl⟩⟩
    change ((BitVec.ofNat 32 u.rank).setWidth 64).setWidth 32 = BitVec.ofNat 32 u.rank
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

end ProvableZdr.Llama2c.Qsort
