import ProvableZdr.Llama2c.ChatLoop.Alloc.MallocEntry
import ProvableZdr.Llama2c.ChatLoop.Lookup
import ProvableZdr.Llama2c.Musl.Stdio.HeapTail
import ProvableZdr.Llama2c.Img.Evals127

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Forward (Slot)
open ForwardSite (lookup)
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

private def pushedArgs (c : Call) : Regs :=
  let v := c.args
  #v[v[0],v[1],v[2],v[3],⟨64,c.rsp-48⟩,v[5],v[6],v[7],
    v[8],v[9],v[10],v[11],⟨64,word v 1⟩,⟨64,word v 2⟩,⟨64,word v 8⟩,v[15],
    v[16],v[17],v[18],v[19],v[20],v[21],v[22],v[23],
    v[24],v[25],v[26],v[27],v[28],v[29],v[30],v[31],
    v[32],v[33],v[34],v[35],v[36],v[37],v[38],v[39],
    v[40],v[41],v[42],v[43],v[44],v[45],v[46],v[47],
    v[48],v[49],v[50],v[51],v[52],v[53],v[54]]
noncomputable def start (c : Call) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",0,0,⟨c.args,b0 Img.place_chat,c.mem⟩,stack⟩
private noncomputable def pushed (c : Call) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",1,0,⟨pushedArgs c,b1 Img.place_chat,Slot.record (bottom c) c.mem (saves c)⟩,stack⟩
theorem startEntry (c : Call) (s : List (Frame KernelData)) :
    Thread.enterFn Img.image "chat" c.args c.mem s=some (start c s) := by
  rw [Thread.enterFn_of_func lookup]; rfl

theorem mallocEntry (c : Call) (s : List (Frame KernelData)) :
    Thread.enterFn Img.image "malloc" (args c) (stored c) (frames s)=some (atMalloc c s) := by
  have fn : Img.image.func "malloc"=some (Img.Fn.malloc.ir Img.place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  rw [Thread.enterFn_of_func fn]; rfl

private def rawSaves (c : Call) : KernelData :=
  let m := memStore c.mem (c.rsp-8) (word c.args 15)
  let m := memStore m (c.rsp-16) (word c.args 14)
  let m := memStore m (c.rsp-24) (word c.args 13)
  let m := memStore m (c.rsp-32) (word c.args 12)
  let m := memStore m (c.rsp-40) (word c.args 5)
  memStore m (c.rsp-48) (word c.args 3)

private theorem subAddr (c : Call) (i : Nat) (lo : i≤3408) :
    c.rsp-BitVec.ofNat 64 i=bottom c+BitVec.ofNat 64 (3408-i) := by
  unfold bottom
  rw [← BitVec.ofNat_sub_ofNat_of_le 3408 i (by omega : i<2^64) lo]
  bv_omega

private theorem push {c} (room : Room c) (s : List (Frame KernelData)) :
    (start c s).blockStep Img.image=.next (pushed c s) := by
  have wr (i : Nat) (lo : i≤3408) (fit : 3408-i+8≤3416) : Writable Img.image.code c.mem (c.rsp-BitVec.ofNat 64 i) 8 :=
    subAddr c i lo ▸ room.writeAt (3408-i) 8 fit (by decide)
  have saved : rawSaves c=Slot.record (bottom c) c.mem (saves c) := by
    unfold rawSaves
    rw [show c.rsp-8=_ from subAddr c 8 (by decide),show c.rsp-16=_ from subAddr c 16 (by decide),
        show c.rsp-24=_ from subAddr c 24 (by decide),show c.rsp-32=_ from subAddr c 32 (by decide),
        show c.rsp-40=_ from subAddr c 40 (by decide),show c.rsp-48=_ from subAddr c 48 (by decide)]
    simp only [saves,Slot.record,List.foldl_cons,List.foldl_nil,Slot.save]
  have raw : (start c s).blockStep Img.image=.next ⟨"chat",1,0,⟨pushedArgs c,b1 Img.place_chat,rawSaves c⟩,s⟩ := by
    unfold start; rw [Thread.blockStep_enter lookup,b0_eval]
    dsimp only
    simp only [writable_memStore_iff]
    have w8 : Writable Img.image.code c.mem (c.args[4].get 64-8) 8 := wr 8 (by decide) (by decide)
    have w16 : Writable Img.image.code c.mem (c.args[4].get 64-16) 8 := wr 16 (by decide) (by decide)
    have w24 : Writable Img.image.code c.mem (c.args[4].get 64-24) 8 := wr 24 (by decide) (by decide)
    have w32 : Writable Img.image.code c.mem (c.args[4].get 64-32) 8 := wr 32 (by decide) (by decide)
    have w40 : Writable Img.image.code c.mem (c.args[4].get 64-40) 8 := wr 40 (by decide) (by decide)
    have w48 : Writable Img.image.code c.mem (c.args[4].get 64-48) 8 := wr 48 (by decide) (by decide)
    rw [ite_eq_left w8,ite_eq_left w16,ite_eq_left w24,ite_eq_left w32,ite_eq_left w40,ite_eq_left w48]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    rfl
  unfold pushed; rw [← saved]; exact raw

private theorem allocate {c} (room : Room c) (s : List (Frame KernelData)) :
    (pushed c s).blockStep Img.image=.next (atMalloc c s) := by
  let m := Slot.record (bottom c) c.mem (saves c)
  let v := pushedArgs c
  have r := room.ofSpace (Slot.frame (bottom c) c.mem (saves c)).space
  have off (i : Nat) (lo : i≤3360) : v[4].get 64-BitVec.ofNat 64 i=bottom c+BitVec.ofNat 64 (3360-i) := by
    change c.rsp-48-BitVec.ofNat 64 i=_
    rw [← BitVec.ofNat_sub_ofNat_of_le 3360 i (by omega : i<2^64) lo]; unfold bottom; bv_omega
  have write (i len : Nat) (lo : i≤3360) (fit : 3360-i+len≤3416) (nz : 0<len) :
      Writable Img.image.code m (v[4].get 64-BitVec.ofNat 64 i) len :=
    off i lo ▸ r.writeAt (3360-i) len fit nz
  have w1 : Writable Img.image.code m (v[4].get 64-2304) 8 := write 2304 8 (by decide) (by decide) (by decide)
  have w2 : Writable Img.image.code m (v[4].get 64-2296) 8 := write 2296 8 (by decide) (by decide) (by decide)
  have w3 : Writable Img.image.code m (v[4].get 64-2284) 4 := write 2284 4 (by decide) (by decide) (by decide)
  have w4 : Writable Img.image.code m (v[4].get 64-2236) 4 := write 2236 4 (by decide) (by decide) (by decide)
  have w5 : Writable Img.image.code m (v[4].get 64-2336) 8 := write 2336 8 (by decide) (by decide) (by decide)
  have retPC : Img.place_chat.pc code 17=pc := by decide +kernel
  unfold pushed; rw [Thread.blockStep_enter lookup,b1_eval]; dsimp only
  simp only [writable_memStore_iff]
  rw [ite_eq_left w1,ite_eq_left w2,ite_eq_left w3,ite_eq_left w4,ite_eq_left w5,retPC,Thread.transfer_call_fn]
  have same {x y : Regs} {m n : KernelData} {f g : List (Frame KernelData)}
      (regEq : x=y) (memEq : m=n) (stkEq : f=g) :
      Thread.enterFn Img.image "malloc" x m f=Thread.enterFn Img.image "malloc" y n g := by
    subst y; subst n; subst g; rfl
  apply Thread.Outcome.ofOption_eq_next.mpr
  refine Eq.trans ?_ (mallocEntry c s)
  apply same
  · rw [show (pushedArgs c)[4].get 64-2336=_ from off 2336 (by decide)]; rfl
  · rw [show (pushedArgs c)[4].get 64-2304=_ from off 2304 (by decide),
        show (pushedArgs c)[4].get 64-2296=_ from off 2296 (by decide),
        show (pushedArgs c)[4].get 64-2284=_ from off 2284 (by decide),
        show (pushedArgs c)[4].get 64-2236=_ from off 2236 (by decide),
        show (pushedArgs c)[4].get 64-2336=_ from off 2336 (by decide)]
    rw [show (pushedArgs c)[7].get 64=word c.args 7 from rfl,
        show (pushedArgs c)[6].get 64=word c.args 6 from rfl,
        show (pushedArgs c)[9].get 64=word c.args 9 from rfl]
    simp only [stored,fields,Slot.record,List.foldl_append,List.foldl_cons,List.foldl_nil,Slot.save]
  · rfl

/-- Seventeen instructions initialize chat's stack and enter malloc(4608)
    beneath the actual caller frames. -/
theorem setup {c} (room : Room c) (s : List (Frame KernelData)) :
    StepsLe Img.image 17 (start c s) (atMalloc c s) :=
  (StepsLe.blockAt lookup (push room s) (by decide : max 1 (counts 0).length≤9)).trans
    (StepsLe.blockAt lookup (allocate room s) (by decide : max 1 (counts 1).length≤8))

end ProvableZdr.Llama2c.ChatLoop.Alloc
