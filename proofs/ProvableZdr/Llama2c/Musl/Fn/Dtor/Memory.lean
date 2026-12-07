import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Musl.Fn.Clones

namespace ProvableZdr.Llama2c.Crt.Dtor
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Img StackWords

abbrev completed : BitVec 64 := 0x417320
abbrev weakSlot : BitVec 64 := 0x416fe0
abbrev callbackRet : BitVec 64 := 0x4014fc
abbrev frameSlot (c : Call) (i : Fin 3) := slot (n:=2) c i

structure Ready (c : Call) : Prop where
  ret : c.Returnable
  room : Room 2 c
  rbp : c.args[5]=⟨64,word c.args 5⟩
  flag : Readable c.mem completed 1 ∧ Writable code c.mem completed 1
  weak : Readable c.mem weakSlot 8 ∧ memLoad c.mem weakSlot 64=0
  weakApart : Apart c.mem weakSlot 8 (frameSlot c 1) 8
  flagApart : ∀ i : Fin 3, Apart c.mem (frameSlot c i) 8 completed 1

def saveBP (c : Call) := memStore c.mem (frameSlot c 1) (word c.args 5)
def saveCall (c : Call) := memStore (saveBP c) (frameSlot c 2) callbackRet
def mark (c : Call) := memStore (saveCall c) completed (1 : BitVec 8)
def result (c : Call) := if memLoad c.mem completed 8=0 then mark c else c.mem
def writes (c : Call) : List Range := [(frameSlot c 1,8),(frameSlot c 2,8),(completed,1)]

theorem bpFrame (c : Call) : KeptBytes c.mem (saveBP c) [(frameSlot c 1,8)] := KeptBytes.store ..
theorem callFrame (c : Call) : KeptBytes c.mem (saveCall c) [(frameSlot c 1,8),(frameSlot c 2,8)] :=
  (bpFrame c).trans (KeptBytes.store ..)
theorem markedFrame (c : Call) : KeptBytes c.mem (mark c) (writes c) :=
  (callFrame c).trans (KeptBytes.store ..)

theorem weakAfter (c : Call) (h : Ready c) : Readable (saveBP c) weakSlot 8 ∧ memLoad (saveBP c) weakSlot 64=0 :=
  ⟨(bpFrame c).readable h.weak.1,(memLoad_memStore_apart_kernel _ _ h.weak.1.1 h.weakApart).trans h.weak.2⟩

theorem retAfterPush (c : Call) (h : Ready c) : memLoad (saveCall c) (frameSlot c 2) 64=callbackRet :=
  memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((bpFrame c).writable (h.room.write 2 (by decide)))

theorem wordsAfterMark (c : Call) (h : Ready c) :
    memLoad (mark c) (frameSlot c 1) 64=word c.args 5 ∧ memLoad (mark c) c.rsp 64=c.ret := by
  have outside : ∀ pair ∈ ([(1,word c.args 5),(2,callbackRet)] : List (Fin 3 × BitVec 64)), pair.1≠0 := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> decide
  have base := StackWords.save_load c h.room 1 [(1,word c.args 5),(2,callbackRet)] c.mem rfl outside
  have ra := StackWords.save_load c h.room 0 [(1,word c.args 5),(2,callbackRet)] c.mem rfl outside
  have untouched (i : Fin 3) : memLoad (mark c) (frameSlot c i) 64=memLoad (saveCall c) (frameSlot c i) 64 :=
    memLoad_memStore_apart_kernel _ _ (h.room.read i).1 (Apart.of_space' (callFrame c).space (h.flagApart i))
  refine ⟨(untouched 1).trans base,?_⟩
  have zero : frameSlot c 0=c.rsp := BitVec.sub_zero _
  change memLoad (saveCall c) (frameSlot c 0) 64=memLoad c.mem (frameSlot c 0) 64 at ra
  simpa only [zero,Call.ret] using (untouched 0).trans ra

theorem resultFrame (c : Call) : KeptBytes c.mem (result c) (writes c) := by
  unfold result
  split
  · exact markedFrame c
  · exact KeptBytes.refl ..

end ProvableZdr.Llama2c.Crt.Dtor
