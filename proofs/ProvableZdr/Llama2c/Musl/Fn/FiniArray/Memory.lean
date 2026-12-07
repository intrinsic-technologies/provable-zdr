import ProvableZdr.Llama2c.Musl.Fn.FiniArray.Blocks
import ProvableZdr.Llama2c.Musl.Fn.Dtor.Run

namespace ProvableZdr.Llama2c.Crt.FiniArray
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev slot (c : Call) (i : Fin 7) := StackWords.slot (n:=6) c i

structure Layout (c : Call) : Prop where
  ret : c.Returnable
  room : StackWords.Room 6 c
  array : Readable c.mem first 8 ∧ memLoad c.mem first 64=link "__do_global_dtors_aux"
  flag : Readable c.mem Dtor.completed 1 ∧ Writable image.code c.mem Dtor.completed 1
  weak : Readable c.mem Dtor.weakSlot 8 ∧ memLoad c.mem Dtor.weakSlot 64=0
  arrayApart : ∀ i ∈ ([1,2] : List (Fin 7)), Apart c.mem first 8 (slot c i) 8
  weakApart : ∀ i ∈ ([1,2,4,5] : List (Fin 7)), Apart c.mem Dtor.weakSlot 8 (slot c i) 8
  flagApart : ∀ i : Fin 7, i≠3 → Apart c.mem (slot c i) 8 Dtor.completed 1

/-- Exact restoration of raw register tags additionally uses ordinary 64-bit inputs. -/
structure Ready (c : Call) : Prop extends Layout c where
  bx : c.args[3]=⟨64,word c.args 3⟩
  bp : c.args[5]=⟨64,word c.args 5⟩

def pushed (c : Call) := memStore (saved c) (slot c 4) resumePC

theorem savedFrame (c : Call) : KeptBytes c.mem (saved c) [(slot c 1,8),(slot c 2,8)] :=
  (KeptBytes.store ..).trans (KeptBytes.store ..)

theorem pushFrame (c : Call) : KeptBytes c.mem (pushed c) [(slot c 1,8),(slot c 2,8),(slot c 4,8)] :=
  (savedFrame c).trans (KeptBytes.store ..)

theorem arrayAfter (c : Call) (h : Layout c) : Readable (saved c) first 8 ∧ memLoad (saved c) first 64=link "__do_global_dtors_aux" := by
  refine ⟨(savedFrame c).readable h.array.1,((savedFrame c).load h.array.1.1 ?_).trans h.array.2⟩
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact h.arrayApart 1 (by decide)
  · exact h.arrayApart 2 (by decide)

def childIndex (i : Fin 3) : Fin 7 := ⟨4+i.val,by omega⟩

theorem childSlot {a : Regs} {c : Call} (sp : (Call.mk a (pushed c)).rsp=slot c 4) (i : Fin 3) :
    Dtor.frameSlot ⟨a,pushed c⟩ i=slot c (childIndex i) := by
  change (Call.mk a (pushed c)).rsp-BitVec.ofNat 64 (8*i.val)=_
  rw [sp]
  have cases_ : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases_ with rfl|rfl|rfl
  · change c.rsp-32-0=c.rsp-32; bv_omega
  · change c.rsp-32-8=c.rsp-40; bv_omega
  · change c.rsp-32-16=c.rsp-48; bv_omega

theorem childReady {a : Regs} {c : Call} (h : Layout c) (sp : (Call.mk a (pushed c)).rsp=slot c 4)
    (bp : a[5]=⟨64,first⟩) : Dtor.Ready ⟨a,pushed c⟩ := by
  let child : Call := ⟨a,pushed c⟩
  have frame := pushFrame c
  have shift := childSlot sp
  have ra : child.ret=resumePC := by
    unfold Call.ret
    rw [show child.rsp=slot c 4 from sp]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ ((savedFrame c).writable (h.room.write 4 (by decide)))
  have ret : child.Returnable := ⟨sp ▸ frame.readable (h.room.read 4),ra ▸ (by decide : resumePC.toNat<Memory.userLimit)⟩
  have room : StackWords.Room 2 child := by
    constructor
    · intro i
      change Readable (pushed c) (Dtor.frameSlot child i) 8
      rw [shift i]; exact frame.readable (h.room.read _)
    · intro i _
      change Writable image.code (pushed c) (Dtor.frameSlot child i) 8
      rw [shift i]; exact frame.writable (h.room.write _ (by intro e; have := congrArg Fin.val e; change 4+i.val=0 at this; omega))
    · intro i j neq
      change Apart (pushed c) (Dtor.frameSlot child i) 8 (Dtor.frameSlot child j) 8
      rw [shift i,shift j]
      apply Apart.of_space' frame.space (h.room.apart _ _ ?_)
      intro eq
      exact neq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  have weak : memLoad (pushed c) Dtor.weakSlot 64=0 := by
    refine (frame.load h.weak.1.1 ?_).trans h.weak.2
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.weakApart 1 (by decide)
    · exact h.weakApart 2 (by decide)
    · exact h.weakApart 4 (by decide)
  exact ⟨ret,room,by change a[5]=⟨64,a[5].get 64⟩; rw [bp]; rfl,
    ⟨frame.readable h.flag.1,frame.writable h.flag.2⟩,⟨frame.readable h.weak.1,weak⟩,
    (shift 1).symm ▸ Apart.of_space' frame.space (h.weakApart _ (by decide)),
    fun i => (shift i).symm ▸ Apart.of_space' frame.space (h.flagApart _ (by intro e; have := congrArg Fin.val e; change 4+i.val=3 at this; omega))⟩

/-- After the callback, the original return address and the saved RBX/RBP
    remain available for the wrapper epilogue on both destructor paths. -/
theorem callerWords {a : Regs} {c : Call} (h : Layout c) (sp : (Call.mk a (pushed c)).rsp=slot c 4) :
    let n := Dtor.result ⟨a,pushed c⟩
    memLoad n (slot c 2) 64=word c.args 3 ∧ memLoad n (slot c 1) 64=word c.args 5 ∧
    memLoad n c.rsp 64=c.ret := by
  let child : Call := ⟨a,pushed c⟩
  have fr := Dtor.resultFrame child
  have same (i : Fin 7) (small : i.val≤2) :
      memLoad (Dtor.result child) (slot c i) 64=memLoad (pushed c) (slot c i) 64 := by
    apply fr.load (h.room.read i).1
    intro w hw
    simp only [Dtor.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact (childSlot sp 1).symm ▸ Apart.of_space' (pushFrame c).space (h.room.apart i (childIndex 1) (by intro e; have := congrArg Fin.val e; change i.val=5 at this; omega))
    · exact (childSlot sp 2).symm ▸ Apart.of_space' (pushFrame c).space (h.room.apart i (childIndex 2) (by intro e; have := congrArg Fin.val e; change i.val=6 at this; omega))
    · exact Apart.of_space' (pushFrame c).space (h.flagApart i (by intro e; subst i; contradiction))
  let writes : List (Fin 7 × BitVec 64) := [(1,word c.args 5),(2,word c.args 3),(4,resumePC)]
  have pos : ∀ x ∈ writes, x.1≠0 := by
    intro x hx; simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp only <;> decide
  have load (i : Fin 7) := StackWords.save_load c h.room i writes c.mem rfl pos
  have ret := (same 0 (by decide)).trans (load 0)
  change memLoad (Dtor.result child) (slot c 0) 64=memLoad c.mem (slot c 0) 64 at ret
  have zero : slot c 0=c.rsp := BitVec.sub_zero _
  exact ⟨(same 2 (by decide)).trans (load 2),(same 1 (by decide)).trans (load 1),by simpa only [zero,Call.ret,child] using ret⟩

end ProvableZdr.Llama2c.Crt.FiniArray
