import ProvableZdr.Llama2c.BuildTokenizer.BuildAllocate
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord
import ProvableZdr.Llama2c.BuildTokenizer.BuildShutdown
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Mallocng.Free.Public
import ProvableZdr.Llama2c.Basic.Contracts

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Mallocng

set_option maxRecDepth 12000

inductive Allocation where | table | scores | piece

def Allocation.label : Allocation → Nat | .table => 0 | .scores => 1 | .piece => 16
noncomputable def Allocation.body : Allocation → Placement → Body KernelData | .table => b0 | .scores => b1 | .piece => b16
noncomputable def Allocation.afterBody : Allocation → Placement → Body KernelData | .table => b1 | .scores => b2 | .piece => b17
def Allocation.guard : Allocation → BitVec 64 | .table => 0x40420f | .scores => 0x40421b | .piece => 0x404499
def Allocation.addr (a : Allocation) (c : Call) := match a with | .table => c.rsp-80 | _ => slot c.args
def Allocation.beforePush (a : Allocation) (c : Call) : KernelData := match a with
  | .table => countMem c
  | .scores => memStore c.mem (word c.args 5) (word c.args 0)
  | .piece => c.mem

def Allocation.args (a : Allocation) (c : Call) (w : Regs) : Prop := match a with
  | .table => TableArgs c w
  | .scores => word w 7=word c.args 13 ∧ word w 4=slot c.args ∧ RegistersKeptBut [4,7] c.args w
  | .piece => word w 7=((recordLen c.args c.mem)+1).signExtend 64 ∧ w[14]=⟨64,recordSlot c.args c.mem⟩ ∧
      w[15]=⟨64,(recordLen c.args c.mem).setWidth 64⟩ ∧ word w 4=slot c.args ∧ RegistersKeptBut [0,4,7,14,15] c.args w

def Allocation.room (a : Allocation) (c : Call) : Prop := match a with
  | .table => StackWords.Room 10 c ∧ (word c.args 2).setWidth 32=32000 ∧ Writable Img.image.code c.mem (word c.args 7+24) 4
  | .scores => Writable Img.image.code c.mem (word c.args 5) 8 ∧ Writable Img.image.code c.mem (slot c.args) 8
  | .piece => Readable c.mem (word c.args 4+12) 4 ∧ Readable c.mem (word c.args 5) 8 ∧ Writable Img.image.code c.mem (slot c.args) 8

abbrev Allocation.call (a : Allocation) (c : Call) (w : Regs) : Call :=
  ⟨w,memStore (a.beforePush c) (a.addr c) a.guard⟩

private theorem allocSite {a c} (r : Allocation.room a c) (s : Frames) :
    ∃ w, (block a.label a.body c.args c.mem s).blockStep Img.image=.ofOption
      (Thread.enterFn Img.image "malloc" w (a.call c w).mem (frames (a.label+1) a.guard s)) ∧ a.args c w := by
  cases a with
  | table => exact tableMalloc c s r.1 r.2.1 r.2.2
  | scores => exact scoreMalloc c.args c.mem s r.1 r.2
  | piece => exact pieceMalloc c.args c.mem s r.1 r.2.1 r.2.2

private theorem allocPushRoom {a c} (r : Allocation.room a c) : Writable Img.image.code (a.beforePush c) (a.addr c) 8 := by
  cases a with
  | table =>
    change Writable Img.image.code (countMem c) (c.rsp-80) 8
    unfold countMem
    rw [writable_memStore_iff]
    have wr : Writable Img.image.code c.mem (c.rsp-80) 8 := r.1.write 10 (by decide)
    exact (StackWords.save_kept c (savedWords c) c.mem).writable wr
  | scores =>
    change Writable Img.image.code (memStore c.mem (word c.args 5) (word c.args 0)) _ 8
    rw [writable_memStore_iff]; exact r.2
  | piece => exact r.2.2

private theorem taskAfterStore {m m' W tid} (fr : KeptBytes m m' W) (t : CallsTaskEntry m tid) : CallsTaskEntry m' tid := by
  obtain ⟨_,eq⟩ := fr.eq
  rw [eq]; exact t.of_tasks rfl rfl

private theorem allocTask {c tid} (a : Allocation) (w : Regs) (t : CallsTaskEntry c.mem tid) : CallsTaskEntry (a.call c w).mem tid := by
  apply taskAfterStore (KeptBytes.store (a.beforePush c) (a.addr c) a.guard)
  cases a with
  | table =>
    change CallsTaskEntry (countMem c) tid
    unfold countMem
    exact taskAfterStore (KeptBytes.store (StackWords.save c (savedWords c) c.mem) (word c.args 7+24) (32000:BitVec 32))
      (taskAfterStore (StackWords.save_kept c (savedWords c) c.mem) t)
  | scores =>
    change CallsTaskEntry (memStore c.mem (word c.args 5) (word c.args 0)) tid
    exact taskAfterStore (KeptBytes.store c.mem (word c.args 5) (word c.args 0)) t
  | piece => exact t

abbrev allocSpec := Llama2c.ReadCheckpoint.relax (mallocSpec replyRule)

/-- The allocator proof supplies its malloc implementation contract. For every actual
    allocation the continuation receives the complete heap post, including both
    NULL and non-NULL outcomes, after the checked return guard. -/
theorem mallocGame (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (Q : List α → Thread KernelData → Prop) (a : Allocation) (c : Call) (s : Frames) (n : Nat)
    (r : a.room c) (t : CallsTaskEntry c.mem tid)
    (admits : ∀ w, a.args c w → ∃ hc : HeapCall, hc.call=a.call c w ∧ allocSpec.pre hc w (a.call c w).mem ∧
      ∀ o rs, allocSpec.post hc o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q n (base++callsObserved obs rs) (block (a.label+1) a.afterBody o.values o.store s)) :
    CallsSegment L tid obs Q (15+(callsBudget Img.image "malloc" allocSpec 0+(n+1))) base
      (block a.label a.body c.args c.mem s) := by
  obtain ⟨w,call,args⟩ := allocSite r s
  obtain ⟨hc,e,pre,next⟩ := admits w args
  have sat := Llama2c.ReadCheckpoint.relax_satisfies (public_malloc_of_impl mallocA)
  obtain ⟨u,entered,game⟩ := Calls.budget sat 0 hc w _ (Nat.le_refl _) pre (frames (a.label+1) a.guard s)
  rw [entered] at call
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup call
  have task := allocTask a w t
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have sp : word w 4=a.addr c := by cases a with
    | table => exact args.sp
    | scores => exact args.2.1
    | piece => exact args.2.2.2.1
  have tag : hc.call.ret=a.guard := by
    rw [e]; change memLoad _ (word w 4) 64=_
    rw [sp]; exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ (allocPushRoom r)
  have seg : CallsSegment L tid obs Q (callsBudget Img.image "malloc" allocSpec 0+(n+1)) base u := by
    apply Calls.resumeOrStop (game K L tid task.current task.alone α obs base) (store ▸ task)
    · intro o rs post cur
      have hp := post
      obtain ⟨_,_,heap,_,_⟩ := hp
      have guard := heap.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩:Value)) tag)
      have ret : Thread.ret Img.image (frames (a.label+1) a.guard s) o=.next (block (a.label+1) a.afterBody o.values o.store s) := by
        unfold frames; rw [Thread.ret_call,guard,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
        cases a <;> rfl
      exact ⟨_,ret,next o rs post cur⟩
    · intro _ _ _ no; exact no.elim
    · intro _ _ _ no; exact no.elim
  have loc (l : ExpiryLocalImage Img.image) := l "build_tokenizer" _ a.label (a.body Img.place_build_tokenizer)
    lookup (show (ir Img.place_build_tokenizer).blocks a.label=some (a.body Img.place_build_tokenizer) by cases a <;> rfl)
  have len : max 1 (((ir Img.place_build_tokenizer).counts a.label).length-0)≤15 := by cases a <;> decide
  exact (CallsInvariant.steps loc path seg).mono (by change max 1 (((ir Img.place_build_tokenizer).counts a.label).length-0)+_≤_; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Build
