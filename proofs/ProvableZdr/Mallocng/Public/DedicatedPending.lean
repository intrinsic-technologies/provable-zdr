import ProvableZdr.Mallocng.Public.DedicatedMemory
import ProvableZdr.Mallocng.Public.CallerStore

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs StepsLe word savedControls KeptBytes)
open AllocSlot (GroupPlacement groupRegion saved spills)

def dedicatedPages (c : HeapCall) := (request c + 20 + 4095) / 4096
def pendingRegion (c : HeapCall) (base : BitVec 64) := groupRegion base 0 (dedicatedPages c)
def pendingHeap (c : HeapCall) (base : BitVec 64) := mapHeap c.H [pendingRegion c base]

structure PendingState (c : HeapCall) (v : Regs) (m : KernelData) : Prop where
  large : mmapThreshold ≤ request c
  bounded : request c ≤ requestMax
  caller : CallerMemory c m (pendingHeap c (word v 3))
  regs : PublicRegs c v
  len : word v 12 = word c.call.args 7 + 20
  lock : word v 14 = mallocLockAddr
  placement : GroupPlacement c.call.mem (word v 3) (dedicatedPages c)
  fresh : MapFreshBytes m [pendingRegion c (word v 3)]
  frame : HeapFrameW c.H (ownWrites c ScratchDepth.dedicatedDepth) c.call.mem m (pendingHeap c (word v 3))

inductive Ready28 (c : HeapCall) (s : Frames) (rs : Replies) : Thread KernelData → Prop
  | mk {v m} (atCall : Meta28 c s rs (blk 28 Fn.__libc_malloc_impl.b28 v m s))
      (state : PendingState c v m) (trace : ∀ r∈rs, SiteReply c.E c.call.mem.current r) :
      Ready28 c s rs (blk 28 Fn.__libc_malloc_impl.b28 v m s)

theorem dedicated_length_pages {c : HeapCall} (bounded : request c ≤ requestMax) :
    LinuxUser.Syscalls.Memory.Range.pageCount (word c.call.args 7 + 20) = dedicatedPages c := by
  change ((word c.call.args 7 + 20).toNat + 4096 - 1) / 4096 = _
  have bound : (word c.call.args 7).toNat + 20 < 2^64 := by
    change (word c.call.args 7).toNat ≤ 9223372036854771710 at bounded
    omega
  rw [BitVec.toNat_add]
  change (((word c.call.args 7).toNat + 20) % 2^64 + 4096 - 1) / 4096 = _
  rw [Nat.mod_eq_of_lt bound]
  rfl

/-- A successful dedicated mapping reaches the metadata call with its exact page
count, the six caller saves, and a placement witness in the original address space. -/
theorem dedicated_pending : PureEdge Mapped25 Ready28 128 := by
  rintro c s rs t hp ⟨v,m,rfl,atMap,success⟩
  cases atMap with
  | @mk before after t d args m o start call ctx pre post trace =>
    have bounds : mmapThreshold ≤ request c ∧ request c ≤ requestMax := by cases start; exact ⟨‹_›,‹_›⟩
    obtain ⟨a,regs,arg,dc,entry,mem⟩ := map_origin hp start call ctx
    have dregs : d.args=args := congrArg Call.args dc
    have dmem : d.mem=m := by simpa [mem] using congrArg Call.mem dc
    have old := dedicated_pushed hp regs (dmem.trans mem)
    obtain ⟨extra,effect⟩ := dedicated_map_effect hp regs (dmem.trans mem) (dregs ▸ entry)
      (dregs ▸ dmem ▸ pre) post.1.1
    rw [arg,dedicated_length_pages bounds.2] at effect
    rcases effect.layout with ⟨bad,_⟩ | ⟨place,rfl⟩
    · exact False.elim (success bad)
    obtain ⟨caller,_⟩ := mapped_caller 144 (by decide) (by decide) hp old effect
    have ret : d.Returns o := by
      rcases post.1.1 with ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩|⟨_,_,h,_⟩ <;> exact h
    obtain ⟨_,sp,_,bp,len,_,_,_,ctl⟩ := ret
    have atMap := ReturnedTo.mk (body:=Fn.__libc_malloc_impl.b25) start call ctx pre post trace
    obtain ⟨w,z,path,state,base,lock,keep⟩ := dedicated_sequence_run o.values o.store s success effect.inv effect.inj hp.code
    have moved := caller_stores 72 (by decide) (by decide) hp caller state.kept (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr; exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
      state.inv rfl rfl rfl
    obtain ⟨sp',bp',len',df',ctl'⟩ : word w 4=word o.values 4 ∧ word w 5=word o.values 5 ∧
        word w 12=word o.values 12 ∧ w[22]=o.values[22] ∧ savedControls w=savedControls o.values := by
      simpa only [mapPreserved,Prod.mk.injEq] using keep
    have here : d.rsp = word a 4-8 := (congrArg (fun v : Regs => word v 4) dregs).trans entry.sp
    have pub : PublicRegs c w := ⟨bp'.trans (bp.trans (dregs ▸ entry.bp.trans regs.req)),
      by rw [sp',sp,here,regs.sp]; bv_omega, ctl'.trans (ctl.trans (dregs ▸ entry.ctl.trans regs.ctl)),
      by rw [df',post.1.2]; change d.args[22]=_; rw [dregs,entry.df,regs.df]⟩
    have space : Memory.space d.mem=Memory.space c.call.mem := by
      rw [dmem,mem]
      exact ((ProvableZdr.Llama2c.StackWords.save_kept c.call (spills c.call) c.call.mem).trans
        (KeptBytes.store _ _ mapPC)).space
    refine ⟨_,path,.mk (.mk atMap path) ⟨bounds.1,bounds.2,?_,pub,?_,lock,?_,?_,?_⟩ trace⟩
    · rw [base]; exact moved.1
    · rw [len',len,dregs,entry.len,arg]
    · rw [base]; exact {place with unmapped:=space ▸ place.unmapped}
    · rw [base];apply effect.freshBytes.kept state.kept effect.inj
      intro w hw;obtain rfl := List.mem_singleton.mp hw
      exact ⟨effect.inv.2.1.ctxRW.1.1,fun r hr => effect.inv.1.regionsCtx r (List.mem_append_right _ hr)⟩
    · rw [base]
      exact ScratchDepth.bounded_stores (ScratchDepth.dedicated_mapped_frame hp regs (dmem.trans mem) effect)
        state.kept effect.inj effect.sys effect.inv (ScratchDepth.dedicated_stack hp caller.write) rfl
        (fun w hw => List.mem_singleton.mp hw ▸ .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))


end ProvableZdr.Mallocng.Malloc.Public
