import ProvableZdr.Mallocng.ScratchDepth.FreePost
import ProvableZdr.Mallocng.ScratchDepth.MallocSpec
import ProvableZdr.Mallocng.SlotInstall

namespace ProvableZdr.Mallocng.ScratchDepth
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (word)

/-- A live user slot and its immediately owning, directly mapped group. -/
def MappedOwner (H : HeapState) (p : BitVec 64) : Prop :=
  ∃ g ∈ H.metas, ∃ s ∈ H.slots, ∃ n,
    s.owner = g.addr ∧ SlotGeom g s ∧ s.occ = .user n ∧ s.ptr = p ∧ g.maplen ≠ 0

theorem MappedOwner.forFree {H p} (owner : MappedOwner H p) (c : HeapCall) (heap : c.H = H) :
    Free.MappedAllocation c p := by
  change MappedOwner c.H p
  simpa only [heap] using owner

theorem mappedOwner_addSlot {E H g s m n} (member : g ∈ H.metas)
    (owner : s.owner = g.addr) (wf : HeapWF E (H.addSlot s))
    (allocated : NewAlloc E m H (H.addSlot s) s.ptr n) (mapped : g.maplen ≠ 0) :
    MappedOwner (H.addSlot s) s.ptr := by
  have slot : s ∈ (H.addSlot s).slots := List.mem_cons_self
  obtain ⟨x,hx,addr,geom⟩ := wf.slotOk s slot
  have eq := wf.layout.meta_unique (H := H.addSlot s) member hx (addr.trans owner)
  subst x
  cases occ : s.occ with
  | user k => exact ⟨g,member,s,slot,k,owner,geom,occ,rfl,mapped⟩
  | group k =>
    have same : (H.addSlot s).allocs = H.allocs := by simp [HeapState.addSlot,HeapState.allocs,occ]
    have len := congrArg List.length (same.symm.trans allocated.2.1)
    simp at len

/-- The mapped-owner witness uses the same returned heap as the frame and allocation list. -/
def ownerPost (depth : Nat) (need : Prop) (rule : KernelState × Decision → Prop) (c : HeapCall)
    (o : CFG.Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) : Prop :=
  HeapTrace c.call.mem.current rule rs ∧ ∃ H, HeapPost c o H depth ∧ BytesKept c.call.mem o.store c.H.allocs ∧
    ((word o.values 0 = 0 ∧ H.allocs = c.H.allocs) ∨
      NewAlloc c.E o.store c.H H (word o.values 0) (word c.call.args 7).toNat ∧
      (need → MappedOwner H (word o.values 0)))

theorem ownerPost.forget {depth need rule c o rs} (h : ownerPost depth need rule c o rs) :
    (mallocSpecAt depth rule).post c o rs := by
  obtain ⟨trace,H,post,bytes,result⟩ := h
  exact ⟨trace,H,post,bytes,result.imp_right And.left⟩

theorem ownerPost.requireMapped {depth need rule c o rs} (h : ownerPost depth need rule c o rs) (required : need) :
    ownerPost depth True rule c o rs := by
  obtain ⟨trace,H,post,bytes,result⟩ := h
  exact ⟨trace,H,post,bytes,result.imp_right fun hit => ⟨hit.1,fun _ => hit.2 required⟩⟩

theorem ownerPost_expiry (depth : Nat) (need : Prop) (rule : KernelState × Decision → Prop) (c : HeapCall)
    (rs : List (KernelState × Decision)) (o : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => ownerPost depth need rule c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨trace,H,h,bytes,result⟩
  refine ⟨trace,H,⟨h.returns,h.inv.expired,AllInjective.expired h.inj,h.errno.expired,h.keep,
    ⟨h.frame.mappings,h.frame.bytes,h.frame.files,h.frame.kernel.expiredKernel time hf ht hd⟩,
    h.sys.expiredKernel time hf ht hd,h.dataBase,fun a ha => ⟨(h.keepAfterAtLeastOne a ha).1,
      readable_expired (h.keepAfterAtLeastOne a ha).2⟩,h.df,h.charge,h.cold⟩,bytes,?_⟩
  rcases result with failure | ⟨⟨nz,allocs,rd,wr⟩,owner⟩
  · exact .inl failure
  · exact .inr ⟨⟨nz,allocs,readable_expired rd,writable_expired wr⟩,owner⟩

def firstFileSpec (rule : KernelState × Decision → Prop) : CallsSpec where
  Ctx := HeapCall
  pre c args m := HeapPre c args m ∧ ((word c.call.args 7).toNat = 1264 ∧ c.H.metas = []) ∧ HeapRuleAt c.call.mem.current rule
  post := ownerPost 720 True rule

end ProvableZdr.Mallocng.ScratchDepth
