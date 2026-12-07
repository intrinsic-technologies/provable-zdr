import ProvableZdr.Mallocng.Public.DedicatedOutcome

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word KeptBytes NumDisjoint)
open AllocSlot (CounterState)

theorem fresh_at_meta {c v m} (hp : HeapPre c c.call.args c.call.mem) (p : PendingState c v m) :
    MapFreshBytes (dedicatedMetaMem v m) [pendingRegion c (word v 3)] := by
  have state := (CounterState.start p.caller.inv p.caller.inj).put (k:=0x390) (by decide) (by decide) ((word v 2).setWidth 8)
  have push := KeptBytes.store (sequenceStore v m) (word v 4-8) dedicatedMetaPC
  apply p.fresh.kept (state.kept.trans push) p.caller.inj
  intro w hw
  rcases List.mem_append.mp hw with ctx|stack
  · obtain rfl := List.mem_singleton.mp ctx
    exact ⟨p.caller.inv.2.1.ctxRW.1.1,fun r hr => p.caller.inv.1.regionsCtx r (List.mem_append_right _ hr)⟩
  · obtain rfl := List.mem_singleton.mp stack
    have atPush : word v 4-8=c.call.rsp-80 := by rw [p.regs.sp,BitVec.sub_sub];rfl
    have sub := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
    have ext : Within (c.call.rsp-80,8) (scratchBase c,stackScratch+8) :=
      ⟨sub.1,Nat.le_trans sub.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    rw [atPush];exact ⟨Nat.le_trans sub.2 p.caller.read.1,fun r hr => NumDisjoint.within
      ⟨Nat.le_refl _,Nat.le_refl _⟩ ext (p.caller.stackRegions r (List.mem_append_right _ hr))⟩

theorem dedicated_fresh_return {c d args m o J} (hp : HeapPre c c.call.args c.call.mem)
    (ctx : pendingMetaContext c d args m) (am : AmPost d o J) (frame : MetaCallerFrame d o J) :
    MapFreshBytes o.store [pendingRegion c (word o.values 3)] := by
  obtain ⟨⟨⟨dc,_,_,_,_⟩,heap⟩,v,z,p,regs,rfl,_⟩ := ctx
  have group : word o.values 3=word v 3 := am.returns.2.2.1.trans
    ((congrArg (fun d : ProvableZdr.Llama2c.Call => word d.args 3) dc).trans regs.group)
  let r := pendingRegion c (word v 3)
  have hr : r∈d.H.regions := by rw [heap,regs.group];exact List.mem_append_right _ List.mem_cons_self
  have fresh := fresh_at_meta hp p
  have bytes := frame.pendingGroup r hr rfl r.range (List.mem_singleton_self _)
  have new := am.rel.groupsIn r hr ⟨0,rfl⟩
  have rd : Readable o.store r.base r.len := (am.inv.2.1.rw r new rfl).1
  rw [group];intro q hq a hit;obtain rfl := List.mem_singleton.mp hq
  have lo : r.base.toNat≤a.toNat := hit.1
  have hi : a.toNat<r.base.toNat+r.len := hit.2
  have off : a.toNat-r.base.toNat<r.len := by omega
  have eq : r.base+BitVec.ofNat 64 (a.toNat-r.base.toNat)=a := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_small (by have := a.isLt;omega)]
    omega
  have byte := bytes (a.toNat-r.base.toNat) off
  dsimp only [Region.range] at byte
  rw [eq] at byte
  have old := fresh r (List.mem_singleton_self _) a hit
  refine ⟨rd.sub lo (by change a.toNat+1≤r.base.toNat+r.len;omega),?_⟩
  apply Eq.trans (memLoad_congr (m':=dedicatedMetaMem v z) (b:=a) ?_) old.2
  intro i hi;have iz : i=0 := by dsimp only at hi;omega
  have mem := congrArg ProvableZdr.Llama2c.Call.mem dc
  subst i
  rw [mem] at byte
  simpa using byte

end ProvableZdr.Mallocng.Malloc.Public
