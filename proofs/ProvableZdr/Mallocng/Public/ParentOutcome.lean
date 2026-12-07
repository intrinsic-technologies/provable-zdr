import ProvableZdr.Mallocng.Public.ParentMetaReply

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot)
open AllocSlot hiding blk

structure ParentInvocation where
  c : HeapCall
  home : Nat
  d : Call
  H : HeapState
  sc : Nat
  n : Nat
  depth : Nat

def parentRunSpec (rank : Nat) : CallsSpec where
  Ctx := ParentInvocation
  pre x u m := u=x.d.args ∧ m=x.d.mem ∧ frameBound x.sc≤rank ∧ ParentInput x.c x.home x.d x.H x.sc x.n x.depth
  post x o rs := (∀ r∈rs, SiteReply x.c.E x.c.call.mem.current r) ∧ ∃ J, ParentOutput x.c x.home x.d x.H x.sc x.n x.depth o J

theorem parent_output_timers {c home d H sc n depth z J} (o : Output) (timers : TimersExpired o.store z)
    (result : ParentOutput c home d H sc n depth o J) :
    ParentOutput c home d H sc n depth {o with store:=z} J := by
  generalize eq : o.store=k at timers
  induction timers generalizing o with
  | refl => rwa [←eq]
  | @expire k last file opened state deadline time found target armed _ ih =>
    cases o with | mk vals tag store =>
      cases eq
      apply ih {values:=vals,store:=expiredKernel store file state deadline time,tag:=tag} _ rfl
      have mem := result.mem
      have caller := result.caller
      refine {result with mem:=?_,caller:=?_,upper:=fun {_ _} hk hn => result.upper hk hn,held:=?_}
      · exact ⟨mem.inv.expired,AllInjective.expired mem.inj,mem.errno.expired,mem.sys.expiredKernel time found target armed,
          mem.frame.expiredKernel time found target armed,mem.keep,mem.users,mem.allocs,mem.base,
          fun k hk => ⟨(mem.anchors k hk).1,readable_expired (mem.anchors k hk).2⟩,
          ⟨fun i => readable_expired (mem.saves.rd i),mem.saves.val⟩⟩
      · exact ⟨caller.savedClass,readable_expired caller.read,writable_expired caller.write,
          caller.stackRegions,caller.tlsRegions,caller.errnoRegions⟩
      · intro a hi hu;exact result.held a hi hu

/-- The recursive call's postcondition is stable for every permitted armed-timer transition. -/
theorem parent_run_expiry (rank) (x : ParentInvocation) (out : Output) (rs) :
    ExpiryKeeps (fun k => (parentRunSpec rank).post x {out with store:=k} rs) := by
  rintro k file opened state deadline time found target armed ⟨reps,J,result⟩
  exact ⟨reps,J,parent_output_timers {out with store:=k} (.expire time found target armed (.refl _)) result⟩

theorem parent_ancestor_locals {x d v H sc o J} (a : ParentActivation x d v H sc)
    (out : ParentOutput x.c sc ⟨x.args,nestedCallMem x.v x.m⟩ H (parentClass (unitsAt x.m sc))
      (16*unitsAt x.m sc+12) 1 o J) :
    ParentSpillsLive d x.m o.store x.v H (word v 5) := by
  have h := a.child
  have sp : word x.v 4=word v 4 := congrArg (Value.get 64) (a.kept 4 (by decide) (by decide))
  have top : word x.v 4=x.c.call.rsp-168 := by rw [sp,h.sp,h.input.rsp,BitVec.sub_sub];rfl
  have cls : word x.v 4+16=x.c.call.rsp-152 := by rw [top];bv_omega
  have cnt : word x.v 4+24=x.c.call.rsp-144 := by rw [top];bv_omega
  have pairRead := stack_within (i:=168) (n:=16) a.pre (by decide) (by decide)
  have clsRead := stack_within (i:=152) (n:=4) a.pre (by decide) (by decide)
  have cntRead := stack_within (i:=144) (n:=8) a.pre (by decide) (by decide)
  have save : SavedWords d o.store := by
    refine ⟨?_,?_⟩
    · intro i
      have access := stack_within (i:=80+8*i.val) (n:=8) a.pre (by omega) (by have := i.isLt;unfold stackScratch;omega)
      rw [inner_slot_addr h.input];exact out.caller.read.sub access.1 access.2
    · intro i
      apply Eq.trans _ (a.entry.saves.val i)
      rw [inner_slot_addr h.input];exact out.upper (by have := i.isLt;unfold entryOffset;omega) (by omega)
  have kept := recursiveCall_kept x.v x.m
  have beforeZero : memLoad (nestedCallMem x.v x.m) (word v 5) 128=0 := by
    have held := h.issued
    obtain ⟨A,hA,i,hi,eq,_⟩ := held
    obtain ⟨r,hr,_,part,lim⟩ := h.memory.inv.1.layout.slot_region (show AreaSlot H (word v 5) from ⟨A,hA,i,hi,eq⟩)
    have field := (show Within (word v 5,16) (word v 5,metaBytes) from ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩).trans part
    have site := sp ▸ h.site
    apply Eq.trans (kept.load_disj h.memory.inj (Nat.le_trans field.2 lim) ?_) h.nullLinks
    intro w hw
    have wi := (site.window.site hw).trans site.inside
    exact ⟨Nat.le_trans wi.2 site.rd.1,NumDisjoint.within field wi (site.regions r hr)⟩
  refine ⟨out.mem.inj,save,?_,top ▸ out.caller.read.sub pairRead.1 pairRead.2,?_,cls ▸ out.caller.read.sub clsRead.1 clsRead.2,
    cls ▸ out.caller.write.sub clsRead.1 clsRead.2,?_,cnt ▸ out.caller.read.sub cntRead.1 cntRead.2,?_,
    (out.held _ h.issued h.unused).2.2.trans beforeZero⟩
  · intro w hw i hi
    have member := h.memory.allocs ▸ hw
    exact (out.mem.users w member i hi).trans (h.memory.users w member i hi).symm
  · apply Eq.trans _ a.entry.pair
    rw [top];exact out.upper (by decide) (by decide)
  · rw [a.parent,BitVec.setWidth_ofNat_of_le (by decide : 32≤64)]
    apply Eq.trans _ a.entry.classWord
    rw [cls];exact out.upper (by decide) (by decide)
  · rw [a.count];apply Eq.trans _ a.entry.countWord
    rw [cnt];exact out.upper (by decide) (by decide)

theorem parent_public_post {x d v H sc o J zs} (a : ParentActivation x d v H sc)
    (out : ParentOutput x.c sc ⟨x.args,nestedCallMem x.v x.m⟩ H (parentClass (unitsAt x.m sc))
      (16*unitsAt x.m sc+12) 1 o J) (trace : ∀ r∈zs, SiteReply x.c.E x.c.call.mem.current r) :
    parentSpec.post x o zs := by
  have live := parent_ancestor_locals a out
  obtain ⟨issued,unlisted,_⟩ := out.held _ a.child.issued a.child.unused
  have reps (r) (hr : r∈x.rs++zs) := (List.mem_append.mp hr).elim (a.reps r) (trace r)
  refine ⟨out.returns,?_⟩
  rcases out.index with neg|selected
  · exact parent_failed_tail a.pre a.child a.nested a.kept a.entered out.returns out.df out.mem out.caller
      live issued unlisted out.init neg out.path reps
  · exact parent_selected_tail a.pre a.child a.nested a.parent a.count a.savedCount a.kept a.entered out.returns
      out.df out.mem out.caller live issued unlisted ((out.smaller sc a.entry.larger).trans a.child.empty)
      selected out.path out.vacancies reps

end ProvableZdr.Mallocng.Malloc.Public
