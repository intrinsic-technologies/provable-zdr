import ProvableZdr.Llama2c.RunState.Constructor.Memory

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes savedControls)
open Mallocng Llama2c.Calls Musl.Stdio

def Caller.child (p : Caller) (H : HeapState) (f : Field) (v w : Regs) (m : KernelData) : HeapCall :=
  ⟨f.child v w m,p.env,H,p.tp,p.keeps⟩

def payload (w : Regs) := some ((word w 7).toNat*(word w 6).toNat)

/-- The actual admitted prefix, including each concrete product charge and its chronological syscall replies. -/
inductive Reached (p : Caller) : Nat → Regs → KernelData → HeapState → Grants → Prop where
  | start {v} : Started p.call v → Reached p 1 v (saved p.call) p.initial []
  | returned {v w m H g} (f : Field) (old : Reached p f.label v m H g)
      (site : At p f.label v m H g) (args : f.Args v w)
      (admitted : Field.allocSpec.pre (p.child H f v w m) w (f.pushed v m))
      (o : Out) (rs : Replies) (H' : HeapState)
      (trace : HeapTrace (f.pushed v m).current replyRule rs)
      (post : HeapPost (p.child H f v w m) o H' callocScratch (payload w))
      (kept : BytesKept (f.pushed v m) o.store H.allocs)
      (allocs : H'.allocs=if word o.values 0=0 then H.allocs else (word o.values 0,f.bytes)::H.allocs)
      (access : word o.values 0≠0 → Readable o.store (word o.values 0) f.bytes ∧ Writable p.env.code o.store (word o.values 0) f.bytes) :
      Reached p (f.label+1) o.values o.store H' (g++[⟨f,word o.values 0,rs⟩])

theorem Reached.allocations {p k v m H g} (seen : Reached p k v m H g) :
    H.allocs=allocated p.initial.allocs g := by
  induction seen with
  | start => rfl
  | returned _ _ _ _ _ _ _ _ _ _ _ allocs _ ih =>
    rw [allocs,ih]
    simp [allocated,List.foldl_append]

/-- R35 room at malloc_run_state site k. The pending request is the site's full calloc product. -/
def SiteRoom (p : Caller) : Prop := ∀ (f : Field) v m H g, Reached p f.label v m H g →
  DataRoom (f.pushed v m) H (Budget.need f.bytes)

def plan (p : Caller) : Plan where
  outer := p.call
  env := p.env
  initial := p.initial
  tid := p.tid
  session := p.session
  holds k v m H g := At p k v m H g ∧ Reached p k v m H g
  frame o rs := ∃ v m H g, Reached p 17 v m H g ∧ rs=observations g ∧
    o.store=Guard.finalStore v m ∧ MemoryAt p H o.store ∧ BytesKept p.call.mem o.store (p.fixed++p.initial.allocs) ∧
    g.map Grant.field=Field.all ∧ Installed o.store (word p.call.args 7) (pointers g)

private theorem fixed_kept {timers : Prop} {p c m} (h : Entry p timers) (bytes : BytesKept c m p.keeps) :
    BytesKept c m p.retained := by
  apply ByteFrame.keptCover bytes
  · intro a member
    have := (h.here.keepMapped a member).1
    omega
  · intro x member
    rcases List.mem_cons.mp member with rfl|rest
    · refine ⟨frameRange p.call,List.mem_cons_self,?_⟩
      change (p.call.rsp-120).toNat≤(p.call.rsp-48).toNat ∧ (p.call.rsp-48).toNat+56≤(p.call.rsp-120).toNat+128
      rw [h.layout.base48,h.layout.base120];have := h.layout.deep;omega
    · exact ⟨x,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest),ByteFrame.withinSelf _⟩

theorem MemoryAt.called {timers : Prop} {p H m H' v w} (h : Entry p timers) (f : Field) (o : Out)
    (s : MemoryAt p H (f.pushed v m)) (post : HeapPost (p.child H f v w m) o H' callocScratch (payload w))
    (kept : BytesKept (f.pushed v m) o.store H.allocs)
    (allocs : H'.allocs=if word o.values 0=0 then H.allocs else (word o.values 0,f.bytes)::H.allocs) :
    MemoryAt p H' o.store := by
  obtain ⟨q,n,old⟩ := s.live
  have live : ∃ q n, (q,n)∈H'.allocs := by
    refine ⟨q,n,?_⟩
    rw [allocs];split
    · exact old
    · exact List.mem_cons_of_mem _ old
  have region : FileHeap.Foreign p.env (word p.call.args 7) 128 := by
    obtain ⟨region,member,lo,hi⟩ := h.stack
    have within_ := h.layout.pieceWithin (r:=objectRange p.call) (Or.inr (ByteFrame.withinSelf _))
    exact ⟨region,member,Nat.le_trans lo within_.1,Nat.le_trans within_.2 hi⟩
  have write : Writable p.env.code (f.pushed v m) (word p.call.args 7) 128 := h.code ▸ s.object
  have result := FileHeap.foreignWritable s.here.inv post region write h.codeForeign
  change Writable p.env.code o.store (word p.call.args 7) 128 at result
  rw [h.code] at result
  exact ⟨heapAfter (c:=p.child H f v w m) s.here post h.code h.codeForeign h.stack h.tls h.errno live,
    result,live,ByteFrame.keptTrans s.retained (fixed_kept h post.keep),
    s.kernel.returned post,
    s.permissions.trans (MapWeights.Permissions.heap s.here.inv post),fun a ha => by
      rw [allocs];split
      · exact s.initialOwned a ha
      · exact List.mem_cons_of_mem _ (s.initialOwned a ha),
    ByteFrame.keptTrans s.initialBytes (ByteFrame.keptMono kept s.initialOwned)⟩

theorem allocation {timers : Prop} {p} (h : Entry p timers) (room : SiteRoom p) (f : Field) (v m H g)
    (s : (plan p).holds f.label v m H g) : AllocationAt (plan p) f v m H g := by
  obtain ⟨a,reached⟩ := s
  obtain ⟨wr,rd⟩ := a.cellAccess h
  have r := a.room h a.sp a.obj
  have pieces := writes_piece h.layout a.sp a.obj f
  have pushed := a.stores h (f.pushFrame v m) pieces
  refine ⟨r,site_input a.sp a.obj h.layout.toGeometry wr rd a.here.window.injective (a.config h) a.regs a.cells,?_⟩
  intro w args
  have fs : word v 53=p.tp := (congrArg Prod.fst a.controls).trans h.fs
  have top : 8≤p.above := by have := h.layout.objectEnd;have := h.layout.above;omega
  have pre : Field.allocSpec.pre (p.child H f v w m) w (f.pushed v m) :=
    Field.callocPre args r a.here (fun x hx => h.layout.pieceWithin (pieces x hx)) a.live a.sp
      (Nat.le_refl _) top h.code fs a.df h.aligned h.errnoOut (room f v m H g reached) h.keepScratch
  refine ⟨p.tp,p.keeps,pre,?_⟩
  intro o rs H' trace post kept allocs access
  refine ⟨?_,Reached.returned f reached a args pre o rs H' trace post kept allocs access⟩
  have ret := post.returns
  have sp' : word o.values 4=word v 4 := by
    have rsp : word o.values 4=word w 4+8 := ret.2.1
    rw [rsp,args.sp];bv_omega
  have obj' : word o.values 3=word w 3 := ret.2.2.1
  have controls : savedControls o.values=savedControls w := ret.2.2.2.2.2.2.2.2
  have bytes := pushed_cells (f:=f) h.layout.toGeometry a.sp a.obj wr a.here.window.injective a.regs a.cells
  refine ⟨pushed.called h f o post kept allocs,sp'.trans a.sp,(obj'.trans args.obj).trans a.obj,post.df,
    (controls.trans args.controls).trans a.controls,step_regs args ret a.order a.regs rs,
    step_cells _ _ (kept_cells bytes post.keep),?_⟩
  simp only [List.map_append,List.map_cons,List.map_nil,a.order,Nat.add_one_sub_one]
  exact (order_next f).symm

end ProvableZdr.Llama2c.RunState.Constructor
