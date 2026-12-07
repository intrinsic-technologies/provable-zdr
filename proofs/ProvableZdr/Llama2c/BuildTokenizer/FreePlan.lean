import ProvableZdr.Llama2c.BuildTokenizer.FreeOwnership
import ProvableZdr.Llama2c.BuildTokenizer.FreeTail

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio
open Prelude.Execution.CallingConvention (mxcsrControlBits)

structure RegsAt (p : Plan) (v : Regs) : Prop where
  sp : word v 4=p.sp
  obj : word v 5=p.obj
  r12 : word v 12=word p.outer.args 12
  r13 : word v 13=word p.outer.args 13
  r14 : word v 14=word p.outer.args 14
  r15 : word v 15=word p.outer.args 15
  controls : savedControls v=savedControls p.outer.args
  df : v[22].get 1=0

theorem RegsAt.ofKept {p v w} (old : RegsAt p v) (k : RegistersKeptBut [0,3,7,19,20,21] v w) : RegsAt p w := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact (congrArg (fun z : Value => z.get 1) (k.get 22 (by decide) (by decide))).trans old.df
                  | exact (congrArg (Value.get 64) (k.get _ (by decide) (by decide))).trans old.sp
                  | exact (congrArg (Value.get 64) (k.get _ (by decide) (by decide))).trans old.obj
                  | exact (congrArg (Value.get 64) (k.get _ (by decide) (by decide))).trans old.r12
                  | exact (congrArg (Value.get 64) (k.get _ (by decide) (by decide))).trans old.r13
                  | exact (congrArg (Value.get 64) (k.get _ (by decide) (by decide))).trans old.r14
                  | exact (congrArg (Value.get 64) (k.get _ (by decide) (by decide))).trans old.r15
                  | exact (savedControls_of_eq (congrArg (Value.get 64) (k.get 53 (by decide) (by decide)))
                      (congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (k.get 39 (by decide) (by decide)))).trans old.controls

def Site.atIndex (a : Site) (i : Nat) := match a with | .piece => i<32000 | .vocab => i=32000 | .scores => i=32001

structure State (p : Plan) (i : Nat) (m : KernelData) (H : HeapState) : Prop where
  mem : MemoryAt p i m
  allocs : H.allocs=p.remaining i
  live : p.frame m H

private theorem readAt {m base len} (r : Readable m base len) (i n : Nat) (fit : i+n≤len) (nz : 0<n) :
    Readable m (base+BitVec.ofNat 64 i) n := by
  have adr := toNat_add_ofNat r.1 (by omega : i<len)
  exact r.sub (by omega) (by omega)

theorem State.site {p i v m H} (d : State p i m H) (r : RegsAt p v) {a : Site} (here : a.atIndex i)
    (index : a=.piece → word v 3=BitVec.ofNat 64 i) : a.reads v m ∧ a.ptr v m=p.address i := by
  cases a
  case piece =>
    change i<32000 at here
    have scaled : (BitVec.ofNat 64 i <<< 3)=BitVec.ofNat 64 (8*i) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3=BitVec.ofNat 64 8 by rfl,←BitVec.ofNat_mul,Nat.mul_comm]
    dsimp only [Site.reads,Site.ptr,Plan.address]
    rw [r.obj,d.mem.table,index rfl,scaled,ite_eq_left here]
    refine ⟨⟨d.mem.object.sub (by omega) (by omega),readAt (d.mem.vocab here) (8*i) 8 (by omega) (by decide)⟩,d.mem.cells i (Nat.le_refl _) here⟩
  case vocab =>
    change i=32000 at here; subst i
    dsimp only [Site.reads,Site.ptr,Plan.address]; rw [r.obj]
    exact ⟨d.mem.object.sub (by omega) (by omega),d.mem.table⟩
  case scores =>
    change i=32001 at here; subst i
    dsimp only [Site.reads,Site.ptr,Plan.address]; rw [r.obj]
    exact ⟨readAt d.mem.object 8 8 (by decide) (by decide),d.mem.score⟩

theorem State.guard {p i v m H} (d : State p i m H) (r : RegsAt p v) : Readable m (word v 5+24) 4 ∧ memLoad m (word v 5+24) 32=32000 :=
  r.obj ▸ And.intro (readAt d.mem.object 24 4 (by decide) (by decide)) d.mem.count

theorem State.tail {p v m H} (d : State p 32002 m H) (r : RegsAt p v) : TailRoom p.outer v m p.sorted := by
  have a : word v 4+8=p.bank := by rw [r.sp]; unfold Plan.sp Plan.bank; bv_omega
  have b : word v 4+16=p.bank+8 := by rw [r.sp]; unfold Plan.sp Plan.bank; bv_omega
  have c : word v 4+24=p.outer.rsp := by rw [r.sp]; unfold Plan.sp; bv_omega
  have ret : p.outer.rsp=p.bank+16 := by unfold Plan.bank; bv_omega
  exact ⟨r.obj ▸ readAt d.mem.object 16 8 (by decide) (by decide),r.obj ▸ d.mem.sorted,a ▸ d.mem.bank.sub (by omega) (by omega),
    b ▸ readAt d.mem.bank 8 8 (by decide) (by decide),a ▸ d.mem.bx,b ▸ d.mem.bp,c,ret ▸ d.mem.ret,r.r12,r.r13,r.r14,r.r15,r.controls⟩

abbrev Replies := List (KernelState × Decision)

/-- Allocation and mapping admissions are evaluated at the actual heap call.
    The free post itself provides the complete update to the ownership list. -/
structure HeapAt (p : Plan) (i : Nat) (H : HeapState) (c : Call) (hc : HeapCall) : Prop where
  call : hc.call=c
  heap : hc.H=H
  env : hc.E=p.env
  pre : HeapPre hc c.args c.mem freeScratch none
  obj : (p.obj,32)∈hc.keep
  bank : (p.bank,24)∈hc.keep
  live : ∀ o H', HeapPost hc o H' freeScratch none → H'.allocs=hc.H.allocs.filter (·.1 != word hc.call.args 7) →
    BytesKept hc.call.mem o.store H'.allocs → p.frame o.store H'

/-- The tail call's admission. The callee's scratch is `[outer.rsp-2176, outer.rsp)`,
    which holds the popped saves, so only the object stays in the keep list. -/
structure TailHeapAt (p : Plan) (H : HeapState) (c : Call) (hc : HeapCall) : Prop where
  call : hc.call=c
  heap : hc.H=H
  env : hc.E=p.env
  pre : HeapPre hc c.args c.mem freeScratch none
  obj : (p.obj,32)∈hc.keep
  live : ∀ o H', HeapPost hc o H' freeScratch none → H'.allocs=hc.H.allocs.filter (·.1 != word hc.call.args 7) →
    BytesKept hc.call.mem o.store H'.allocs → p.frame o.store H'

structure Ready (p : Plan) : Prop where
  current : p.outer.mem.current=some p.tid
  df : p.outer.args[22].get 1=0
  entry : EntryRoom p.outer
  initial : State p 0 (saves p.outer) p.initial
  allocations : Allocations p
  push : ∀ (a : Site) i v m H, a.atIndex i → State p i m H → RegsAt p v → Writable Img.image.code m (word v 4-8) 8 ∧ GuardApart p i m (word v 4-8)
  allocate : ∀ (a : Site) i v m H, a.atIndex i → State p i m H → RegsAt p v → (a=.piece → word v 3=BitVec.ofNat 64 i) →
    ∀ w, Passed a v w m → ∃ hc, HeapAt p i H (a.child v w m) hc
  finalCall : ∀ v m H, State p 32002 m H → RegsAt p v → ∀ w, TailArgs p.outer p.sorted w m → ∃ hc, TailHeapAt p H ⟨w,m⟩ hc

structure Returned (p : Plan) (o : CFG.Output Value KernelData Reg.count) (rs : Replies) : Prop where
  abi : p.outer.Returns o
  df : o.values[22].get 1=0
  history : ∀ r∈rs, replyRule r
  heap : ∃ H, HeapInv p.env o.store H ∧ HeapSys o.store ∧ H.allocs=p.remaining 32003 ∧ p.frame o.store H

noncomputable def spec : CallsSpec true where
  Ctx := Plan
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned

end ProvableZdr.Llama2c.BuildTokenizer.Free
