import ProvableZdr.Llama2c.BuildTokenizer.FreeCall
import ProvableZdr.Llama2c.Main.LegPlans.Chain

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.free_tokenizer Mallocng
open Prelude.Execution.CallingConvention (mxcsrControlBits)

noncomputable def finalCost := 5+heapCost
noncomputable def tablesCost := callCost (callCost finalCost)
noncomputable def iterationCost := heapCost+7
noncomputable def cost := 10+(tablesCost+32000*iterationCost)

section
variable {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} {s : Frames}
    {obs : KernelState → Decision → List α} {base : List α}

theorem walkTail {v m H rs} (ready : Ready p) (d : State p 32002 m H) (r : RegsAt p v) (cur : CallsTaskEntry m p.tid) (log : Safe rs)
    (df : v[22].get 1=0) :
    Walk L p s obs base finalCost rs 6 b6 v m := by
  apply tailGame obs _ _ s (d.tail r) df cur
  intro w args
  obtain ⟨hc,a⟩ := ready.finalCall v m H d r w args
  have ptr : word w 7=p.address 32002 := args.ptr
  refine ⟨hc,a.call,a.prepared d ready ptr,?_⟩
  intro o tail u ret post abi
  obtain ⟨trace,H',hp,allocs,keep⟩ := post
  have out : Returned p o (rs++tail) := ⟨abi,hp.df,safeAppend log trace.allowed,H',a.env ▸ hp.inv,hp.sys,
    a.advance d ptr hp allocs,a.live o H' hp allocs keep⟩
  exact CallsEnd.of_returnThread ret out (by simp only [callsObserved,List.flatMap_append,List.append_assoc])

theorem walkTables {v m H rs} (ready : Ready p) (d : State p 32000 m H) (r : RegsAt p v) (cur : CallsTaskEntry m p.tid) (log : Safe rs) :
    Walk L p s obs base tablesCost rs 4 b4 v m := by
  apply callGame ready .vocab rfl (by decide) r d (by intro h; contradiction) cur log
  intro o H' tail reg data _ task logged _
  apply callGame ready .scores rfl (by decide) reg data (by intro h; contradiction) task logged
  intro z H'' replies reg' data' _ task' logged' df
  exact walkTail ready data' reg' task' logged' df

/-- Each iteration frees exactly the piece loaded at the current index.
    The branch re-reads the count after the allocator returns. -/
theorem walkPieces (ready : Ready p) (left : Nat) {i v m H rs} (d : State p i m H) (r : RegsAt p v)
    (idx : word v 3=BitVec.ofNat 64 i) (more : i<32000) (bound : i+left=32000) (cur : CallsTaskEntry m p.tid) (log : Safe rs) :
    Walk L p s obs base (tablesCost+left*iterationCost) rs 2 b2 v m := by
  induction left generalizing i v m H rs with
  | zero => omega
  | succ k ih =>
    apply (callGame (L:=L) (s:=s) (obs:=obs) (base:=base) (n:=2+(tablesCost+k*iterationCost)) ready .piece more
      (by omega) r d (fun _ => idx) cur log ?_).mono (by unfold callCost iterationCost; rw [Nat.succ_mul]; omega)
    intro o H' tail reg data nextIndex task logged _
    obtain ⟨rd,count⟩ := data.guard reg
    obtain ⟨w,branch,held⟩ := again (v:=o.values) s rd count (nextIndex rfl) (by omega)
    have st := StepsN.of_blockStep (F:=ir Img.place_free_tokenizer) lookup branch
    have regs := reg.ofKept (fun j hj => held j (by intro e; apply hj; simp_all))
    have index : word w 3=BitVec.ofNat 64 (i+1) := (congrArg (Value.get 64) (held.get 3 (by decide) (by decide))).trans (nextIndex rfl)
    have loc (l : ExpiryLocalImage Img.image) := l "free_tokenizer" _ 3 _ lookup rfl
    by_cases another : i+1<32000
    · rw [ite_eq_left another] at st
      exact CallsInvariant.steps loc st (ih data regs index another (by omega) task logged)
    · have final : i+1=32000 := by omega
      rw [ite_eq_right another] at st
      exact CallsInvariant.steps loc st ((walkTables ready (final ▸ data) regs task logged).mono (by omega))

end

/-- The prologue sets RSP and RBP and preserves R12–R15, FSBASE, MXCSR
control bits and DF for the first call in the piece loop. -/
theorem RegsAt.ofEntry {p : Plan} {w : Regs} (df : p.outer.args[22].get 1=0)
    (sp : word w 4=p.sp) (obj : word w 5=p.obj)
    (kept : RegistersKeptBut [0,3,4,5,19,20,21] p.outer.args w) : RegsAt p w := by
  refine ⟨sp,obj,?_,?_,?_,?_,savedControls_of_eq ?_ ?_,?_⟩
  all_goals first | exact (congrArg (fun z : Value => z.get 1) (kept.get 22 (by decide) (by decide))).trans df
                  | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                  | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (kept.get 39 (by decide) (by decide))

/-- The frozen vocabulary traverses all 32,000 pieces, then
    vocab, scores and the sorted index. The last free uses main's return word. -/
theorem budget (limit : Nat) : CallsBudgetAt Img.image "free_tokenizer" spec limit cost := by
  intro p v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := pre
  let c := p.outer
  refine ⟨block 0 b0 c.args c.mem s,by rw [Thread.enterFn_of_func lookup]; rfl,?_⟩
  intro K L tid current alone α obs base
  obtain rfl := Option.some.inj (current.symm.trans ready.current)
  have task : CallsTaskEntry c.mem p.tid := ⟨current,alone⟩
  obtain ⟨w,⟨n,bound,path⟩,zero,obj,sp,kept⟩ := enter c s ready.entry
  have regs : RegsAt p w := .ofEntry ready.df sp obj kept
  obtain ⟨_,eq⟩ := (savedFrame c).eq
  have cur : CallsTaskEntry (saves c) p.tid := by rw [eq]; exact task.of_tasks rfl rfl
  have run := walkPieces (L:=L) (s:=s) (obs:=obs) (base:=base) (rs:=[]) ready 32000 ready.initial regs zero (by decide) rfl cur (by simp [Safe])
  have full := (CallsInvariant.steps (fun loc => loc "free_tokenizer" _ 0 _ lookup rfl) path run).mono (Nat.add_le_add_right bound _)
  simpa only [cost,Walk,callsObserved,List.flatMap_nil,List.append_nil] using full

theorem contract : SatisfiesCalls Img.image "free_tokenizer" spec := fun limit => ⟨cost,budget limit⟩

end ProvableZdr.Llama2c.BuildTokenizer.Free
