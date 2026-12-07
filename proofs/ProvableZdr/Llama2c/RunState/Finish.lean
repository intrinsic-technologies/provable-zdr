import ProvableZdr.Llama2c.RunState.Plan

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Img.Fn.malloc_run_state

abbrev Walk {K : Knows} (L : Lifting Img.image K) (p : Plan) (s : Frames) {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (n : Nat) (g : Grants)
    (i : Nat) (b : Body KernelData) (v : Regs) (m : KernelData) :=
  CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) n
    (base++callsObserved obs (observations g)) (block i b v m s)

noncomputable def finishCost := 44+max 8 (5+(189+(Diagnostic.exitCost+1)))

theorem safeAppend {a b : Replies} (x : SafeLog a) (y : SafeLog b) : SafeLog (a++b) := by
  intro r hr; exact (List.mem_append.mp hr).elim (x r) (y r)

/-- Consume the final store, every null test, and the selected ABI return
    or stderr/exit path. The failure history includes all sixteen call lists. -/
theorem finish {K : Knows} {L : Lifting Img.image K} {p : Plan} {s : Frames} {α : Type}
    {obs : KernelState → Decision → List α} {base : List α} {v m H g}
    (last : FinalAt p v m H g) (complete : g.map Grant.field=Field.all)
    (safe : SafeLog (observations g)) (allocs : H.allocs=allocated p.initial.allocs g)
    (active : CallsTaskEntry m p.tid) : Walk L p s obs base finishCost g 17 (b17 π) v m := by
  obtain ⟨w,sp,df,ctrl,good|bad⟩ := Guard.decideGuard last.snapshot s
  · obtain ⟨checked,k,bound,path⟩ := good
    obtain ⟨o,ret,abi,store,flags⟩ := epilogue (last.footer w sp ctrl)
    have slots := Guard.installed last.read last.snapshot.room last.injective last.snapshot.last last.slots
    rw [last.state] at slots
    have post : Returned p o (observations g) := by
      refine ⟨abi,?_,safe,store ▸ last.quiet,last.frame o abi store,g,H,complete,rfl,?_,?_,allocs,?_,checked⟩
      · rw [flags,df]; exact last.df
      · rw [store]; exact last.heap
      · rw [store]; exact last.kernel
      · rw [store]; exact slots
    let Q := CallsEnd (K:=K) Img.image spec p s p.tid obs base
    have tail : CallsSegment L p.tid obs Q 8 (base++callsObserved obs (observations g)) (block 21 (b21 π) w (Guard.finalStore v m) s) :=
      CallReturn.segment ret rfl s last.quiet (fun loc => loc "malloc_run_state" _ 21 _ lookup rfl)
        (fun _ returned => CallsEnd.of_returnThread returned post rfl)
    exact (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 17 _ lookup rfl) path tail).mono (by unfold finishCost; omega)
  · obtain ⟨failed,k,bound,path⟩ := bad
    obtain ⟨room,allowed⟩ := last.diagnostic w sp df ctrl failed
    have cur : CallsTaskEntry (Guard.finalStore v m) p.tid := by
      obtain ⟨_,eq⟩ := memStore_kernel_eq m (word v 3+120) (word v 0)
      unfold Guard.finalStore; rw [eq]; exact active.of_tasks rfl rfl
    have diagnostic := Diagnostic.game (L:=L) obs (base++callsObserved obs (observations g))
      w (Guard.finalStore v m) s p.session room cur
    apply (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 17 _ lookup rfl) path (Calls.mapEnd diagnostic ?_)).mono
    · unfold finishCost; omega
    · rintro a t ⟨tail,reported,events,stopped⟩
      apply Or.inl; apply Or.inr
      refine ⟨.inl (stopped.imp (fun _ _ _ => trivial)),observations g++tail,?_,?_⟩
      · exact ⟨stopped,safeAppend safe (allowed tail reported),g,w,Guard.finalStore v m,tail,complete,failed,reported,rfl⟩
      · simpa only [callsObserved,List.flatMap_append,List.append_assoc] using events

end ProvableZdr.Llama2c.RunState
