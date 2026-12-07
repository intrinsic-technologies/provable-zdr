import ProvableZdr.Llama2c.RunState.Machine.Return
import ProvableZdr.Llama2c.RunState.Machine.Timers
import ProvableZdr.Llama2c.RunState.Constructor.Normal
import ProvableZdr.Llama2c.RunState.Constructor.Walk

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open LinuxUserProofs.VM Mallocng Img.Fn.malloc_run_state

abbrev Entry (p : Constructor.Caller) :=
  Constructor.Entry p (Free.ReturnTimers (saved p.call) p.tid)

/-- A run-state failure has completed the sixteen field calls and is exiting one. -/
def Stopped (p : Constructor.Caller) (tid : Tid) (u : Thread KernelData) (rs : Replies) :=
  ExitThread Img.image tid (fun _ status => status = 1) u ∧
  ∃ (g : Grants), ∃ v m H w x tail, Constructor.Reached p 17 v m H g ∧
    g.map Grant.field = Field.all ∧ ¬ Checked (pointers g) ∧ Diagnostic.Message w (Guard.finalStore v m) x ∧
    rs = observations g ++ tail

/-- The pipe writer and shutdown supply this continuation from the precise
    fwrite invocation reached on a failed checked pointer. -/
def MessagePath (p : Constructor.Caller) (n : Nat) : Prop :=
  ∀ v m H g, Constructor.At p 17 v m H g → Constructor.Reached p 17 v m H g →
    ∀ w, word w 4 = word v 4 → w[22] = v[22] → savedControls w = savedControls v →
    ¬ Checked (pointers g) →
    Readable (Guard.finalStore v m) 0x416fc0 8 ∧
    Writable Img.code (Guard.finalStore v m) (word w 4 - 8) 8 ∧
    (CallsTaskEntry (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af) p.tid →
    ∀ x, Diagnostic.Message w (Guard.finalStore v m) x → ∀ stack,
      ∃ t, Thread.enterFn Img.image "fwrite" x (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af)
          (Diagnostic.frames 23 0x4017af stack) = some t ∧
        ∀ K (L : Lifting Img.image K) (α : Type) (obs : KernelState → Decision → List α) acc,
          CallsSegment L p.tid obs (fun a u => ExitThread Img.image p.tid (fun _ status => status = 1) u ∧
            ∃ rs, a = acc ++ callsObserved obs rs) n acc t)

def spec (messageCost : Nat) : CallsSpec true where
  Ctx := Constructor.Caller
  pre p v m := p.call.Holds v m ∧ Entry p ∧ Constructor.SiteRoom p ∧ MessagePath p messageCost
  post p := Returned (Constructor.plan p)
  exit := Stopped

noncomputable def finishCost (messageCost : Nat) : Nat := 44 + max 8 (5 + messageCost)

theorem finish {K : Knows} {L : Lifting Img.image K} {p : Constructor.Caller}
    {stack : Frames} {α : Type} {obs : KernelState → Decision → List α} {base : List α}
    {v m H g cost} (entry : Entry p) (message : MessagePath p cost)
    (at_ : Constructor.At p 17 v m H g) (seen : Constructor.Reached p 17 v m H g)
    (order : g.map Grant.field = Field.all) (safe : SafeLog (observations g))
    (active : CallsTaskEntry m p.tid) :
    CallsSegment L p.tid obs (CallsEnd (K := K) Img.image (spec cost) p stack p.tid obs base)
      (finishCost cost) (base ++ callsObserved obs (observations g)) (block 17 (b17 π) v m stack) := by
  have snap := at_.snapshot entry
  obtain ⟨w,sp,df,control,ok | bad⟩ := Guard.decideGuard snap stack
  · obtain ⟨checked,k,bound,path⟩ := ok
    have final_ := at_.finalMemory entry
    have slots := Guard.installed (at_.objectRead entry) snap.room at_.here.window.injective
      snap.last (Constructor.object_slots at_.obj at_.cells)
    rw [at_.obj] at slots
    have initial : (saved p.call).current = some p.tid := by
      obtain ⟨_,eq⟩ := (StackWords.save_kept p.call (savedWords p.call) p.call.mem).eq
      unfold saved
      rw [eq]
      exact entry.task
    have tail := returning (p := Constructor.plan p) (frames := stack) (L := L)
      (obs := obs) (acc := base ++ callsObserved obs (observations g))
      (at_.footer entry sp control) (df ▸ at_.df) safe
      (timersOnPath final_.kernel initial entry.quiet) order final_.here.inv final_.here.sys
      seen.allocations slots checked
      (fun _ _ mem => ⟨v,m,H,g,seen,rfl,mem,mem ▸ final_,mem ▸ final_.incoming entry,order,mem ▸ slots⟩)
      (Q := CallsEnd (K := K) Img.image (spec cost) p stack p.tid obs base)
      (fun _ _ returned post => CallsEnd.of_returnThread returned post rfl)
    apply (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 17 _ lookup rfl) path tail).mono
    unfold finishCost
    omega
  · obtain ⟨failed,k,bound,path⟩ := bad
    obtain ⟨rd,wr,writer⟩ := message _ _ _ _ at_ seen w sp df control failed
    obtain ⟨x,call,args⟩ := Diagnostic.fwrite w (Guard.finalStore v m) stack rd wr
    have atStore : CallsTaskEntry (Guard.finalStore v m) p.tid := by
      obtain ⟨_,eq⟩ := memStore_kernel_eq m (word v 3+120) (word v 0)
      unfold Guard.finalStore
      rw [eq]
      exact active.of_tasks rfl rfl
    have atWriter : CallsTaskEntry (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af) p.tid := by
      obtain ⟨_,eq⟩ := memStore_kernel_eq (Guard.finalStore v m) (word w 4-8) (0x4017af : BitVec 64)
      unfold Diagnostic.pushed
      rw [eq]
      exact atStore.of_tasks rfl rfl
    obtain ⟨u,enter,game⟩ := writer atWriter x args stack
    rw [enter] at call
    have push : StepsN Img.image 5 (block 22 (b22 π) w (Guard.finalStore v m) stack) u :=
      StepsN.of_blockStep (F := ir π) lookup call
    apply (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 17 _ lookup rfl) path
      (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 22 _ lookup rfl) push
        (Calls.mapEnd (game K L α obs (base ++ callsObserved obs (observations g))) ?_))).mono
    · unfold finishCost
      omega
    · rintro log last ⟨one,tail,observed⟩
      apply Or.inl
      apply Or.inr
      refine ⟨.inl (one.imp (fun _ _ _ => trivial)),observations g ++ tail,?_,?_⟩
      · exact ⟨one,g,v,m,H,w,x,tail,seen,order,failed,args,rfl⟩
      · simpa only [callsObserved,List.flatMap_append,List.append_assoc] using observed

end ProvableZdr.Llama2c.RunState.Machine
