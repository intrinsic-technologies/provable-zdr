import ProvableZdr.Llama2c.Musl.Fn.ExitHistory
import ProvableZdr.Llama2c.Musl.Stdio.ExitClean

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Musl.Stdio

/-- Changing physical backing alone keeps all process, task and signal
    conditions checked by the kernel's staged exit_group. -/
theorem exitReadyFrame {m n : KernelData} {tid W} (h : LinuxUserProofs.VM.ExitReady m tid) (fr : KeptBytes m n W) :
    LinuxUserProofs.VM.ExitReady n tid := by
  obtain ⟨back,rfl⟩ := fr.eq
  obtain ⟨quiet,pos,t,p,ready,fresh⟩ := h
  exact ⟨quiet,pos,t,p,⟨ready.found,ready.group,ready.alone,ready.robust,ready.namespaceReady,ready.children,
    ready.modeled,ready.notifying,ready.zombies⟩,fresh⟩

def cleanContext (args : Regs) (m : KernelData) (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) (phase : InputPhase) :
    Musl.Stdio.Exit.CleanContext := ⟨⟨⟨args,m⟩,files⟩,s,H,phase⟩

abbrev cleanInv (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) (phase : InputPhase) : Invariant :=
  fun _ _ m => StdioInv s (FileHeap.owns H) files phase m ∧
    ∀ p, Musl.Stdio.Exit.Represented files p → Musl.Stdio.ExitFile.drained m p ∧ Musl.Stdio.ExitFile.consumed m p

/-- A shutdown callback whose returned history is exactly its incoming one. -/
def SilentHookTo {K : Knows} (L : Lifting image K) (tid : Tid) (c : ExitCall) (I J : Invariant)
    (name : Sym) (i cont : Nat) (body : Body KernelData) (clobber : List Nat) (n : Nat) : Prop :=
  ∀ prior w m, AtHook c (I prior) w m → ∀ args, args[4]=⟨64,word w 4-8⟩ →
    VM.RegistersKeptBut clobber w args → ∀ stack, ∃ t,
      Thread.enterFn image name args (push w m i) (.call "exit" cont (some ⟨64,pc i⟩)::stack)=some t ∧
      CallsSegment L tid record (fun acc u => acc=prior ∧ ∃ v k, u=ExitProof.exitAt cont body v k stack ∧ J prior v k) n prior t

theorem SilentHookTo.hook {K : Knows} {L : Lifting image K} {tid c I J name i cont body changes n}
    (h : SilentHookTo L tid c I J name i cont body changes n) : HookTo L tid c I J name i cont body changes n := by
  intro rs w m old a sp kept frames
  obtain ⟨t,ent,run⟩ := h rs w m old a sp kept frames
  refine ⟨t,ent,Calls.mapEnd run ?_⟩
  rintro a u ⟨rfl,v,k,rfl,next⟩
  exact ⟨[],v,k,by simp,rfl,by simpa using next⟩

/-- On the drained case B's __stdio_exit contract gives no replies, keeps
    the final stdio invariant and confines every write to its scratch slots.
    The hardware continuation reaches block 10 with the original status. -/
theorem cleanSilent {K : Knows} (L : Lifting image K) (tid : Tid) {c : ExitCall} {I : Invariant}
    (s : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) (phase : InputPhase)
    (localPre : ∀ rs w m, AtHook c (I rs) w m → ∀ args, args[4]=⟨64,word w 4-8⟩ → VM.RegistersKeptBut [0,4] w args →
      Musl.Stdio.Exit.CleanEntry (cleanContext args (push w m 19) s H files phase) ∧
        CallsTaskEntry m tid ∧ LinuxUserProofs.VM.ExitReady m tid) :
    SilentHookTo L tid c I (fun rs => AfterABI c (Ready tid (cleanInv s H files phase) rs))
      "__stdio_exit" 19 10 (Fn.exit.b10 place_exit) [0,4] 620 := by
  intro prior w m old a sp kept frames
  let x := cleanContext a (push w m 19) s H files phase
  obtain ⟨entry,task,ready⟩ := localPre prior w m old a sp kept
  have stack : x.caller.rsp=word w 4-8 := by change a[4].get 64=_; rw [sp]; rfl
  have ret : x.caller.ret=pc 19 := by unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ old.slot
  have pushFr : KeptBytes m x.caller.mem [(word w 4-8,8)] := KeptBytes.store ..
  have cur : CallsTaskEntry x.caller.mem tid := by obtain ⟨_,eq⟩ := pushFr.eq; rw [eq]; exact task.of_tasks rfl rfl
  let stk := Frame.call "exit" 10 (some ⟨64,pc 19⟩)::frames
  obtain ⟨t,ent,run⟩ := Musl.Stdio.Exit.cleanBudget 0 x a (push w m 19) (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,entry⟩ stk
  refine ⟨t,ent,?_⟩
  have game := run K L tid cur.current cur.alone _ record prior
  have current : CallsTaskEntry t.cursor.store tid := Thread.enterFn_store ent ▸ cur
  apply Calls.resumeOrStop (b:=0) game current
  · rintro o rs ⟨abi,rfl,inv,scratch⟩ currentOut
    let out := ExitProof.exitAt 10 (Fn.exit.b10 place_exit) o.values o.store frames
    have tag : Frame.accepts (some ⟨64,pc 19⟩) o.tag=true := by rw [abi.1,ret]; simp
    have back : Thread.ret image stk o=.next out := by
      rw [Thread.ret_call_of_accepts tag,Thread.enter_of_blocks func_exit (b:=10) (body:=Fn.exit.b10 place_exit) rfl]; rfl
    have restored : word o.values 4=word w 4 := by rw [abi.2.1,stack,BitVec.sub_add_cancel]
    have slot : Writable image.code o.store (word o.values 4-8) 8 := restored ▸ scratch.writable (pushFr.writable old.slot)
    have endFr : KeptBytes o.store (push o.values o.store 21) [(word o.values 4-8,8)] := KeptBytes.store ..
    have good := exitReadyFrame (exitReadyFrame (exitReadyFrame ready pushFr) scratch) endFr
    have atSite : CallsTaskEntry (push o.values o.store 21) tid := by
      obtain ⟨_,eq⟩ := endFr.eq; rw [eq]; exact currentOut.of_tasks rfl rfl
    have status : word o.values 3=c.code.setWidth 64 := by
      rw [abi.2.2.1]; change a[3].get 64=_
      rw [kept.get 3 (by decide) (by decide),old.status]; rfl
    have windows : ∀ p, Musl.Stdio.Exit.Represented files p → Musl.Stdio.ExitFile.drained o.store p ∧ Musl.Stdio.ExitFile.consumed o.store p :=
      fun _ hp => entry.drained.fields hp scratch
    have end_ : AfterABI c (Ready tid (cleanInv s H files phase) prior) o.values o.store := ⟨⟨⟨inv,windows⟩,atSite,good⟩,status,slot⟩
    have unarmed : NoArmedTimer o.store := by
      obtain ⟨_,eq⟩ := scratch.eq
      apply entry.unarmed.of_openFiles
      rw [eq]
    refine ⟨out,back,?_⟩
    simp only [callsObserved,List.flatMap_nil,List.append_nil]
    let End := fun (acc : Replies) (u : Thread KernelData) =>
      acc=prior ∧ ∃ v n, u=ExitProof.exitAt 10 (Fn.exit.b10 place_exit) v n frames ∧
        AfterABI c (Ready tid (cleanInv s H files phase) prior) v n
    have final_ : End prior out := ⟨rfl,o.values,o.store,rfl,end_⟩
    refine ⟨fun _ acc u => NoArmedTimer u.cursor.store ∧ End acc u,fun _ _ _ h => .inl h.2,?_,unarmed,final_⟩
    intro _ _ _ _ f opened st d _ h hf ht hs
    exact False.elim (h.1 f opened st d hf ht hs)
  · intro _ _ _ impossible; exact impossible.elim
  · intro _ _ _ impossible; exact impossible.elim

end ProvableZdr.Llama2c.Exit.History
