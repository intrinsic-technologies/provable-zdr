import ProvableZdr.Llama2c.Musl.Fn.ExitHistory

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img

/-- A bounded syscall-free callee supplies a hook once its ordinary ABI
    postcondition establishes the next stage. The segment consumes the real
    guarded hardware return frame and appends no raw replies. -/
theorem pureHook {K : Knows} (L : Lifting image K) (tid : Tid) {c : ExitCall} {I J : Invariant}
    {name : Sym} {i cont : Nat} {body : Body KernelData} {clobber : List Nat} {n : Nat}
    {S : FnSpec KernelData} {B : S.Ctx → Nat} (exec : SatisfiesWithin image name S B)
    (dest : (Fn.exit.ir place_exit).blocks cont=some body)
    (localPre : ∀ prior w m, AtHook c (I prior) w m → ∀ a, a[4]=⟨64,w[4].get 64-8⟩ →
      VM.RegistersKeptBut clobber w a → ∃ x, S.pre x a (push w m i) ∧ B x≤n ∧ NoArmedTimer (push w m i) ∧
        ∀ o, S.post x o → Frame.accepts (some ⟨64,pc i⟩) o.tag=true ∧ AtHook c (J prior) o.values o.store) :
    Hook L tid c I J name i cont body clobber (n+1) := by
  intro prior w m live a sp saved stack
  obtain ⟨x,pre,limit,unarmed,post⟩ := localPre prior w m live a sp saved
  let frames := Frame.call "exit" cont (some ⟨64,pc i⟩)::stack
  obtain ⟨o,h,t,k,u,entry,cost,path,ret⟩ := exec.under pre frames
  obtain ⟨tag,after_⟩ := post o h
  let out := ExitProof.exitAt cont body o.values o.store stack
  have next : u.step image=.next out := by
    rw [ret,Thread.ret_call_of_accepts tag,Thread.enter_of_blocks func_exit dest]; rfl
  have full := path.trans (.succ next (.zero out))
  refine ⟨t,entry,?_⟩
  have tmem : t.cursor.store=push w m i := Thread.enterFn_store entry
  have nt : NoArmedTimer out.cursor.store := by
    unfold NoArmedTimer
    rw [stepsN_store full,tmem]
    exact unarmed
  let End := fun a u => ∃ rs w' m', a=prior++rs ∧ u=ExitProof.exitAt cont body w' m' stack ∧ AtHook c (J (prior++rs)) w' m'
  have end_ : End prior out := ⟨[],o.values,o.store,by simp,rfl,by simpa using after_⟩
  have halt : CallsSegment L tid record End 0 prior out := by
    refine ⟨fun _ a u => NoArmedTimer u.cursor.store ∧ End a u,fun _ _ _ h => .inl h.2,?_,nt,end_⟩
    intro _ _ _ _ file opened st deadline _ h hf ht hs
    exact False.elim (h.1 file opened st deadline hf ht hs)
  exact (CallsInvariant.steps (fun loc => loc.enterFn entry) full halt).mono (by omega)

end ProvableZdr.Llama2c.Exit.History
