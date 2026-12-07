import ProvableZdr.Llama2c.Musl.Fn.Exit
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Exit.Raw
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img


/-- The actual terminal instruction exposes the full exit_group argument. -/
structure Site (code : BitVec 32) (u : Thread KernelData) : Prop where
  name : u.fn="_Exit"
  argument : ∀ args m resume, u.step image=.kernel args m resume →
    (callArguments args).arg1=code.signExtend 64

private abbrev block (i : Nat) (body : Body KernelData) (v : Regs) (m : KernelData)
    (stack : List (Frame KernelData)) : Thread KernelData := ⟨"_Exit",i,0,⟨v,body,m⟩,stack⟩

private noncomputable abbrev exitFn := UnderscoreExit.Generated.Fn._Exit.fn
private theorem entry : image.entry "_Exit"=some ⟨exitFn,place__Exit⟩ :=
  Image.ofList_entry namesNodup (i:=114) rfl

private theorem sys : SysCall image "_Exit" (exitFn.ir place__Exit) 1 2 := by
  refine ⟨Image.func_of_entry entry,⟨rfl,_,rfl,rfl⟩,_,Image.blockAddr_of_entry entry 1,?_⟩
  rw [Image.blockAddr_of_entry entry 2]
  rfl

private theorem syscallStep (w : Regs) (k : KernelData) (frames : List (Frame KernelData)) :
    ∃ regs, (block 1 (UnderscoreExit.Generated.Fn._Exit.b1 place__Exit) w k frames).step image =
      .kernel regs k (.block "_Exit" 1 2 frames) ∧ callNumber regs = callNumber w ∧
      (callArguments regs).arg1 = (callArguments w).arg1 := by
  refine ⟨?_, ?step, ?_, ?_⟩
  case step =>
    rw [Thread.step_last (Image.func_of_entry entry) (by change ¬1<1; decide)]
    change Thread.transfer image _ _ _ ((UnderscoreExit.Generated.Fn._Exit.b1 place__Exit).eval _ w k) = _
    rw [UnderscoreExit.Generated.Fn._Exit.b1_eval]
    rfl
  · rfl
  · rfl

/-- The linked syscall block and its registers survive timer-store replacement. -/
def AtSyscall (status : BitVec 32) (u : Thread KernelData) : Prop :=
  ∃ w frames, u = block 1 (UnderscoreExit.Generated.Fn._Exit.b1 place__Exit) w u.cursor.store frames ∧
    callNumber w = Syscalls.ExitGroup.number ∧ (callArguments w).arg1 = status.signExtend 64

theorem AtSyscall.withStore {status u} (h : AtSyscall status u) (k : KernelData) :
    AtSyscall status (u.withStore k) := by
  obtain ⟨w, frames, eq, num, arg⟩ := h
  exact ⟨w, frames, congrArg (fun t : Thread KernelData => t.withStore k) eq, num, arg⟩

theorem AtSyscall.pc {status u} (h : AtSyscall status u) : Thread.pc image u = some 0x40cb28 := by
  obtain ⟨w, frames, eq, _⟩ := h
  rw [eq]
  change ((image.entry "_Exit").map _) = _
  rw [entry]
  rfl

theorem AtSyscall.endpoint {status u tid} (h : AtSyscall status u) (ready : ExitReady u.cursor.store tid) :
    Site status u ∧ ExitThread image tid (fun _ _ => True) u := by
  obtain ⟨w, frames, eq, number, arg⟩ := h
  obtain ⟨regs, hstep, nr, raw⟩ := syscallStep w u.cursor.store frames
  have actual : u.step image = .kernel regs u.cursor.store (.block "_Exit" 1 2 frames) := by
    conv => lhs; rw [eq]
    exact hstep
  refine ⟨⟨congrArg Thread.fn eq, ?_⟩, regs, _, "_Exit", _, 1, 2, frames, actual, sys,
    by decide +kernel, nr.trans number, ready, trivial⟩
  intro regs m r hs
  rw [actual] at hs
  cases hs
  exact raw.trans arg

private theorem timers {m k : KernelData} {tid task} (found : m.task? tid=some task)
    (exp : VM.TimersExpired m k) : CallsKeptApart m k tid id [] := by
  refine ⟨⟨task,task.phase,k,found,?_,rfl⟩,fun a _ apart => ?_⟩
  · change VM.TimersExpired (m.setTask tid task) k
    rwa [setTask_of_found found]
  · clear apart found
    induction exp with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih

/-- The two native register instructions before the syscall, with an unchanged store. -/
theorem moves (v : Regs) (m : KernelData) (stack : List (Frame KernelData)) :
    ∃ w, StepsN image 2 (block 0 (UnderscoreExit.Generated.Fn._Exit.b0 place__Exit) v m stack)
      (block 1 (UnderscoreExit.Generated.Fn._Exit.b1 place__Exit) w m stack) ∧
      callNumber w=Syscalls.ExitGroup.number ∧ (callArguments w).arg1=(v[7].get 32).signExtend 64 := by
  refine ⟨?_,StepsN.of_blockStep (t:=block 0 (UnderscoreExit.Generated.Fn._Exit.b0 place__Exit) v m stack)
    (F:=exitFn.ir place__Exit) (Image.func_of_entry entry) ?move,?_,?_⟩
  case move =>
    rw [Thread.blockStep_enter (Image.func_of_entry entry),UnderscoreExit.Generated.Fn._Exit.b0_eval,Thread.transfer_jump_local,
      Thread.enter_of_blocks (Image.func_of_entry entry) (body:=UnderscoreExit.Generated.Fn._Exit.b1 place__Exit) rfl]; rfl
  · change ((231 : BitVec 64) &&& 0xffffffff)=231
    decide +kernel
  · change ((v[7].get 64).setWidth 32).signExtend 64=_
    exact congrArg (BitVec.signExtend 64) (BitVec.setWidth_setWidth_of_le v[7].bits (by decide : 32≤64))

/-- Execute the two moves and stop at the linked syscall. Expiry can occur
    before either move or at the syscall, preserving the full RDI value. -/
theorem toSyscall {K : Knows} (L : Lifting image K) {tid : Tid} (v : Regs) (m : KernelData)
    (stack : List (Frame KernelData)) (ready : ExitReady m tid)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) :
    ∃ t, Thread.enterFn image "_Exit" v m stack=some t ∧
      CallsSegment L tid obs (fun a u => a=base ∧ AtSyscall (v[7].get 32) u ∧ Site (v[7].get 32) u ∧
        ExpiryLocal image.code u.cursor.body ∧ ExitThread image tid (fun k st =>
          st=underscoreExitStatus v ∧ CallsKeptApart m k tid id []) u) 2 base t := by
  let π := place__Exit
  have hf := Image.func_of_entry entry
  have enter : Thread.enterFn image "_Exit" v m stack=some (block 0 (UnderscoreExit.Generated.Fn._Exit.b0 π) v m stack) := by
    rw [Thread.enterFn_of_func hf,Thread.enter_of_blocks hf rfl]; rfl
  obtain ⟨w,path,nr,raw⟩ := moves v m stack
  refine ⟨_,enter,?_⟩
  apply CallsInvariant.steps (n:=2) (b:=0) (fun loc => loc.enterFn enter) path
  let I := fun (_ : Nat) a u => a=base ∧ ∃ k, VM.TimersExpired m k ∧ ExitReady k tid ∧
    u=block 1 (UnderscoreExit.Generated.Fn._Exit.b1 π) w k stack
  refine ⟨I,?_,?_,rfl,m,.refl _,ready,rfl⟩
  · rintro _ _ _ ⟨rfl,k,exp,hk,rfl⟩
    obtain ⟨regs,hs,sameNum,sameArg⟩ := syscallStep w k stack
    have arg := sameArg.trans raw
    obtain ⟨task,_,alone,_⟩ := ready.alone
    refine .inl ⟨rfl,⟨w,stack,rfl,nr,raw⟩,⟨rfl,?_⟩,trivial,regs,k,"_Exit",_,1,2,stack,hs,sys,?_,sameNum.trans nr,hk,?_,timers alone.found exp⟩
    · intro args mem cont step; rw [hs] at step; cases step; exact arg
    · decide +kernel
    · unfold exitStatus underscoreExitStatus
      rw [arg]; congr 1
      ext i hi
      simp only [BitVec.getElem_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_signExtend]
      have h32 : i<32 := by omega
      have h64 : i<64 := by omega
      simp [h32,h64]
  · rintro _ _ _ _ file opened state dl tm ⟨ha,k,exp,hk,rfl⟩ hf' ht hs
    exact ⟨ha,_,exp.appendExpiry tm hf' ht hs,hk.expired,rfl⟩

/-- The status and native exit endpoint of the two-instruction path. -/
theorem toSite {K : Knows} (L : Lifting image K) {tid : Tid} (v : Regs) (m : KernelData)
    (stack : List (Frame KernelData)) (ready : ExitReady m tid)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) :
    ∃ t, Thread.enterFn image "_Exit" v m stack=some t ∧
      CallsSegment L tid obs (fun a u => a=base ∧ Site (v[7].get 32) u ∧
        ExpiryLocal image.code u.cursor.body ∧ ExitThread image tid (fun k st =>
          st=underscoreExitStatus v ∧ CallsKeptApart m k tid id []) u) 2 base t := by
  obtain ⟨t, ent, run⟩ := toSyscall L v m stack ready obs base
  exact ⟨t, ent, Calls.mapEnd run fun _ _ step => ⟨step.1, step.2.2⟩⟩

end ProvableZdr.Llama2c.Exit.Raw
