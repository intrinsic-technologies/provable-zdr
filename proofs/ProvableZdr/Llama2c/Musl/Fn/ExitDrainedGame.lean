import ProvableZdr.Llama2c.Basic.ExitSpec
import ProvableZdr.Llama2c.Musl.Fn.ExitWeak
import ProvableZdr.Llama2c.Musl.Fn.ExitFootprint
import ProvableZdr.Llama2c.Musl.Fn.ExitCleanHook
import ProvableZdr.Llama2c.Musl.Fn.ExitBudget

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Musl.Stdio

/-- These are local memory and process conditions at checked shutdown.
    Neither callback has a control-flow or termination hypothesis. -/
structure DrainedLayout (x : ExitCtx) (c : ExitCall) : Prop where
  fini : ∀ w m, View c w m → ∀ a, a[4]=⟨64,word w 4-8⟩ →
    Crt.FiniArray.Layout ⟨a,push w m 17⟩
  stdio : ∀ w m, View c w m → ∀ a, a[4]=⟨64,word w 4-8⟩ →
    Musl.Stdio.Exit.CleanEntry (cleanContext a (push w m 19) x.session x.heap x.files x.phase)
  process : ∀ tid, CallsTaskEntry c.mem tid → LinuxUserProofs.VM.ExitReady c.mem tid

abbrev Active (c : ExitCall) : Invariant := fun rs w m => rs=[] ∧ View c w m

theorem firstHook {K : Knows} (L : Lifting image K) (tid : Tid) {c : ExitCall} (entry : Entry c)
    (low : StackLow c) (nt : NoArmedTimer c.mem) :
    Hook L tid c (Active c) (Active c) "__funcs_on_exit" 16 8 (Fn.exit.b8 place_exit) [4] 2 := by
  apply weakHook L tid
  · intro rs w m old
    obtain ⟨_,v⟩ := old.inv
    have slot : word w 4-8=c.rsp-16 := by rw [v.sp]; bv_omega
    refine ⟨slot ▸ v.frame.readable (entry.push (c.rsp-16,8) (by simp)).1,?_⟩
    obtain ⟨b,eq⟩ := v.frame.eq; rw [eq]; exact nt
  · intro rs w m old z _ sp
    exact ⟨old.inv.1,⟨by change z[4].get 64=_; rw [sp,Value.get_mk64,old.inv.2.sp],old.inv.2.pushFrame low 16⟩⟩

theorem secondHook {K : Knows} (L : Lifting image K) (tid : Tid) {c : ExitCall}
    (low : StackLow c) (nt : NoArmedTimer c.mem)
    (fini : ∀ w m, View c w m → ∀ a, a[4]=⟨64,word w 4-8⟩ → Crt.FiniArray.Layout ⟨a,push w m 17⟩) :
    Hook L tid c (Active c) (Active c) "__libc_exit_fini" 17 9 (Fn.exit.b9 place_exit) [4] 40 := by
  apply pureHook L tid (n:=39) Crt.FiniArray.withinABI rfl
  intro rs w m old args sp incoming
  let a : Call := ⟨args,push w m 17⟩
  have view := old.inv.2
  have stack : a.rsp=word w 4-8 := by change args[4].get 64=_; rw [sp]; rfl
  have atSlot : a.rsp=c.rsp-16 := by rw [stack,view.sp]; bv_omega
  have ra : a.ret=pc 17 := by unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ old.slot
  have pushed := view.pushFrame low 17
  have noTimer : NoArmedTimer a.mem := by obtain ⟨_,eq⟩ := pushed.eq; change NoArmedTimer (push w m 17); rw [eq]; exact nt
  refine ⟨a,⟨⟨rfl,rfl⟩,fini w m view args sp⟩,Nat.le_refl _,noTimer,?_⟩
  rintro o ⟨tag,rsp,restored,frame⟩
  have out4 : o.values[4]=⟨64,word w 4⟩ := by rw [rsp,stack,BitVec.sub_add_cancel]
  have result := view.afterFini low a atSlot rfl out4 frame
  have bx : word a.args 3=c.code.setWidth 64 := by
    change args[3].get 64=_
    rw [incoming.get 3 (by decide) (by decide),old.status]; rfl
  refine ⟨by rw [tag,ra]; simp,⟨old.inv.1,result⟩,restored.bx.trans (congrArg (fun bits => (⟨64,bits⟩ : Value)) bx),?_⟩
  rw [out4,Value.get_mk64]
  exact frame.writable ((show KeptBytes m a.mem [(word w 4-8,8)] from KeptBytes.store ..).writable old.slot)

private abbrev Complete (x : ExitCtx) : Invariant := fun rs w m =>
  rs=[] ∧ cleanInv x.session x.heap x.files x.phase rs w m

private theorem finalHook {K : Knows} (L : Lifting image K) (tid : Tid) {x : ExitCtx} {c : ExitCall}
    (task : CallsTaskEntry c.mem tid) (layout : DrainedLayout x c) :
    HookTo L tid c (Active c) (fun rs => AfterABI c (Ready tid (Complete x) rs))
      "__stdio_exit" 19 10 (Fn.exit.b10 place_exit) [0,4] 620 := by
  intro prior w m old args sp kept frames
  have localPre : ∀ rs w m, AtHook c (Active c rs) w m → ∀ a, a[4]=⟨64,word w 4-8⟩ → VM.RegistersKeptBut [0,4] w a →
      Musl.Stdio.Exit.CleanEntry (cleanContext a (push w m 19) x.session x.heap x.files x.phase) ∧
        CallsTaskEntry m tid ∧ LinuxUserProofs.VM.ExitReady m tid := by
    intro rs w m live a atSp _
    have v := live.inv.2
    refine ⟨layout.stdio w m v a atSp,?_,exitReadyFrame (layout.process tid task) v.frame⟩
    obtain ⟨_,eq⟩ := v.frame.eq; rw [eq]; exact task.of_tasks rfl rfl
  obtain ⟨t,ent,run⟩ := cleanSilent L tid x.session x.heap x.files x.phase localPre prior w m old args sp kept frames
  refine ⟨t,ent,Calls.mapEnd run ?_⟩
  rintro a u ⟨rfl,z,n,rfl,post⟩
  refine ⟨[],z,n,by simp,rfl,?_⟩
  simp only [List.append_nil]
  exact ⟨⟨⟨old.inv.1,post.inv.1⟩,post.inv.2⟩,post.status,post.slot⟩

/-- The three linked shutdown callbacks reach the exit_group syscall with
    no intervening raw replies. The budget is uniform over all caller
    frames, checked error codes and drained FILE lists. -/
theorem drainedGame {K : Knows} (L : Lifting image K) (tid : Tid) {x : ExitCtx} {c : ExitCall}
    (entry : Entry c) (low : StackLow c) (unarmed : NoArmedTimer c.mem)
    (task : CallsTaskEntry c.mem tid) (layout : DrainedLayout x c) (frames : List (Frame KernelData)) :
    CallsSegment L tid record (Terminal tid c (Complete x)) (budget 2 40 620) []
      (ExitProof.exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames) := by
  apply gameABI L tid entry (I:=Active c) (J:=Active c) (T:=Active c) (U:=Complete x)
  · intro w _ sp _; exact ⟨rfl,viewAtLock c low w sp⟩
  · exact firstHook L tid entry low unarmed
  · exact secondHook L tid low unarmed layout.fini
  · exact finalHook L tid task layout

/-- Replace the entry predicate while retaining the shared return and exit outcomes. -/
def withReady (P : ExitCtx → Prop) : CallsSpec true :=
  {exitSpec with pre := fun x v m => x.caller.Holds v m ∧ P x}

/-- The same drained shutdown seen by a diagnostic caller. The shutdown hooks
    introduce no additional writer observations. -/
def silentSpec (P : ExitCtx → Prop) : CallsSpec true :=
  {withReady P with exit := fun x tid u rs => exitSpec.exit x tid u rs ∧ rs=[]}

/-- Instantiate B's shared exitSpec. Its local layout premise describes the
    frozen callback memory, FILE geometry and kernel exit readiness. -/
theorem silentOfLayout {P : ExitCtx → Prop}
    (layouts : ∀ (x : ExitCtx), P x → ProvableZdr.Llama2c.ExitReady x ∧ ∃ c : ExitCall, c.args=x.caller.args ∧ c.mem=x.caller.mem ∧
      Entry c ∧ DrainedLayout x c) : SatisfiesCalls image "exit" (silentSpec P) := by
  intro limit
  refine ⟨budget 2 40 620,?_⟩
  intro x v m _ pre frames
  obtain ⟨⟨rfl,rfl⟩,hx⟩ := pre
  obtain ⟨h,c,args,mem,entry,layout⟩ := layouts x hx
  let t := ExitProof.exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames
  have ent : Thread.enterFn image "exit" x.caller.args x.caller.mem frames=some t := by
    rw [←args,←mem,Thread.enterFn_of_func func_exit]; rfl
  refine ⟨t,ent,?_⟩
  intro K L tid current alone α obs base
  have sameSp : c.rsp=x.caller.rsp := congrArg (fun z : Regs => z[4].get 64) args
  have rd : Readable c.mem (c.rsp-BitVec.ofNat 64 exitStackBytes) exitStackBytes := by rw [mem,sameSp]; exact h.stackRead
  have low := lowOfWindow (c:=c) (by decide : 64≤exitStackBytes) (by decide) rd
  have game := drainedGame L tid entry low (mem ▸ h.unarmed) (mem ▸ (show CallsTaskEntry x.caller.mem tid from ⟨current,alone⟩)) layout frames
  have observed := project L tid obs base game
  simp only [callsObserved,List.flatMap_nil,List.append_nil] at observed
  apply Calls.mapEnd observed
  rintro acc u ⟨rs,log,terminal⟩
  have end_ := terminalBudget x.session terminal (fun w m good => by
    have room := good.2.1.budget
    omega)
  have status : c.status=x.status := by
    unfold ExitCall.status ExitCall.code ExitCtx.status word
    rw [args]; simp only [Value.get,BitVec.setWidth_setWidth_of_le _ (by decide : 8≤32),BitVec.setWidth_setWidth_of_le _ (by decide : 8≤64)]
  refine .inl (.inr ⟨.inl (end_.imp (fun _ _ _ => trivial)),rs,?_,log⟩)
  have empty : rs=[] := by
    obtain ⟨_,_,complete,_,_⟩ := terminal
    exact complete.1
  refine ⟨?_,empty⟩
  change ExitThread image tid (fun k st => st=x.status ∧ written x.session k≤Spec.Llama2c.outMax) u
  exact end_.imp fun _ _ ok => ⟨ok.1.trans status,ok.2⟩

theorem satisfiesOfLayout {P : ExitCtx → Prop}
    (layouts : ∀ (x : ExitCtx), P x → ProvableZdr.Llama2c.ExitReady x ∧ ∃ c : ExitCall, c.args=x.caller.args ∧ c.mem=x.caller.mem ∧
      Entry c ∧ DrainedLayout x c) : SatisfiesCalls image "exit" (withReady P) := by
  intro limit
  obtain ⟨N,run⟩ := silentOfLayout layouts limit
  refine ⟨N,?_⟩
  intro x v m size pre frames
  obtain ⟨t,ent,seg⟩ := run x v m size pre frames
  refine ⟨t,ent,?_⟩
  intro K L tid cur alone α obs base
  apply Calls.mapEnd (seg K L tid cur alone α obs base)
  rintro acc u ((⟨_,_,_,_,_,_,_,no,_⟩|⟨stopped,rs,ex,log⟩)|⟨_,_,no,_⟩)
  · exact no.elim
  · exact .inl (.inr ⟨stopped,rs,ex.1,log⟩)
  · exact no.elim

end ProvableZdr.Llama2c.Exit.History
