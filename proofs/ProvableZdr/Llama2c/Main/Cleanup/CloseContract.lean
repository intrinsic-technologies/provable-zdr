import ProvableZdr.Llama2c.Main.Cleanup.CloseRecord
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds
import ProvableZdr.Llama2c.Img.Evals354
import ProvableZdr.Llama2c.Img.Evals355

/-! This specialization of LinuxUserProofs.Musl.Close.Proof at the linked
close IR also carries the exact backing stores of its AIO call,
cancellation point and return converter. The upstream handoff lemmas are
private. The syscall and pure callee contracts used below are the deployed
registry contracts. -/
namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs.VM
open LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img.Fn.close

-- Use the helpers checked in the pinned registry module. The strengthened
-- continuation below records physical stores in addition to its original ABI.
local macro "fromClose% " i:ident : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `LinuxUserProofs.Musl.Close.Proof
    (`LinuxUserProofs.Musl ++ i.getId)))

theorem writesWritable {cm v m} (w : WrapperEntry cm v m closeDepth) (result : BitVec 64) :
    ∀ r∈writes v m result, Writable cm m r.1 r.2 := by
  have slot (i : Nat) (lo : 8≤i) (hi : i≤48) := ((fromClose% within) w (i:=i) lo hi).1
  intro r member
  rcases List.mem_append.mp member with stack|late
  · simp only [beforeWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at stack
    rcases stack with (rfl|rfl|rfl)|rfl <;> first
      | exact slot 16 (by decide) (by decide)
      | exact slot 24 (by decide) (by decide)
      | exact slot 32 (by decide) (by decide)
  · split at late
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at late
      rcases late with rfl|rfl|rfl
      · exact slot 32 (by decide) (by decide)
      · exact slot 48 (by decide) (by decide)
      · exact w.errno
    · cases late

private theorem returnBlock {img : Image KernelData} {K : Knows} {L : Lifting img K} {π tid v m rs} {α : Type} {obs : KernelState → Decision → List α} {acc : List α} {u : Output Value KernelData Reg.count} {stack : List (Frame KernelData)}
    (hf : img.func "close" = some (ir π)) (hr : Readable u.store (u.values[4].get 64+8) 8)
    (low : (memLoad u.store (u.values[4].get 64+8) 64).toNat < Memory.userLimit)
    (post : (spec img.code).post (v,m) ((fromClose% finishOutput) u.values u.store) rs) :
    CallsSegment L tid (obs : KernelState → Decision → List α) (CallsEnd img (spec img.code) (v,m) stack tid obs acc)
      2 (acc ++ callsObserved obs rs) ⟨"close",3,0,⟨u.values,b3 π,u.store⟩,stack⟩ := by
  let base : Thread KernelData := ⟨"close",3,0,⟨u.values,b3 π,u.store⟩,[]⟩
  have block : base.blockStep img = .done ((fromClose% finishOutput) u.values u.store) := by
    rw [Thread.blockStep_enter hf,b3_eval,ite_eq_left ⟨hr,low⟩]; rfl
  obtain ⟨n,t,bound,path,name,same,done_⟩ := before_transfer base hf
  have done := done_.trans block
  have found : img.func t.fn = some (ir π) := name ▸ hf
  have last : ¬t.index+1 < ((ir π).counts t.label).length := by
    intro inside; rw [Thread.step_inside found inside] at done; split at done <;> contradiction
  rw [Thread.step_last found last] at done
  obtain ⟨_,out⟩ := Thread.transfer_eq_done done
  have under := path.append stack
  have hloc (hi : ExpiryLocalImage img) : ExpiryLocal img.code base.cursor.body := hi "close" _ 3 _ hf rfl
  have seg := segment_returned (tid := tid) (s := stack) (S := spec img.code) (c := (v,m)) (L := L) (obs := obs) (acc := acc) (u := t.withStack (t.stack ++ stack))
    found last (fun hi => (stepsN_expiredKernel hi (hloc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by simp only [Thread.withStack_stack,same,base,List.nil_append]) out post (fun o k file opened st dl tm hf ht hs h => ⟨(fromClose% closePostKept) o k file opened st dl tm hf ht hs h.1, h.2.1.expired tm hf ht hs, h.2.2.expired tm⟩)
  change n ≤ 2 at bound
  exact (CallsInvariant.steps (t := base.withStack (base.stack ++ stack)) (fun hi => hloc hi) under seg).mono (by omega)

private theorem historyOfReturn {cm v m link rs} {c : SyscallCpCall} {o out : Output Value KernelData Reg.count}
    (w : WrapperEntry cm v m closeDepth) (frame : KeptApart m c.mem [wrapperFrame v closeDepth])
    (controls : RegistersPreserved calleeSaved v c.args)
    (number : c.number=Files.Close.number) (args : c.arguments=closeArguments v)
    (effect : ∀ k raw dst, c.Outcome k raw dst → NoKvm k ∧ CloseOutcome k (closeArguments v) raw dst)
    (stores : KeptBytes m c.mem (beforeWrites v)) (sp : c.rsp=word v 4-32)
    (cp : (syscallCpSpec cm).post c o rs)
    (ret : (syscallRetSpec cm).post ((fromClose% retArgs) o.values o.store,(fromClose% retMem) o link) out) :
    History v m out.store rs ∧ Physical m out.store (writes v m (word out.values 0)) := by
  obtain ⟨tid,s,ans,raw,dst,cur,trace,returned,rax,rsp,saved,_,resumed,ph,expiry⟩ := cp
  obtain ⟨made,⟨initial,before,_,phase⟩,outcome,ran⟩ := returned
  have actual : CallReplied s (.reply ans) Files.Close.number (·=closeArguments v) raw dst := by
    refine ⟨_,rfl,?_,_,rfl,?_⟩ <;> first | simpa only [number,args] using made | simpa only [number,args] using ran
  have startCur : m.current=some tid := by obtain ⟨_,eq⟩ := stores.eq; rw [eq] at cur; exact cur
  obtain ⟨noKvm,kernel⟩ := effect _ _ _ outcome
  let a := (fromClose% retArgs) o.values o.store
  have arg : a[7].get 64=closeResult raw := by
    change BitVec.signExtend 64 (if (cmpSpec _ _).ZF then _ else _) = _
    rw [rax]; simp only [Value.get_mk64,(fromClose% close_test),decide_eq_true_eq,closeResult]
  have address : o.values[4].get 64+8=word v 4-16 := by
    rw [rsp,Value.get_mk64,sp]
    exact (show ∀ p : BitVec 64, p-32+8+8=p-16 from by intro p; bv_omega) _
  let afterStore := (fromClose% retMem) o link
  have bytes : KeptBytes o.store afterStore [(word v 4-16,8)] := by
    change KeptBytes o.store (memStore o.store (o.values[4].get 64+8) link) _
    rw [address]; exact KeptBytes.store ..
  have normalized := Musl.Stdio.syscallRet_post ⟨a,afterStore⟩ ret
  constructor
  · refine ⟨tid,s,ans,raw,dst,c.mem,initial,resumed,o.store,startCur,trace,stores,before,phase,
      actual,noKvm,kernel,ph,expiry,?_⟩
    intro success
    have good : ¬ErrorResult (a[7].get 64) := by rw [arg]; exact success
    have same := normalized.2.2.2.2 good
    exact ⟨afterStore,bytes,by rw [same]; exact TimersExpired.refl _⟩
  have middle := closeMemory cur before phase noKvm kernel ph expiry
  have view : Memory.space o.store=Memory.space m :=
    (congrArg (fun z => z.getD {}) middle.1).trans stores.space
  have pre : Physical m o.store (beforeWrites v) := ⟨view,middle.2.2.trans (Physical.ofKept stores).files,
    (congrArg BackingStore.nextPage middle.2.1).trans stores.nextPage,
    fun p off valid away => middle.2.1 ▸ stores.cells p off valid away⟩
  have pushed := pre.trans (Physical.ofKept bytes)
  by_cases err : ErrorResult (word a 7)
  · have failed : word out.values 0 = -1 := normalized.2.1.trans (ite_eq_left err)
    have fs : word a 53=word v 53 := congrArg (Value.get 64) ((controls.trans saved) 53 (by decide))
    have apart := (fromClose% outsideStack) w
    have tls := frame.load w.fs (fun _ hr => List.mem_singleton.mp hr ▸ apart.2)
    have wordEq : memLoad afterStore (word v 53) 64=memLoad m (word v 53) 64 := by
      apply (bytes.load w.fs.1 (fun _ h => List.mem_singleton.mp h ▸
        Apart.of_space' view ((fromClose% subframe) w (i:=16) (by decide) (by decide) apart.2))).trans
      exact (memLoad_of_memory middle.1 middle.2.1 _ _).trans tls
    have slot : errnoSlot afterStore (word a 53)=errnoSlotOf v m := by
      rw [fs]; exact congrArg (·+(0x34 : BitVec 64)) wordEq
    have rsEq : word a 4=word v 4-16 := address
    have layout : Musl.Stdio.errnoWrites ⟨a,afterStore⟩ =
        [(word v 4-32,8),(word v 4-48,8),(errnoSlotOf v m,4)] := by
      change [(word a 4-16,8),(word a 4-32,8),(errnoSlot afterStore (word a 53),4)]=_
      rw [rsEq,slot,BitVec.sub_sub,BitVec.sub_sub]; rfl
    simpa only [writes,ite_eq_left failed,layout] using pushed.trans (Physical.ofKept normalized.2.2.1)
  · have ok : word out.values 0≠ -1 := by
      rw [normalized.2.1,ite_eq_right err]
      intro one; exact err (one ▸ (by decide : ErrorResult (-1)))
    rw [writes,ite_eq_right ok,List.append_nil,normalized.2.2.2.2 err]
    exact pushed

set_option maxHeartbeats 800000 in
/-- The cancellation point and the return converter run under close's two different real call
frames. The final block restores the entry RSP and returns through the caller's link. -/
private theorem closeContinuation {img : Image KernelData} {K : Knows} {L : Lifting img K}
    {α : Type} {obs : KernelState → Decision → List α} {tid acc v m stack π cap}
    (hf : img.func "close" = some (ir π)) (placed : code.Placed π img.code)
    (cp : SatisfiesCalls img "__syscall_cp" (syscallCpSpec img.code))
    (ret : Satisfies img "__syscall_ret" (syscallRetSpec img.code))
    (bounded : PureCallBound img "__syscall_ret" (syscallRetSpec img.code) (fun _ => cap))
    (w : WrapperEntry img.code v m closeDepth)
    (ready : ReadyKeptApart (fun k => CloseReady k (closeArguments v)) m [wrapperFrame v closeDepth])
    (cur : m.current = some tid) (alone : TaskAlone m tid) (a : Regs) (startMem : KernelData)
    (entryFrame : KeptApart m startMem [wrapperFrame v closeDepth])
    (physical : KeptBytes m startMem [(v[4].get 64-16,8)])
    (rsp : a[4].get 64 = v[4].get 64-8) (fd : (a[0].get 64).setWidth 32 = (v[7].get 64).setWidth 32)
    (saved : RegistersPreserved calleeSaved v a) :
    CallsSegment L tid obs (CallsEnd img (spec img.code) (v,m) stack tid obs acc)
      (9+(1+callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0+1+(7+(cap+1+2)))) acc
        ⟨"close",1,0,⟨a,b1 π,startMem⟩,stack⟩ := by
  let p := v[4].get 64
  let l := π.pc code 11
  let tmp := memStore startMem (a[4].get 64-16) (0 : BitVec 64)
  let mem := memStore tmp (a[4].get 64-24) l
  let c : SyscallCpCall := ⟨(fromClose% cpArgs) a,mem,fun k => CloseReady k (closeArguments v),
    fun k val dst => NoKvm k ∧ CloseOutcome k (closeArguments v) val dst⟩
  have s24 : a[4].get 64-16 = p-24 := by rw [rsp,BitVec.sub_sub]; rfl
  have s32 : a[4].get 64-24 = p-32 := by rw [rsp,BitVec.sub_sub]; rfl
  have cs : c.rsp = p-32 := s32
  have argAt : c.rsp+8 = p-24 := by change a[4].get 64-24+8 = _; rw [s32]; bv_omega
  have middle : KeptApart m tmp [wrapperFrame v closeDepth] := by
    dsimp only [tmp]; rw [s24]; exact (fromClose% storeFrame) w (i := 24) (by decide) (by decide) entryFrame _
  have frame : KeptApart m c.mem [wrapperFrame v closeDepth] := by
    change KeptApart m (memStore tmp _ l) _; rw [s32]; exact (fromClose% storeFrame) w (i := 32) (by decide) (by decide) middle _
  have stores : KeptBytes m c.mem (beforeWrites v) := by
    change KeptBytes m (memStore (memStore startMem _ (0 : BitVec 64)) _ l) _
    rw [s24,s32]
    exact (physical.trans (KeptBytes.store ..)).trans (KeptBytes.store ..)
  have W24 := entryFrame.writable ((fromClose% within) w (i := 24) (by decide) (by decide)).1
  have W32 := middle.writable ((fromClose% within) w (i := 32) (by decide) (by decide)).1
  have arg6 : memLoad c.mem (c.rsp+8) 64 = 0 := by
    rw [argAt]; change memLoad (memStore tmp _ l) (p-24) 64 = _
    rw [s32,memLoad_memStore_apart_kernel tmp l ((fromClose% within) w (i := 24) (by decide) (by decide)).2.1
      (middle.apart ((fromClose% stackApart) w (i := 24) (j := 32) (by decide) (by decide) (by decide)))]
    change memLoad (memStore startMem _ (0 : BitVec 64)) (p-24) 64 = _
    rw [s24]; exact memLoad_memStore_kernel _ _ _ (by decide) (by decide) _ W24
  have pushed : memLoad c.mem c.rsp 64 = l := memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ (s32 ▸ W32)
  have args : c.arguments = closeArguments v := by
    change RawArguments.mk _ _ _ _ _ (memLoad c.mem (c.rsp+8) 64) = _
    rw [arg6]; congr 1; change BitVec.signExtend 64 ((a[0].get 64).setWidth 32) = _; rw [fd]
  have nr : c.number = Files.Close.number := by change (3 : BitVec 64) &&& 0xffffffff = _; decide +kernel
  have pres : RegistersPreserved calleeSaved a c.args := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have cur' : c.mem.current = some tid := by obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact cur
  have alone' : TaskAlone c.mem tid := by obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact alone
  have cl : CallsReady c.mem := by
    obtain ⟨_,eq⟩ := frame.1; rw [eq]; exact ⟨w.ready.quiet,⟨w.ready.kvm.files,w.ready.kvm.vms⟩,w.ready.noHandler⟩
  have low := w.codeLow _ (placed.instr_bytes (j := 11) (bytes := [0x5a]) rfl _ (mem_codeRange _ [0x5a] 0 (by simp)))
  have cpPre : SyscallCpOk img.code c := (fromClose% closeCpReady) (ready _ frame) cl rfl rfl nr args
    (argAt ▸ frame.readable ((fromClose% within) w (i := 24) (by decide) (by decide)).2)
    (cs ▸ frame.readable ((fromClose% within) w (i := 32) (by decide) (by decide)).2)
    (by rw [pushed]; simpa [l] using low)
  let start : Thread KernelData := ⟨"close",1,0,⟨a,b1 π,startMem⟩,stack⟩
  obtain ⟨j,u,bound,path,name,stk,transfer⟩ := before_transfer start hf
  have loc (hi : ExpiryLocalImage img) : ExpiryLocal img.code start.cursor.body := hi "close" _ 1 _ hf rfl
  have call : start.blockStep img = .ofOption (Thread.enterFn img "__syscall_cp" c.args c.mem (.call "close" 2 (some ⟨64,l⟩)::stack)) := by
    rw [Thread.blockStep_enter hf,b1_eval]; dsimp only
    rw [ite_eq_left (s24 ▸ W24),ite_eq_left (s32 ▸ W32)]; rfl
  change j ≤ 9 at bound
  apply (CallsSegment.mono (m := 9+_) · (Nat.add_le_add_right bound _))
  apply CallsInvariant.steps loc path
  apply SatisfiesCalls.call_cont (L := L) cp (c := c) (limit := 0) (by exact Nat.le_refl 0) ⟨rfl,rfl,cpPre⟩ cur' alone'
    (fun h => (stepsN_expiredKernel h (loc h) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (transfer.trans (by simpa only [name,stk] using call))
  · intro o rs post
    have low18 := w.codeLow _ (placed.instr_bytes (j := 18) (bytes := [0x48]) rfl _ (mem_codeRange _ [0x48] 0 (by simp)))
    let link := π.pc code 18
    obtain ⟨r0,r8,wr,hp,next⟩ := (fromClose% closeHandoff) w frame s32 (saved.trans pres) nr args (fun _ _ _ h => h)
      (show link.toNat < Memory.userLimit from by simpa [link] using low18) post
    have history := post
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tag,_⟩ := post
    have accept : Frame.accepts (some ⟨64,l⟩) o.tag = true := by rw [tag,pushed]; simp [Frame.accepts]
    let start2 : Thread KernelData := ⟨"close",2,0,⟨o.values,b2 π,o.store⟩,stack⟩
    refine ⟨start2,?_,?_⟩
    · rw [name,stk,Thread.ret_call_of_accepts accept,Thread.enter_of_blocks hf (body := b2 π) rfl]; rfl
    let args2 := (fromClose% retArgs) o.values o.store
    let mem2 := (fromClose% retMem) o link
    let stack2 := Frame.call "close" 3 (some ⟨64,link⟩) :: stack
    obtain ⟨e,_,he,_⟩ := ret _ _ _ hp
    change Thread.enterFn img "__syscall_ret" args2 mem2 [] = some e at he
    have entered : Thread.enterFn img "__syscall_ret" args2 mem2 stack2 = some (e.withStack stack2) := by
      rw [Thread.enterFn_stack (stack := []) stack2,he]; rfl
    have step : start2.blockStep img = .next (e.withStack stack2) := by
      rw [Thread.blockStep_enter hf,b2_eval]; dsimp only
      rw [ite_eq_left r0,ite_eq_left r8,ite_eq_left wr]
      change Thread.Outcome.ofOption (Thread.enterFn img "__syscall_ret" args2 mem2 stack2) = _
      rw [entered]; rfl
    have between := StepsN.of_blockStep hf step
    change StepsN img 7 start2 _ at between
    apply CallsInvariant.steps (fun h => h "close" _ 2 _ hf rfl) between
    apply CallsInvariant.of_satisfies ret bounded hp entered
    intro out hpost
    obtain ⟨accepted,retRead,retLow,closed⟩ := next out hpost
    have physicalPost := historyOfReturn (v:=v) (link:=link) w frame (saved.trans pres) nr args (fun _ _ _ h => h) stores cs history hpost
    refine ⟨_,?_,returnBlock hf retRead retLow ⟨closed,physicalPost⟩⟩
    rw [Thread.ret_call_of_accepts accepted,Thread.enter_of_blocks hf (body := b3 π) rfl]; rfl
  · intro _ _ _ h; exact False.elim h

/-- Musl's close calls the weak AIO hook, answers every kernel reply, maps EINTR to success,
and converts all other results through the deployed errno helper. -/
theorem atPlacement (img : Image KernelData) (π : Placement)
    (entry : img.entry "close" = some ⟨fn, π⟩) (placed : code.Placed π img.code)
    (holds : closeEnv.HoldsCalls img π) :
    SatisfiesCalls img "close" (spec img.code) := by
  have hf : img.func "close" = some (ir π) := Image.func_of_entry entry
  obtain ⟨⟨aio,cp,ret,_⟩,⟨cap,bounded⟩,n,aioBound⟩ := holds
  let reserve := 9+(1+callsBudget img "__syscall_cp" (syscallCpSpec img.code) 0+1+(7+(cap+1+2)))
  refine fun _ => ⟨2+(n+1+reserve),?_⟩
  rintro ⟨_,_⟩ v m _ ⟨rfl,rfl,w,ready⟩ stack
  let start : Thread KernelData := ⟨"close",0,0,⟨v,b0 π,m⟩,stack⟩
  have entered : Thread.enterFn img "close" v m stack = some start := by
    rw [Thread.enterFn_of_func hf]; exact Thread.enter_of_blocks hf rfl ..
  refine ⟨start,entered,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  let link := π.pc code 2
  let mem := memStore m (v[4].get 64-16) link
  let a := (fromClose% aioArgs) v
  have ⟨wr,rd⟩ := (fromClose% within) w (i := 16) (by decide) (by decide)
  change Writable img.code m (v[4].get 64-16) 8 at wr
  have frame : KeptApart m mem [wrapperFrame v closeDepth] := (fromClose% storeFrame) w (i := 16) (by decide) (by decide) (.refl _ _) _
  have pushed : memLoad mem (a[4].get 64) 64 = link := memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ wr
  have low := w.codeLow _ (placed.instr_bytes (j := 2) (bytes := [0x48]) rfl _ (mem_codeRange _ [0x48] 0 (by simp)))
  have hp : aioCloseSpec.pre (a,mem) a mem := ⟨rfl,rfl,frame.readable rd,by rw [pushed]; simpa [link] using low⟩
  obtain ⟨e,_,he,_⟩ := aio _ _ _ hp
  change Thread.enterFn img "__aio_close" a mem [] = some e at he
  let stack' := Frame.call "close" 1 (some ⟨64,link⟩) :: stack
  have he' : Thread.enterFn img "__aio_close" a mem stack' = some (e.withStack stack') := by
    rw [Thread.enterFn_stack (stack := []) stack',he]; rfl
  have step : start.blockStep img = .next (e.withStack stack') := by
    rw [Thread.blockStep_enter hf,b0_eval]; dsimp only; rw [ite_eq_left wr]
    change Thread.Outcome.ofOption (Thread.enterFn img "__aio_close" a mem stack') = _
    rw [he']; rfl
  have path :=  StepsN.of_blockStep hf step
  change StepsN img 2 start _ at path
  apply CallsInvariant.steps (fun h => h.enterFn entered) path
  apply CallsInvariant.of_satisfies aio aioBound hp he'
  intro out hout
  obtain ⟨rax,r4,regs,tag,store⟩ := hout
  change out.tag = some ⟨64,memLoad mem (a[4].get 64) 64⟩ at tag
  have accepted : Frame.accepts (some ⟨64,link⟩) out.tag = true := by rw [tag,pushed]; simp [Frame.accepts]
  have rsp : out.values[4].get 64 = v[4].get 64-8 := by rw [r4]; change v[4].get 64-16+8 = _; bv_omega
  have fd : (out.values[0].get 64).setWidth 32 = (v[7].get 64).setWidth 32 := by
    rw [rax]; change (((v[7].get 64).setWidth 32).setWidth 64).setWidth 32 = _; simp
  have first : RegistersPreserved calleeSaved v a := by
    change RegistersPreserved [3,5,12,13,14,15,22,39,50,51,53] _ _; program_keep <;> subst_vars <;> rfl
  have keep : RegistersPreserved calleeSaved a out.values := by
    have apart : ∀ i : Fin Reg.count, i ∈ calleeSaved → i.val ∉ [0,4] := by decide +kernel
    exact fun i hi => regs i (apart i hi)
  refine ⟨_,?_,closeContinuation hf placed cp ret bounded w ready taskEntry.current taskEntry.alone out.values out.store (store ▸ frame) (store ▸ KeptBytes.store ..) rsp fd (first.trans keep)⟩
  rw [Thread.ret_call_of_accepts accepted,Thread.enter_of_blocks hf (body := b1 π) rfl]; rfl


set_option maxRecDepth 8192 in
theorem contract : SatisfiesCalls Img.image "close" (spec Img.code) := by
  refine atPlacement Img.image Img.place_close (Image.ofList_entry Img.namesNodup (i:=108) rfl) Img.placed_close
    ⟨⟨Img.__aio_close_satisfies,Registry.__syscall_cp_satisfies,Registry.__syscall_ret_satisfies,trivial⟩,?_⟩
  change Musl.WrapperDeployed Img.image ∧ _
  constructor
  · exact ⟨14,Musl.Stdio.RegistryProof.syscallRetBound Img.image Img.place___syscall_ret Img.place___errno_location
      (Image.ofList_entry Img.namesNodup (i:=37) rfl) (Image.ofList_entry Img.namesNodup (i:=111) rfl)⟩
  · exact ⟨2,Musl.aioClose_bounded Img.image Img.place___aio_close (Image.ofList_entry Img.namesNodup (i:=107) rfl)⟩

end ProvableZdr.Llama2c.Main.Cleanup.Close
