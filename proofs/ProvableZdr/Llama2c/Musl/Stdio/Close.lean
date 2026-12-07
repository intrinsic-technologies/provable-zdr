import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds
import ProvableZdr.Llama2c.Img.Evals426

namespace ProvableZdr.Llama2c.Musl.Stdio.Close
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem lookup : image.func "__stdio_close" = some (Fn.__stdio_close.ir place___stdio_close) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__stdio_close.fn, place___stdio_close⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_close")) rfl

noncomputable abbrev block (b : Nat) (f : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData := ⟨"__stdio_close",b,0,⟨v,f place___stdio_close,m⟩,s⟩

def saved (c : Call) := memStore c.mem (c.rsp-16) (0x40ef15 : Ptr)

/-- The real FILE descriptor passes through the weak helper before reaching
SYS_close. Both release regular-file descriptors satisfy the claim. -/
theorem requestAt (c : Call) (s : List (Frame KernelData)) (fd : BitVec 32)
    (read : Readable c.mem (word c.args 7+120) 4) (descriptor : field c.mem (word c.args 7) 120 32 = fd)
    (allowed : fd = 3 ∨ fd = 4) (rd : Readable c.mem (c.rsp-16) 8) (wr : Writable code c.mem (c.rsp-16) 8) :
    ∃ t w v, Thread.enterFn image "__stdio_close" c.args c.mem s = some t ∧ StepsLe image 8 t (block 2 Fn.__stdio_close.b2 w (saved c) s) ∧
      (block 2 Fn.__stdio_close.b2 w (saved c) s).blockStep image = .kernel v (saved c) (.block "__stdio_close" 2 3 s) ∧
      callNumber v = 3 ∧ (callArguments v).arg1 = fd.signExtend 64 ∧
      Spec.Llama2c.ttyArgsOk (callNumber v).toNat (callArguments v) = true ∧ word v 4 = c.rsp-8 ∧ CalleeSavedKept c.args v ∧
      v[22] = c.args[22] := by
  let pc : Ptr := 0x40ef15
  have entry : Thread.enterFn image "__stdio_close" c.args c.mem s = some (block 0 Fn.__stdio_close.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have call_ : ∃ u, (block 0 Fn.__stdio_close.b0 c.args c.mem s).blockStep image = .ofOption
      (Thread.enterFn image "__aio_close" u (saved c) (.call "__stdio_close" 1 (some ⟨64,pc⟩) :: s)) ∧
      word u 4 = c.rsp-16 ∧ word u 7 = fd.setWidth 64 ∧ CalleeSavedKept c.args u ∧ u[22] = c.args[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b0_eval]
    dsimp only
    erw [ite_eq_left read,ite_eq_left wr]
    change memLoad c.mem (Value.get 64 c.args[7]+120) 32 = fd at descriptor
    rw [descriptor]
    exact ⟨_,rfl,rfl,rfl,CalleeSavedKept.refl _,rfl⟩
  obtain ⟨u,call_,sp,arg,k₀,d₀⟩ := call_
  have frame : KeptBytes c.mem (saved c) [(c.rsp-16,8)] := KeptBytes.store c.mem (c.rsp-16) (0x40ef15 : Ptr)
  have tag : memLoad (saved c) (word u 4) 64 = pc := by
    rw [sp]; exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ wr
  have pre : Musl.aioCloseSpec.pre (u,saved c) u (saved c) := by
    refine ⟨rfl,rfl,?_,?_⟩
    · change Readable (saved c) (word u 4) 8; rw [sp]; exact frame.readable rd
    · change (memLoad (saved c) (word u 4) 64).toNat < _; rw [tag]; decide
  obtain ⟨o,⟨value,stack,unchanged,ret,mem⟩,resume⟩ := StepsLe.call aio_within lookup call_ pre
  have ok : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by
    rw [ret]; change Frame.accepts _ (some ⟨64,memLoad (saved c) (word u 4) 64⟩) = true
    rw [tag]; rfl
  have ent : Thread.enter image "__stdio_close" 1 o.values o.store s = some (block 1 Fn.__stdio_close.b1 o.values o.store s) := by
    simp [Thread.enter_of_func lookup,Fn.__stdio_close.ir]
  have begin_ := resume _ ok ent
  rw [mem] at begin_
  have value' : ((word o.values 0).setWidth 32).signExtend 64 = fd.signExtend 64 := by
    unfold word
    rw [value]
    change ((((word u 7).setWidth 32).setWidth 64).setWidth 32).signExtend 64 = _
    rw [arg]; simp
  have stack' : word o.values 4 = c.rsp-8 := by
    unfold word; rw [stack]
    change word u 4+8 = _; rw [sp]; bv_omega
  have stage : ∃ v, (block 1 Fn.__stdio_close.b1 o.values (saved c) s).blockStep image =
      .next (block 2 Fn.__stdio_close.b2 v (saved c) s) ∧ callNumber v = 3 ∧
      (callArguments v).arg1 = fd.signExtend 64 ∧ word v 4 = c.rsp-8 ∧ CalleeSavedKept o.values v ∧ v[22] = o.values[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b1_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_close.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    exact ⟨by change (3 : BitVec 64) &&& 0xffffffff = 3; decide,value',stack',CalleeSavedKept.refl _,rfl⟩
  obtain ⟨v,stage,nr,fdarg,sp',k₁,d₁⟩ := stage
  have sys : ∃ regs, (block 2 Fn.__stdio_close.b2 v (saved c) s).blockStep image =
      .kernel regs (saved c) (.block "__stdio_close" 2 3 s) ∧
      callNumber regs = callNumber v ∧ (callArguments regs).arg1 = (callArguments v).arg1 ∧
      word regs 4 = word v 4 ∧ CalleeSavedKept v regs ∧ regs[22] = v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b2_eval,Thread.transfer_call_sys]
    exact ⟨_,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _,rfl⟩
  obtain ⟨regs,sys,sysnr,sysfd,syssp,k₂,d₂⟩ := sys
  have dAio : o.values[22] = u[22] := unchanged ⟨22, by decide⟩ (by decide)
  have nr' := sysnr.trans nr
  refine ⟨_,_,regs,entry,?_,sys,nr',sysfd.trans fdarg,?_,syssp.trans sp',((k₀.trans (aio_kept unchanged)).trans k₁).trans k₂,
    d₂.trans (d₁.trans (dAio.trans d₀))⟩
  · apply (begin_.trans (StepsLe.blockAt lookup stage (by decide : max 1 (Fn.__stdio_close.counts 1).length ≤ 2))).mono
    change 3 + (2+1) + 2 ≤ 8
    decide
  · rw [nr']
    change Spec.Llama2c.fdIn (callArguments regs).arg1 [3,4] = true
    rw [sysfd,fdarg]; rcases allowed with rfl|rfl <;> decide

theorem request (c : Call) (s : List (Frame KernelData)) (fd : BitVec 32)
    (read : Readable c.mem (word c.args 7+120) 4) (descriptor : field c.mem (word c.args 7) 120 32 = fd)
    (allowed : fd = 3 ∨ fd = 4) (rd : Readable c.mem (c.rsp-16) 8) (wr : Writable code c.mem (c.rsp-16) 8) :
    ∃ t u v, Thread.enterFn image "__stdio_close" c.args c.mem s = some t ∧ StepsLe image 8 t u ∧
      u.blockStep image = .kernel v (saved c) (.block "__stdio_close" 2 3 s) ∧
      callNumber v = 3 ∧ (callArguments v).arg1 = fd.signExtend 64 ∧
      Spec.Llama2c.ttyArgsOk (callNumber v).toNat (callArguments v) = true ∧ word v 4 = c.rsp-8 ∧ CalleeSavedKept c.args v := by
  obtain ⟨t,w,v,start,path,sys,nr,fdarg,ok,sp,kept,-⟩ := requestAt c s fd read descriptor allowed rd wr
  exact ⟨t,_,v,start,path,sys,nr,fdarg,ok,sp,kept⟩

theorem live_result {k dst : KernelData} {args : RawArguments} {target : OpenTarget} {value : Ptr}
    (live : DescriptorIs k (args.arg1.setWidth 32).toNat target) (out : CloseOutcome k args value dst) :
    value = 0 := by
  obtain ⟨tab,entry,file,table,slot,description,_⟩ := live
  cases out with
  | badf missing absent =>
    rw [table] at missing
    cases missing
    have no := absent entry slot
    rw [description] at no
    contradiction
  | closed => rfl

/-- The observed operands also select the live kernel descriptor after the
return-address spill. For every input answer list, a completed close returns
zero and preserves memory. The kernel rejects unused or malformed input. -/
theorem kernel_results (c : Call) (regs : Regs) (fd : BitVec 32) (target : OpenTarget)
    (allowed : fd = 3 ∨ fd = 4) (arg : (callArguments regs).arg1 = fd.signExtend 64)
    (live : DescriptorIs c.mem fd.toNat target) (ready : CloseReady (saved c) (callArguments regs))
    (answers : List Answer) (cpu : LinuxUser.Syscalls.CpuInfo) :
    (∃ e, Syscalls.execute (saved c) 3 (callArguments regs) answers cpu = .error (.input e)) ∨
    ∃ dst, CloseOutcome (saved c) (callArguments regs) 0 dst ∧
      Syscalls.execute (saved c) 3 (callArguments regs) answers cpu = .ok ⟨.returns 0,dst,[]⟩ ∧
      dst.current = (saved c).current ∧ dst.tasks = (saved c).tasks ∧
      dst.spaces = (saved c).spaces ∧ dst.backing = (saved c).backing := by
  have mapped : DescriptorIs (saved c) ((callArguments regs).arg1.setWidth 32).toNat target := by
    obtain ⟨backing,eq⟩ := (KeptBytes.store c.mem (c.rsp-16) (0x40ef15 : Ptr)).1
    change saved c = {c.mem with backing := backing} at eq
    rw [eq,arg]
    have low : ((fd.signExtend 64).setWidth 32).toNat = fd.toNat := by rcases allowed with rfl|rfl <;> decide
    rw [low]
    exact live
  rcases close_every_of_ready (cpu := cpu) (saved c) (callArguments regs) answers ready with bad | ⟨raw,dst,out,run⟩
  · exact Or.inl bad
  · have zero := live_result mapped out
    subst raw
    exact Or.inr ⟨dst,out,run,out.kept ready.kvm⟩

def replyStore (c : Call) (m : KernelData) := memStore m (c.rsp-16) (0x40ef27 : Ptr)

noncomputable def replyRanges (c : Call) (v : Regs) (m : KernelData) : List Range :=
  [(c.rsp-16,8),(c.rsp-16-16,8),(c.rsp-16-32,8),(Musl.errnoSlot (replyStore c m) (word v 53),4)]

/-- Post-syscall machine state at the close continuation. The error-only
precondition names the registry's scratch, physical separation and TLS slots. -/
structure ReplyReady (c : Call) (v : Regs) (m : KernelData) : Prop where
  stack : word v 4 = c.rsp-8
  kept : CalleeSavedKept c.args v
  spillRead : Readable m (c.rsp-16) 8
  spillWrite : Writable code m (c.rsp-16) 8
  returnRead : Readable m c.rsp 8
  tag : memLoad m c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit
  spillApart : Apart m c.rsp 8 (c.rsp-16) 8
  errorApart : Musl.ErrorResult (word v 0) → ∀ r ∈ (replyRanges c v m).tail, Apart m c.rsp 8 r.1 r.2
  errno : Musl.ErrorResult (word v 0) → ∀ u : Regs, word u 4 = c.rsp-16 → word u 53 = word v 53 →
    Musl.SyscallRetErrorOk image.code (u,replyStore c m)

private theorem stackOffsets (p : Ptr) : p-8-8 = p-16 ∧ p-16+8+8 = p ∧ p-16+8+16 = p+8 :=
  ⟨by bv_omega,by bv_omega,by bv_omega⟩

/-- Both normalizer branches return through the outer epilogue, with an exact
errno value on errors and a byte/backing-cell frame for every raw reply. -/
theorem reply (c : Call) (v : Regs) (m : KernelData) (h : ReplyReady c v m) :
    ∃ o, ExecWithin image 19 (block 3 Fn.__stdio_close.b3 v m []) o ∧ c.Returns o ∧
      word o.values 0 = (if Musl.ErrorResult (word v 0) then -1 else word v 0) ∧
      KeptBytes m o.store (replyRanges c v m) ∧
      (Musl.ErrorResult (word v 0) → memLoad o.store (Musl.errnoSlot (replyStore c m) (word v 53)) 32 =
        (-(word v 0)).setWidth 32) ∧ (¬Musl.ErrorResult (word v 0) → o.store = replyStore c m) := by
  let pc : Ptr := 0x40ef27
  have call_ : ∃ u, (block 3 Fn.__stdio_close.b3 v m []).blockStep image = .ofOption
      (Thread.enterFn image "__syscall_ret" u (replyStore c m) [.call "__stdio_close" 4 (some ⟨64,pc⟩)]) ∧
      word u 7 = word v 0 ∧ word u 4 = c.rsp-16 ∧ word u 53 = word v 53 ∧ CalleeSavedKept v u := by
    have sp : Value.get 64 v[4]-8 = c.rsp-16 := by change word v 4-8 = _; rw [h.stack,(stackOffsets _).1]
    rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b3_eval]
    dsimp only
    rw [sp,image_code]
    erw [ite_eq_left h.spillWrite]
    exact ⟨_,rfl,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨u,call_,arg,sp,fs,keep⟩ := call_
  let inner : Call := ⟨u,replyStore c m⟩
  have written : KeptBytes m (replyStore c m) [(c.rsp-16,8)] := KeptBytes.store m _ (0x40ef27 : Ptr)
  have pcIn : inner.ret = pc := by
    change memLoad (replyStore c m) (word u 4) 64 = pc
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ h.spillWrite
  have pre : (Musl.syscallRetSpec image.code).pre (u,replyStore c m) u (replyStore c m) := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · change Readable (replyStore c m) (word u 4) 8; rw [sp]; exact written.readable h.spillRead
    · change inner.ret.toNat < _; rw [pcIn]; decide
    · intro err
      apply h.errno _ u sp fs
      rwa [←arg]
  obtain ⟨o,post,resume⟩ := StepsLe.call syscallRet_within lookup call_ pre
  obtain ⟨ret,value,frame,err,ok⟩ := syscallRet_post inner post
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [ret.1, pcIn]; rfl
  have ent : Thread.enter image "__stdio_close" 4 o.values o.store [] = some (block 4 Fn.__stdio_close.b4 o.values o.store []) := by
    simp [Thread.enter_of_func lookup, Fn.__stdio_close.ir]
  have steps := resume _ accept ent
  have ranges : [(c.rsp-16,8)] ++ errnoWrites inner = replyRanges c v m := by
    change _ ++ [(word u 4-16,8),(word u 4-32,8),(Musl.errnoSlot (replyStore c m) (word u 53),4)] = _
    rw [sp,fs]; rfl
  have footprint := written.trans frame
  rw [ranges] at footprint
  have rd := footprint.readable h.returnRead
  have tag : memLoad o.store c.rsp 64 = c.ret := by
    by_cases bad : Musl.ErrorResult (word v 0)
    · refine (footprint.load h.returnRead.1 ?_).trans h.tag
      intro r member
      change r ∈ (c.rsp-16,8) :: (replyRanges c v m).tail at member
      rcases List.mem_cons.mp member with rfl | tail
      · exact h.spillApart
      · exact h.errorApart bad r tail
    · have good : ¬Musl.ErrorResult (word u 7) := by rwa [arg]
      rw [ok good]
      exact (written.load h.returnRead.1 (by simpa using h.spillApart)).trans h.tag
  have os : Value.get 64 o.values[4] = c.rsp-16+8 := by
    change word o.values 4 = _; rw [ret.2.1]; change word u 4+8 = _; rw [sp]
  have end_ : ∃ z, (block 4 Fn.__stdio_close.b4 o.values o.store []).blockStep image = .done z ∧
      c.Returns z ∧ word z.values 0 = word o.values 0 ∧ z.store = o.store := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_close.b4_eval,os,(stackOffsets _).2.1,tag]
    simp only [rd,h.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,(stackOffsets _).2.2, h.kept.trans (keep.trans ret.2.2)⟩,rfl,rfl⟩
  obtain ⟨z,end_,returns,result,mem⟩ := end_
  refine ⟨z,?_,returns,?_,mem ▸ footprint,?_,?_⟩
  · apply (steps.exec (ExecWithin.doneAt lookup end_ (by decide : (Fn.__stdio_close.counts 4).length ≤ 2))).mono
    change 2 + (14+1) + 2 ≤ 19
    decide
  · rw [result,value]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7) = _; rw [arg]
  · intro bad; rw [mem,←fs,←arg] at *
    exact err bad
  · intro good; rw [mem]; apply ok; rwa [arg]


private theorem tableId_compare (a b : FileTableId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [tableId_compare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [tableId_compare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

private theorem close_tables (k : KernelData) (task : Task) (fd : Nat) (id : OpenFileId)
    (noKvm : NoKvm k) :
    (closeKernel k task fd id).fileTables = (k.modifyFileTable task.fileTable (·.erase fd)).fileTables := by
  let closed := k.modifyFileTable task.fileTable (·.erase fd)
  have safe : NoKvm closed := ⟨noKvm.files, noKvm.vms⟩
  change (if closed.openFileHeld id then closed else releasedFileResources closed id).fileTables = closed.fileTables
  split
  · rfl
  · simp only [releasedFileResources, releaseDriver_noKvm safe id]
    repeat' split
    all_goals rfl

/-- An eventless close preserves the kernel fields used to decide whether the last task can exit. -/
theorem exitFields {k dst : KernelData} {args : RawArguments} {value : Ptr}
    (out : CloseOutcome k args value dst) (hk : NoKvm k) :
    dst.notifyingChild = k.notifyingChild ∧ dst.hostFacts = k.hostFacts ∧ dst.sockets = k.sockets := by
  cases out with
  | badf => exact ⟨rfl, rfl, rfl⟩
  | @closed task table entry _ _ _ _ _ =>
    let closed := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm closed := ⟨hk.files, hk.vms⟩
    let kept (u : KernelData) := u.notifyingChild = k.notifyingChild ∧ u.hostFacts = k.hostFacts ∧ u.sockets = k.sockets
    change kept (if closed.openFileHeld entry.openFileId then closed else releasedFileResources closed entry.openFileId)
    split
    · exact ⟨rfl, rfl, rfl⟩
    · simp only [releasedFileResources, releaseDriver_noKvm safe entry.openFileId]
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩

/-- On the successful syscall, the current descriptor table is exactly the
previous table with the requested descriptor erased. Every other descriptor
entry retains its number and open-file identifier. -/
theorem erased {k dst : KernelData} {args : RawArguments} (ready : CloseReady k args)
    (out : CloseOutcome k args 0 dst) :
    dst.currentFileTable? = k.currentFileTable?.map (·.erase (args.arg1.setWidth 32).toNat) := by
  generalize rawEq : (0 : Ptr) = raw at out
  cases out with
  | badf => contradiction
  | @closed task table entry taskFound tableFound _ _ _ =>
    let fd := (args.arg1.setWidth 32).toNat
    let before := k.modifyFileTable task.fileTable (·.erase fd)
    let after := closeKernel k task fd entry.openFileId
    have kept := closeKernel_releaseKept ready.kvm task fd entry.openFileId
    have current : after.currentTask? = k.currentTask? := by
      change after.current.bind (fun t => after.tasks.get? t) = k.current.bind (fun t => k.tasks.get? t)
      rw [show after.current = k.current from kept.current,show after.tasks = k.tasks from kept.tasks]
    have tables : after.fileTables = before.fileTables :=
      close_tables k task fd entry.openFileId ready.kvm
    have original : k.fileTables.get? task.fileTable = some table := by
      simpa [KernelData.currentFileTable?,taskFound,KernelData.fileTable?] using tableFound
    rw [tableFound,Option.map_some]
    change after.currentTask?.bind (fun t => after.fileTables.get? t.fileTable) = _
    rw [current,taskFound,Option.bind_some,tables]
    change (k.fileTables.modify task.fileTable (·.erase fd)).get? task.fileTable = some (table.erase fd)
    change (k.fileTables.modify task.fileTable (·.erase fd))[task.fileTable]? = _
    rw [Std.TreeMap.getElem?_modify_self,show k.fileTables[task.fileTable]? = some table from original]
    rfl

theorem phase_table {k dst : KernelData} {tid : Tid} (phase : PhaseChanged k dst tid)
    (cur : k.current = some tid) : dst.currentFileTable? = k.currentFileTable? := by
  obtain ⟨task,p,found,_,_,rfl⟩ := phase
  simp [KernelData.currentFileTable?,KernelData.currentTask?,cur,task?_setTask,found,KernelData.fileTable?]
  rfl


set_option maxRecDepth 8192 in
theorem resumeAddress : image.blockAddr "__stdio_close" 3 = some 0x40ef1f := by
  exact Image.ofList_blockAddr (code := code) namesNodup (e := ⟨Fn.__stdio_close.fn,place___stdio_close⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__stdio_close")) rfl 3

set_option maxRecDepth 8192 in
/-- Every decision replying to the pending close at the release syscall site
either rejects or starts the real success continuation. The accepted decision
keeps memory across the kernel's descriptor update and return phase change.
From that state's actual registers and store, the callback returns zero. -/
theorem pendingResult {K : Knows} {L : Lifting image K} (c : Call) {x : VM.State image} {tid : Tid} {v : Regs}
    (s : List (Frame KernelData))
    (agree : Agrees L x) (pending : PendingCall x tid "__stdio_close" 2 3 s v)
    (quiet : CurrentQuiet x.machine.external) (nr : callNumber v = 3)
    (ready : CloseReady x.machine.external (callArguments v))
    {fd : BitVec 32} {target : OpenTarget} (arg : (callArguments v).arg1.setWidth 32 = fd)
    (live : DescriptorIs x.machine.external fd.toNat target)
    (handler : ¬HandlerAt x.machine.external tid 0x40ef1f) (answers : List Answer)
    (stack : word v 4 = c.rsp-8) (callees : CalleeSavedKept c.args v)
    (rd : Readable x.machine.external (c.rsp-16) 8) (wr : Writable code x.machine.external (c.rsp-16) 8)
    (ret : Readable x.machine.external c.rsp 8) (tag : memLoad x.machine.external c.rsp 64 = c.ret)
    (low : c.ret.toNat < Memory.userLimit) (apart : Apart x.machine.external c.rsp 8 (c.rsp-16) 8) :
    (linuxUserVM image K).step x (.reply answers) = .reject ∨
    ∃ k scope z, CloseOutcome x.machine.external (callArguments v) 0 k ∧ ReturnedRegs v 0 scope ∧
      CallReturns L x answers tid "__stdio_close" 3 s (Fn.__stdio_close.b3 place___stdio_close) k scope z ∧
      z.machine.external.currentFileTable? = x.machine.external.currentFileTable?.map (·.erase fd.toNat) ∧
      z.machine.external.ttys = x.machine.external.ttys ∧ z.machine.external.fileSystem = x.machine.external.fileSystem ∧
      z.machine.external.currentSpace? = x.machine.external.currentSpace? ∧
      z.machine.external.backing = x.machine.external.backing ∧
      ∃ o, ExecWithin image 19 (block 3 Fn.__stdio_close.b3 scope z.machine.external []) o ∧
        c.Returns o ∧ word o.values 0 = 0 ∧ o.store = replyStore c z.machine.external := by
  have represented : DescriptorIs x.machine.external ((callArguments v).arg1.setWidth 32).toNat target := arg ▸ live
  rcases pending.reply_close_every agree quiet nr ready lookup (by rfl) resumeAddress handler answers with
    bad | ⟨raw,k,out,scope,z,regs,returned⟩
  · exact Or.inl bad
  · have val := live_result represented out
    subst raw
    have keep := KernelStep.returned_keeps regs
    have zero : word scope 0 = 0 := congrArg (Value.get 64) regs.1
    have success : ¬Musl.ErrorResult (word scope 0) := by rw [zero]; decide
    obtain ⟨cur,tasks,spaces,backing⟩ := out.kept ready.kvm
    have current : k.currentSpace? = x.machine.external.currentSpace? := by
      have table : k.task? = x.machine.external.task? := by
        funext t; unfold KernelData.task?; rw [tasks]
      simp only [KernelData.currentSpace?,KernelData.currentTask?,KernelData.space?,cur,table,spaces]
    obtain ⟨phaseSpace,phaseBytes⟩ := returned.store.memory (cur.trans pending.current)
    have space := phaseSpace.trans current
    have bytes := phaseBytes.trans backing
    have view : Memory.space z.machine.external = Memory.space x.machine.external := congrArg (·.getD {}) space
    have readable {p : Ptr} {n : Nat} (r : Readable x.machine.external p n) : Readable z.machine.external p n :=
      ⟨r.1,Accessible.of_space' view r.2⟩
    have room : ReplyReady c scope z.machine.external := by
      refine ⟨(congrArg (Value.get 64) keep.2.1).trans stack,?_,readable rd,?_,readable ret,
        (Musl.memLoad_of_memory space bytes c.rsp 64).trans tag,low,Apart.of_space' view apart,
        fun bad => (success bad).elim,fun bad => (success bad).elim⟩
      · exact callees.trans ⟨congrArg (Value.get 64) keep.1,congrArg (Value.get 64) keep.2.2.1,
          congrArg (Value.get 64) keep.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.1,
          congrArg (Value.get 64) keep.2.2.2.2.2.1,congrArg (Value.get 64) keep.2.2.2.2.2.2.1,keep.2.2.2.2.2.2.2⟩
      · exact ⟨wr.1,Accessible.of_space' view wr.2.1,fun a ha => Apart.of_space' view (wr.2.2 a ha)⟩
    obtain ⟨o,path,abi,result,_,_,store⟩ := reply c scope z.machine.external room
    have table := (phase_table returned.store (cur.trans pending.current)).trans (erased ready out)
    rw [arg] at table
    have resources := close_outcome_resources ready.kvm out
    have tty := (congrArg KernelData.ttys returned.store.eq_tasks).trans resources.2.2
    have files := (congrArg KernelData.fileSystem returned.store.eq_tasks).trans resources.2.1
    exact Or.inr ⟨k,scope,z,out,regs,returned,table,tty,files,space,bytes,o,path,abi,
      by rw [result,ite_eq_right success,zero],store success⟩


theorem pending_return {K : Knows} {L : Lifting image K} (c : Call) {x : VM.State image} {tid : Tid} {v : Regs}
    (s : List (Frame KernelData))
    (agree : Agrees L x) (pending : PendingCall x tid "__stdio_close" 2 3 s v)
    (quiet : CurrentQuiet x.machine.external) (nr : callNumber v = 3)
    (ready : CloseReady x.machine.external (callArguments v))
    {fd : BitVec 32} {target : OpenTarget} (arg : (callArguments v).arg1.setWidth 32 = fd)
    (live : DescriptorIs x.machine.external fd.toNat target)
    (handler : ¬HandlerAt x.machine.external tid 0x40ef1f) (answers : List Answer)
    (stack : word v 4 = c.rsp-8) (callees : CalleeSavedKept c.args v)
    (rd : Readable x.machine.external (c.rsp-16) 8) (wr : Writable code x.machine.external (c.rsp-16) 8)
    (ret : Readable x.machine.external c.rsp 8) (tag : memLoad x.machine.external c.rsp 64 = c.ret)
    (low : c.ret.toNat < Memory.userLimit) (apart : Apart x.machine.external c.rsp 8 (c.rsp-16) 8) :
    (linuxUserVM image K).step x (.reply answers) = .reject ∨
    ∃ k scope z, CloseOutcome x.machine.external (callArguments v) 0 k ∧ ReturnedRegs v 0 scope ∧
      CallReturns L x answers tid "__stdio_close" 3 s (Fn.__stdio_close.b3 place___stdio_close) k scope z ∧
      z.machine.external.currentFileTable? = x.machine.external.currentFileTable?.map (·.erase fd.toNat) ∧
      z.machine.external.ttys = x.machine.external.ttys ∧ z.machine.external.fileSystem = x.machine.external.fileSystem ∧
      z.machine.external.currentSpace? = x.machine.external.currentSpace? ∧
      z.machine.external.backing = x.machine.external.backing ∧
      ∃ o, (∃ n u, n ≤ 19 ∧ StepsN image n (block 3 Fn.__stdio_close.b3 scope z.machine.external s) u ∧
        u.step image = Thread.ret image s o) ∧
        c.Returns o ∧ word o.values 0 = 0 ∧ o.store = replyStore c z.machine.external := by
  rcases pendingResult c s agree pending quiet nr ready arg live handler answers stack callees rd wr ret tag low apart with
    no|⟨k,scope,z,out,regs,resume,table,tty,files,space,bytes,o,path,abi,zero,store⟩
  · exact .inl no
  · exact .inr ⟨k,scope,z,out,regs,resume,table,tty,files,space,bytes,o,path.under rfl s,abi,zero,store⟩

set_option maxRecDepth 8192 in
theorem syscallSite :
    SysCall image "__stdio_close" (Fn.__stdio_close.ir place___stdio_close) 2 3 := by
  let e : Entry KernelData := ⟨Fn.__stdio_close.fn,place___stdio_close⟩
  have found : image.entry "__stdio_close" = some e :=
    Image.ofList_entry (code := code) namesNodup (e := e)
      (i := entries.findIdx (fun entry => entry.fn.name == "__stdio_close")) rfl
  exact ⟨lookup,⟨rfl,_,rfl,rfl⟩,0x40ef1d,Image.blockAddr_of_entry found 2,Image.blockAddr_of_entry found 3⟩

theorem capture {regs v : Regs} (live : ∀ i (hi : i<Reg.count), Live (Fn.__stdio_close.live 2) i → v[i]=regs[i]) :
    (callArguments v).arg1=(callArguments regs).arg1 ∧ word v 4=word regs 4 ∧ CalleeSavedKept regs v ∧ v[22]=regs[22] := by
  have same (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__stdio_close.live 2) i) := live i hi h
  have ctrl := savedControls_of_eq (congrArg (Value.get 64) (same 53 (by decide) (by decide)))
    (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
      (same 39 (by decide) (by decide)))
  have k : CalleeSavedKept regs v :=
    ⟨congrArg (Value.get 64) (same 3 (by decide) (by decide)),congrArg (Value.get 64) (same 5 (by decide) (by decide)),
      congrArg (Value.get 64) (same 12 (by decide) (by decide)),congrArg (Value.get 64) (same 13 (by decide) (by decide)),
      congrArg (Value.get 64) (same 14 (by decide) (by decide)),congrArg (Value.get 64) (same 15 (by decide) (by decide)),ctrl⟩
  exact ⟨congrArg (Value.get 64) (same 7 (by decide) (by decide)),
    congrArg (Value.get 64) (same 4 (by decide) (by decide)),k,same 22 (by decide) (by decide)⟩

/-- The release syscall instruction on any VM run decision captures the
descriptor, RSP and System V callee-saved state that the close prefix proved. -/
theorem run_request (G : Image.Instrs engineMachine image) {x : VM.State image} {tid : Tid} {c : Call}
    {th : Thread KernelData} {regs : Regs} {m : KernelData} {s : List (Frame KernelData)}
    (agree : Agrees G.lifting x) (running : Running x tid th)
    (kernel : th.blockStep image = .kernel regs m (.block "__stdio_close" 2 3 s))
    (nr : callNumber regs = 3) (stack : word regs 4 = c.rsp-8) (kept : CalleeSavedKept c.args regs)
    (inputs : StepInputs) :
    ∃ y v, (linuxUserVM image G.knows).step x (.run inputs) = .next y [] ∧ Agrees G.lifting y ∧
      PhaseChanged x.machine.external y.machine.external tid ∧ PendingCall y tid "__stdio_close" 2 3 s v ∧
      callNumber v = 3 ∧ (callArguments v).arg1 = (callArguments regs).arg1 ∧
      word v 4 = c.rsp-8 ∧ CalleeSavedKept c.args v := by
  obtain ⟨y,step,agree',phase,v,pending,num,live⟩ :=
    agree.run_call G running (KernelStep.instruction syscallSite kernel) syscallSite inputs
  obtain ⟨fd,rsp,k,-⟩ := capture live
  exact ⟨y,v,step,agree',phase,pending,num.trans nr,fd,rsp.trans stack,kept.trans k⟩


end ProvableZdr.Llama2c.Musl.Stdio.Close
