import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkRun
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The raw dup2 handler only replaces descriptors and releases open files.
The caller, its address translation and every physical return-stack byte survive. -/
structure DupMemory (k u : KernelData) : Prop where
  tasks : u.tasks = k.tasks
  spaces : u.spaces = k.spaces
  backing : u.backing = k.backing
  processes : u.processes = k.processes
  host : u.hostFacts = k.hostFacts

private theorem dup_release_memory {k u : KernelData} {id es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE id = .ok (u,es)) : DupMemory k u := by
  have tables := Quiet.releaseChecked sockets ran
  have kept := KernelData.releaseOpenFileCheckedE_kept free ran
  exact ⟨kept.tasks,kept.spaces,kept.backing,tables.processes,tables.host⟩

theorem DupMemory.replaced {k u : KernelData} {src dst flag} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (placed : Installs.Replaced k u src dst flag) : DupMemory k u := by
  obtain ⟨tab,caller,d,_,_,_,rfl | ⟨fd,es,released⟩⟩ := placed
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · let mid := k.modifyFileTable caller.fileTable (·.insert dst ⟨d.entry.openFileId,flag⟩)
    have frame := dup_release_memory (k := mid) ⟨free.files,free.vms⟩ sockets released
    exact ⟨frame.tasks,frame.spaces,frame.backing,frame.processes,frame.host⟩

/-- The return slot and R14 in the saved pending entry select the same dup
stage as the installed descriptors. This excludes every post-dup wrapper. -/
theorem pending_dup_registers {s tid p j} (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 33) :
    call.entry.returnPoint.rip.toNat = 0x400192 ∧ (call.entry.context.get .r14).toNat = 5 ∧
      taskBytes s tid (call.entry.context.get .rsp).toNat (leBytes 8 (dup2Ret j.val)) := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  rcases held.1.1 r saved with ⟨bad,_⟩ | ⟨_,k,_,ip,g⟩ | ⟨_,region⟩
  · cases bad
  · have stage : j.val = k := g.2.2.2.2.2.2.2.2.2
    exact ⟨ip,g.2.2.2.2.2.2.2.1 rfl,stage ▸ g.2.2.2.2.2.2.2.2.1 _ rfl⟩
  · rcases region with ⟨bad,_⟩ | ⟨w,hw,_,_,_,⟨bad,_⟩ | ⟨_,_,num⟩⟩
    · cases bad
    · cases bad
    · have low := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.low32_of_number)
        (n := 33) (by decide) nr
      have off : ∀ w ∈ postWrappers, w.nr ≠ 33 := by decide
      exact (off w hw (num.symm.trans low)).elim

/-- A returned syscall installs the saved context before signal delivery.
This inversion also applies to an accepted return that immediately kills the child. -/
theorem returning_delivery {s u : KernelState} {tid r es v} (out : r.outcome = Syscalls.Outcome.returns v)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    ∃ caller : KernelData.PendingSyscall r.kernel tid,
      Engine.deliverSignals P (Engine.resumeSyscall {s with external := r.kernel} caller
        (Engine.returnFromSyscall caller.entry v)) tid r.events = .next u es := by
  unfold Engine.completeSyscall Rseq.guardTransition at done_
  split at done_
  case isFalse => cases done_
  simp only [out] at done_
  split at done_
  -- A returned restart code is one of two gaps (lean-x86 clone-restart split).
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  · cases h : r.kernel.pendingSyscall? tid with
    | none => simp [h] at done_
    | some caller => exact ⟨caller,by simpa only [h] using done_⟩

/-- Reinstalling the caller's completed context changes its phase and the
CPU registers, retaining its descriptor table and filesystem context. -/
theorem resumed_channels {s : KernelState} {k : KernelData} {tid p n v}
    (caller : KernelData.PendingSyscall k tid) (table : SetupTable {s with external := k} tid n)
    (channels : SetupChannels {s with external := k} tid p n) :
    let u := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry v)
    SetupTable u tid n ∧ SetupChannels u tid p n := by
  let u := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry v)
  let t := {caller.task with phase := .user}
  have found : k.task? tid = some caller.task := Option.get_mem caller.present
  have post : u.external.task? tid = some t := by simp [u,t,Engine.resumeSyscall,task?_setTask]
  obtain ⟨task,tab,fi,fo,a,b,input,output,atTask,lookups⟩ := table
  cases Option.some.inj (found.symm.trans atTask)
  obtain ⟨⟨task,fs,atTask,ctx,root⟩,inp,out,status,flag⟩ := channels
  cases Option.some.inj (found.symm.trans atTask)
  have file (n) : descriptorFile? u tid n = descriptorFile? {s with external := k} tid n := by
    simp only [descriptorFile?,post,found,Option.bind_eq_bind,Option.bind_some]
    rfl
  have clo (n) : descriptorCloexec u tid n = descriptorCloexec {s with external := k} tid n := by
    simp only [descriptorCloexec,post,found,Option.bind_eq_bind,Option.bind_some]
    rfl
  exact ⟨⟨t,tab,fi,fo,a,b,input,output,post,lookups⟩,
    ⟨t,fs,post,ctx,root⟩,(file _).trans inp,(file _).trans out,(file _).trans status,(clo _).trans flag⟩

/-- The continuation belongs to the issuing dup, even when a negative
return leaves its descriptor stage unchanged. -/
structure DupReturned (s : KernelState) (tid : Tid) (j n : Fin 4) : Prop where
  outputFd : ((Machine.ThreadContext.capture s).get .r14).toNat = 5
  returnWord : taskBytes s tid ((Machine.ThreadContext.capture s).get .rsp).toNat (leBytes 8 (dup2Ret j.val))
  result : (((Machine.ThreadContext.capture s).get .rax).msb = true ∧ n = j) ∨
    ((Machine.ThreadContext.capture s).get .rax = BitVec.ofNat 64 j.val ∧ n.val = j.val + 1)

/-- The child is poised at RET after the saved dup2 returns. Its signed
return determines whether this edge retains or increments the table stage. -/
private theorem resumed_dup {s : KernelState} {k : KernelData} {tid p j} {n : Fin 4}
    (old : Holds rules tid p (.setup j) s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 33) (caller : KernelData.PendingSyscall k tid)
    (frame : DupMemory s.external k) (v : BitVec 64) (small : j.val < 3)
    (stage : (v.msb = false → n.val = j.val + 1) ∧ (v.msb = true → n = j))
    (result : (v.msb = true ∧ n = j) ∨ (v = BitVec.ofNat 64 j.val ∧ n.val = j.val + 1))
    (table : SetupTable {s with external := k} tid n.val) (channels : SetupChannels {s with external := k} tid p n.val) :
    let u := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry v)
    Holds rules tid p (.setup n) u ∧ u.RIP.toNat = 0x400192 ∧ (Machine.ThreadContext.capture u).get .rax = v ∧
      DupReturned u tid j n := by
  let u := Engine.resumeSyscall {s with external := k} caller (Engine.returnFromSyscall caller.entry v)
  obtain ⟨_,found,issued⟩ := pendingSyscall_lookup call
  obtain ⟨sel,got,phase⟩ := pendingSyscall_lookup caller
  have eq : caller.task = call.task := Option.some.inj (got.symm.trans (by simpa only [KernelData.task?,frame.tasks] using found))
  have entry : caller.entry = call.entry := Task.Phase.syscall.inj (phase.symm.trans (eq ▸ issued))
  let t := {caller.task with phase := .user}
  have post : u.external.task? tid = some t := by simp [u,t,Engine.resumeSyscall,task?_setTask]
  have selected : u.external.current = some tid := sel
  have liveAt : taskResume? u tid = some (live u) := by
    simp [taskResume?,post,selected,t,live,Machine.ThreadContext.capture]
  obtain ⟨ip,r14,ret⟩ := pending_dup_registers old call nr
  have rip : u.RIP.toNat = 0x400192 := by
    change caller.entry.returnPoint.rip.toNat = _
    exact entry ▸ ip
  have reg (r : X86.Syntax.Reg) (ne : r.fin.val ≠ 0) : (Machine.ThreadContext.capture u).get r = call.entry.context.get r := by
    change ((caller.entry.context.set .rax v).get r) = _
    rw [entry]
    simp only [Machine.ThreadContext.get,Machine.ThreadContext.set]
    exact Vector.getElem_set_ne _ _ (by exact ne.symm)
  have rax : (Machine.ThreadContext.capture u).get .rax = v := Contracts.Attempt.complete_rax caller.entry v
  have bytes (a) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte,post,found,Option.bind_eq_bind,Option.bind_some]
    change (k.space? caller.task.space >>= _) = (s.external.space? call.task.space >>= _)
    have backing : u.external.backing = s.external.backing := frame.backing
    simp only [eq,KernelData.space?,frame.spaces,backing]
  have register14 := (congrArg BitVec.toNat (reg .r14 (by decide))).trans r14
  have word : taskBytes u tid ((Machine.ThreadContext.capture u).get .rsp).toNat (leBytes 8 (dup2Ret j.val)) := by
    rw [reg .rsp (by decide)]
    exact fun i hi => (bytes _).trans (ret i hi)
  let g : ArmRegs := {r14 := true,ret := some (dup2Ret j.val),result := true}
  have member : (0x400192,j.val,g) ∈ armRows := by
    have h : ∀ n ∈ ([0,1,2] : List Nat), (0x400192,n,({r14 := true,ret := some (dup2Ret n),result := true} : ArmRegs)) ∈ armRows := by decide +kernel
    exact h _ (by simp; omega)
  have regs : g.holds u tid (Machine.ThreadContext.capture u) j.val n.val := by
    refine ⟨nofun,fun _ => nofun,fun _ => nofun,nofun,nofun,fun _ => nofun,fun _ => nofun,fun _ => ?_,?_,?_⟩
    · exact register14
    · intro a ha
      cases Option.some.inj ha
      exact word
    · change (((Machine.ThreadContext.capture u).get .rax).msb = false → _) ∧ (((Machine.ThreadContext.capture u).get .rax).msb = true → _)
      rw [rax]
      exact ⟨stage.1,fun h => congrArg Fin.val (stage.2 h)⟩
  have pos : Position u tid p (.setup n) := by
    intro r hr
    cases Option.some.inj (liveAt.symm.trans hr)
    exact .inl ⟨rfl,_,member,rip.symm,regs⟩
  obtain ⟨table',c⟩ := resumed_channels (v := v) caller table channels
  refine ⟨⟨⟨pos,?_⟩,?_⟩,rip,rax,register14,word,by rwa [rax]⟩
  · intro _ other e w ht blocked
    cases Option.some.inj (post.symm.trans ht)
    cases blocked
  · intro r hr
    exact ⟨table',(pos r hr).imp_right (fun h => h.imp_right Or.inl),c.cwd,c.input,c.output,c.status,c.flag⟩

/-- Restoring the caller changes its phase to user while retaining process
identity, signal dispositions, and the group-leader census. -/
theorem resume_ready {s : KernelState} {k : KernelData} {tid} (caller : KernelData.PendingSyscall k tid)
    (ctx : Machine.ThreadContext) (ready : Files.DeliveryReady k) (leaders : Procs.TaskLeaders k) :
    let m := Engine.resumeSyscall {s with external := k} caller ctx
    Files.DeliveryReady m.external ∧ Procs.TaskLeaders m.external := by
  let m := Engine.resumeSyscall {s with external := k} caller ctx
  have found : k.task? tid = some caller.task := Option.get_mem caller.present
  have row (q : Tid) : (m.external.task? q).map Task.process = (k.task? q).map Task.process := by
    change ((k.setTask tid _).task? q).map Task.process = _
    rw [task?_setTask]
    split
    · subst q; rw [found]; rfl
    · rfl
  refine ⟨⟨ready.root,(row pid1).trans ready.init,ready.actions⟩,?_⟩
  intro q t hit
  obtain ⟨before,was,same⟩ := Option.map_eq_some_iff.mp ((row q).symm.trans (by rw [hit]; rfl))
  exact same.symm.trans (leaders q before was)

/-- A descriptor-only handler preserves the signal dispositions and task
leaders used to classify the delivery that follows context restoration. -/
private theorem resumed_delivery_ready {s : KernelState} {k : KernelData} {tid}
    (caller : KernelData.PendingSyscall k tid) (ctx : Machine.ThreadContext)
    (frame : DupMemory s.external k) (mi : MachineInv s) :
    let m := Engine.resumeSyscall {s with external := k} caller ctx
    Files.DeliveryReady m.external ∧ Procs.TaskLeaders m.external := by
  have old := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have prior : Files.DeliveryReady k :=
    ⟨frame.host ▸ old.root,by simpa only [KernelData.task?,frame.tasks] using old.init,
      fun q p hit sig => old.actions q p (by simpa only [KernelData.process?,frame.processes] using hit) sig⟩
  exact resume_ready caller ctx prior (mi.procs.choose_spec.leaders.of_tables frame.tasks)

/-- The real reply dispatches the saved dup2 and presents the restored
child to signal delivery. The pre-delivery row includes the observed return,
the actual descriptor stage, and the original task's signal and rseq flags. -/
theorem dup_reply_frame {s u : KernelState} {tid p j answers es} (mi : MachineInv s)
    (old : Holds rules tid p (.setup j) s) (statusHigh : 3 ≤ p.statusFd)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 33) (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ m events n, (∃ v, m = VM.returned s call.entry v m.external ∧
      m.external.spaces = s.external.spaces ∧ m.external.backing = s.external.backing) ∧
      Engine.deliverSignals P m tid events = .next u es ∧ Holds rules tid p (.setup n) m ∧
      Changes tid (.setup j) ⟨s,.reply answers,m,events⟩ (.setup n) ∧ m.RIP.toNat = 0x400192 ∧
      m.external.task? tid = some {call.task with phase := .user} ∧ m.external.current = some tid ∧ DupReturned m tid j n ∧ Files.DeliveryReady m.external ∧ Procs.TaskLeaders m.external := by
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow] at step
  cases dispatched : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error stop => rw [dispatched] at step; cases stop <;> contradiction
  | ok r =>
    rw [dispatched] at step
    obtain ⟨small,src,dst,table,channels⟩ := pending_dup_stage old call nr
    obtain ⟨v,out,effect⟩ := dup2_dispatch_result mi.pid1.noKvm mi.sockets small src dst (nr ▸ dispatched)
    obtain ⟨caller,deliver⟩ := returning_delivery out step
    let m := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry v)
    have finish (n : Fin 4) (frame : DupMemory s.external r.kernel)
        (stage : (v.msb = false → n.val = j.val + 1) ∧ (v.msb = true → n = j))
        (t : SetupTable {s with external := r.kernel} tid n.val) (c : SetupChannels {s with external := r.kernel} tid p n.val)
        (result : (v.msb = true ∧ n = j) ∨ (v = BitVec.ofNat 64 j.val ∧ n.val = j.val + 1))
        (obs : n = j ∨ (n.val = j.val + 1 ∧ v.toInt = Int.ofNat j.val)) :
        ∃ m events n, (∃ v, m = VM.returned s call.entry v m.external ∧
      m.external.spaces = s.external.spaces ∧ m.external.backing = s.external.backing) ∧
      Engine.deliverSignals P m tid events = .next u es ∧ Holds rules tid p (.setup n) m ∧
          Changes tid (.setup j) ⟨s,.reply answers,m,events⟩ (.setup n) ∧ m.RIP.toNat = 0x400192 ∧
          m.external.task? tid = some {call.task with phase := .user} ∧ m.external.current = some tid ∧ DupReturned m tid j n ∧ Files.DeliveryReady m.external ∧ Procs.TaskLeaders m.external := by
      obtain ⟨held,rip,rax,returned⟩ := resumed_dup old call nr caller frame v small stage result t c
      have eq : caller.task = call.task := Option.some.inj ((Option.get_mem caller.present).symm.trans
        (by simpa only [KernelData.task?,frame.tasks] using (pendingSyscall_lookup call).2.1))
      have task : m.external.task? tid = some {call.task with phase := .user} := by
        simp [m,Engine.resumeSyscall,task?_setTask,eq]
      have entry : caller.entry = call.entry := Task.Phase.syscall.inj
        ((pendingSyscall_lookup caller).2.2.symm.trans (eq ▸ (pendingSyscall_lookup call).2.2))
      have restore : m = VM.returned s call.entry v m.external := by
        change VM.returned s caller.entry v m.external = _
        rw [entry]
      refine ⟨m,r.events,n,⟨v,restore,frame.spaces,frame.backing⟩,deliver,held,?_,rip,task,
        caller.selected,returned,resumed_delivery_ready caller _ frame mi⟩
      rcases obs with stay | ⟨inc,value⟩
      · exact .inl stay
      · refine .inr ⟨inc,_,?_,src,dst⟩
        change (Edge.mk s (.reply answers) m r.events).call = _
        simp [Edge.call,call.selected,pending,nr,task,show (Machine.ThreadContext.capture m).get .rax = v from rax,value]
    rcases effect with ⟨negative,same⟩ | ⟨value,placed⟩
    · apply finish j (same ▸ ⟨rfl,rfl,rfl,rfl,rfl⟩) ⟨by simp [negative],fun _ => rfl⟩
      · simpa only [same] using table
      · simpa only [same] using channels
      · exact .inl ⟨negative,rfl⟩
      · exact .inl rfl
    · let n : Fin 4 := ⟨j.val + 1,by omega⟩
      have ord : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      have pos : v.msb = false ∧ v.toInt = Int.ofNat j.val := by
        rw [value]; rcases ord with a | a | a <;> rw [a] <;> decide
      exact finish n (.replaced mi.pid1.noKvm mi.sockets placed) ⟨fun _ => rfl,by simp [pos.1]⟩
        (setupTable_replaced table small call.selected mi.pid1.noKvm mi.sockets placed)
        (channels.replaced small statusHigh call.selected mi.pid1.noKvm mi.sockets placed) (.inr ⟨value,rfl⟩) (.inr ⟨rfl,pos.2⟩)

theorem dup_reply_delivery {s u : KernelState} {tid p j answers es} (mi : MachineInv s)
    (old : Holds rules tid p (.setup j) s) (statusHigh : 3 ≤ p.statusFd)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 33) (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ m events n, Engine.deliverSignals P m tid events = .next u es ∧ Holds rules tid p (.setup n) m ∧
      Changes tid (.setup j) ⟨s,.reply answers,m,events⟩ (.setup n) ∧ m.RIP.toNat = 0x400192 ∧
      m.external.task? tid = some {call.task with phase := .user} ∧ m.external.current = some tid ∧ DupReturned m tid j n ∧ Files.DeliveryReady m.external ∧ Procs.TaskLeaders m.external := by
  obtain ⟨m,events,n,_,rest⟩ := dup_reply_frame mi old statusHigh pending nr step
  exact ⟨m,events,n,rest⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
