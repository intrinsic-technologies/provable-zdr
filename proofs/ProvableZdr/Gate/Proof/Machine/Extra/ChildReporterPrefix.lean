import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupDispatch
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerSource
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerWait

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86Proofs Census X86 X86.Helpers X86.UserProcess

private abbrev markerBeforeIssue : List Nat := [0x405db8,0x405dc0,0x405dc8,0x405dcd,0x400160,0x400163,0x400166,0x400169]
private abbrev markerPcs := 0x40016e :: markerBeforeIssue
private def markerStack (pc : Nat) : BitVec 64 := if pc < 0x405db8 then 0x4479c8 else 0x4479d0

private structure MarkerState (h : List Edge) (s : KernelState) (tid : Tid) : Prop where
  mem : ForkMemory s tid
  ready : ReadyToStepAt 0 true s
  setup : VM.SyscallSetup s
  stack : stackPtr s = markerStack s.RIP.toNat
  pos : s.RIP.toNat ∈ markerPcs
  saved : ∃ ph, SavedAt h s tid ph

private theorem MarkerState.store_access {h s tid} (st : MarkerState h s tid) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = 0x405db8) : (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat + 1 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (s.regValue .rsp + 0x1e0) 1 := by
  have sp : s.regValue .rsp = 0x4479d0 := st.stack.trans (by rw [pc]; rfl)
  rw [sp]
  refine ⟨by decide,st.mem.access ref _ (.inr rfl) ?_⟩
  intro i bound
  have : i = 0 := by omega
  subst i; decide

private theorem MarkerState.call_access {h s tid} (st : MarkerState h s tid) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP = 0x405dcd) : pushAddr s = 0x4479c8 ∧ (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (pushAddr s) 8 := by
  have sp : pushAddr s = 0x4479c8 := by rw [pushAddr,st.stack,pc]; rfl
  rw [sp]
  refine ⟨rfl,by decide,st.mem.access ref _ (.inr rfl) ?_⟩
  have valid : ∀ j : Fin 8, Pid1BssAddress (0x4479c8 + j.val) := by decide +kernel
  exact fun i hi => valid ⟨_,hi⟩

private theorem MarkerState.operands {h s tid} (st : MarkerState h s tid) (ref : KernelData.UserExecution s.external tid) :
    RunOperandsAt h s tid := by
  obtain ⟨ph,pre,f,tail,p,cut,birth,live,walk,saved⟩ := st.saved
  have disjoint : ∀ n ∈ markerPcs, n ≠ 0x404444 ∧ (∀ k ∈ [DupCall.input,.stdout,.stderr], n ≠ k.pc.toNat ∧ n ≠ k.signPc.toNat) ∧
      (postBody? n).isSome = false ∧ (postCall? (BitVec.ofNat 64 n)).isSome = false ∧
      n ≠ 0x4046b6 ∧ n ∉ statusLoadPredecessors ∧ ((reporterCall? (BitVec.ofNat 64 n)).isSome = true → n = 0x405dcd) := by decide +kernel
  obtain ⟨flag,dup,body,push,jump,status,call⟩ := disjoint _ st.pos
  have ip : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
  rw [ip] at push call
  refine ⟨pre,f,tail,p,ph,cut,birth,live,walk,fun _ _ _ => st.setup,fun _ => saved.dupNumber,
    saved.serviceNumbers,saved.reporterFd,saved.reporterReturn,saved.markerArgs,saved.markerByte,
    fun h => (flag (congrArg BitVec.toNat h)).elim,?_,?_,?_,?_
    ⟩
  · intro k hit; exact ((dup k (by cases k <;> simp)).1 (congrArg BitVec.toNat hit)).elim
  · intro k hit; exact ((dup k (by cases k <;> simp)).2 (congrArg BitVec.toNat hit)).elim
  · refine ⟨?_,fun hit => by rw [push] at hit; contradiction,fun hit => (jump (congrArg BitVec.toNat hit)).elim⟩
    intro site hit; rw [hit] at body; contradiction
  · exact ⟨fun h => (status h).elim,st.store_access ref,fun hit => (st.call_access ref (BitVec.toNat_inj.mp (call hit))).2⟩

private theorem MarkerState.next_saved {h s u tid w i es} (st : MarkerState h s tid) (inv : Invariant installed h s w)
    (past : ForkSources h) (ref : KernelData.UserExecution s.external tid) (gate : childExecutable s tid ≠ some 4)
    (step : Engine.step P s (.run i) = .next u es) : ∃ ph, SavedAt (h ++ [⟨s,.run i,u,es⟩]) u tid ph := by
  have machines : ∀ e ∈ h, MachineInv e.before := by
    intro e mem; obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem; exact (past cut).1
  obtain ⟨v,ph,run,saved⟩ := prepared_run_saved inv machines ref (user_execution_lookup ref) gate
    (st.mem ref.task (TaskAt.lookup ref.toTaskAt)).1 (ReadyToStepAt.of_inputs st.ready) (st.operands ref)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  exact ⟨ph,saved⟩

private theorem MarkerState.run_cpu {h s u tid i es} (st : MarkerState h s tid) (ref : KernelData.UserExecution s.external tid)
    (before : s.RIP.toNat ∈ markerBeforeIssue)
    (step : Engine.step P s (.run i) = .next u es) : ForkMemory u tid ∧ ReadyToStepAt 0 true u ∧ VM.SyscallSetup u ∧
      stackPtr u = markerStack u.RIP.toNat ∧ u.RIP.toNat ∈ markerPcs ∧ Bridge.Ordinary tid s i u := by
  have image := (st.mem ref.task (TaskAt.lookup ref.toTaskAt)).1
  have code := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have ready : ReadyToStepAt i.tsc i.pageFaultPresent s := ReadyToStepAt.of_inputs st.ready
  have user := user_execution_lookup ref
  have simple (row : FastEffectSite) (pc : s.RIP = row.pc) (dst : BitVec 64) (guard : row.pre (attemptState s i.bits))
      (target : (row.effect (attemptState s i.bits)).rip = dst)
      (ext : (applyWrites s (row.effect (attemptState s i.bits)).writes).external = s.external)
      (rsp : effectKeepsRsp (row.effect (attemptState s i.bits)) = true) (sp : markerStack row.pc.toNat = markerStack dst.toNat)
      (pos : dst.toNat ∈ markerPcs) : ForkMemory u tid ∧ ReadyToStepAt 0 true u ∧ VM.SyscallSetup u ∧
        stackPtr u = markerStack u.RIP.toNat ∧ u.RIP.toNat ∈ markerPcs ∧ Bridge.Ordinary tid s i u := by
    obtain ⟨v,run,next,held,vm⟩ := census_run row ref user image i ready pc guard
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have same := vm.trans ext
    have ip := held.rip.trans target
    have saved : stackPtr u = stackPtr s := held.agrees.agree (.reg 4) (not_mem_components_rsp_of_keeps rsp) rfl
    have control := setup_census ref code ready st.setup run row pc guard
    exact ⟨by simpa only [ForkMemory,same] using st.mem,ReadyToStepAt.of_inputs next,control.1,by rw [ip]; exact saved.trans (st.stack.trans (pc ▸ sp)),ip ▸ pos,control.2.1⟩
  simp only [markerBeforeIssue,List.mem_cons,List.not_mem_nil,or_false] at before
  rcases before with store | lea | len | push | r10 | r8 | r9 | nr
  · have row := F4011a0P19.row405db8
    have pc : s.RIP = 0x405db8 := BitVec.toNat_inj.mp store
    obtain ⟨bound,write⟩ := st.store_access ref store
    have low : (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat + 1 ≤ LinuxUserProofs.Memory.userLimit := by
      unfold AddressSpace.userAddressLimit BackingStore.pageSize at bound
      unfold LinuxUserProofs.Memory.userLimit; omega
    have guard := (forAllInputs_dataStorePre (addr := fun s => s.regValue .rsp + (0x1e0 : BitVec 64)) (len := 1)
      (s := attemptState s i.bits) pc).mpr ⟨low,write⟩
    obtain ⟨v,run,next,held,ext⟩ := census_run F4011a0P19.row405db8 ref user image i ready pc guard
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have slot : s.regValue .rsp = 0x4479d0 := st.stack.trans (by rw [store]; rfl)
    have mem : u.external = X86Proofs.memStore s.external (0x447bb0 : BitVec 64) ((s.regValue .rbp).setWidth 8) := by
      simp only [F4011a0P19.row405db8,FastEffectSite.ofPhaseRspStore,movM8R8Effect,storeEffect,
        applyWrites,List.foldl_cons,List.foldl_nil,Write.apply,Operand.write] at ext
      let mode := AddrMode.sib 4 none 0 (.d32 0x1e0)
      have addr (next : BitVec 64) : mode.addr (attemptState s i.bits) next = 0x447bb0 := by
        calc
          _ = (0x4479d0 : BitVec 64) + (Disp.d32 0x1e0).value :=
            (privconst% ProvableZdr.Gate.Census.FastSite ProvableZdr.Gate.Proof.Census.addrMode_rsp_eval)
              mode next _ (.inl rfl) (attemptState s i.bits) slot
          _ = _ := by decide +kernel
      change u.external = X86Proofs.memStore s.external (mode.addr _ _) ((s.regValue .rbp).setWidth 8) at ext
      rwa [addr] at ext
    have kept : ForkMemory u tid := st.mem.word ref (by
      intro j bound
      have : j = 0 := by omega
      subst j; decide) mem
    have keep : stackPtr u = stackPtr s := held.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [Component.mem _ _,.rip]; simp) rfl
    have ip : u.RIP = 0x405dc0 := held.rip
    have control := setup_census ref code ready st.setup run F4011a0P19.row405db8 pc guard
    exact ⟨kept,ReadyToStepAt.of_inputs next,control.1,
      by rw [ip]; exact keep.trans slot,by rw [ip]; decide,control.2.1⟩
  · exact simple F4011a0P19.row405dc0 (BitVec.toNat_inj.mp lea) 0x405dc8 (BitVec.toNat_inj.mp lea) rfl rfl rfl rfl (by decide)
  · exact simple F4011a0P19.row405dc8 (BitVec.toNat_inj.mp len) 0x405dcd (BitVec.toNat_inj.mp len) rfl rfl rfl rfl (by decide)
  · let site : ReporterCall 0x405dcd := (reporterCall? 0x405dcd).get (by decide)
    have pc : s.RIP = 0x405dcd := BitVec.toNat_inj.mp push
    obtain ⟨slot,bound,write⟩ := st.call_access ref pc
    obtain ⟨v,run,target,sp,store,next,_,_⟩ := child_call_rel32 ref user image i ready pc site.text site.allowed
      (site.target ▸ site.low) bound write
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have memory := st.mem.word ref (addr := pushAddr s) (value := (0x405dd2 : BitVec 64)) (by
      rw [slot]
      have inside : ∀ j : Fin 8, Pid1BssAddress (((0x4479c8 : BitVec 64) + BitVec.ofNat 64 j.val).toNat) := by decide +kernel
      exact fun j lt => inside ⟨j,lt⟩) store
    have control := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildForkControl ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_effect) ref code ready st.setup run pc site.text site.allowed (by simp [encodeCallRel32,immBytes])
      (StepEffectAt.of_models (fun eq => call_rel32_effect_step_data 0x405dcd site.disp (eq ▸ (site.target ▸ site.low))) _ _)
      ((forAllInputs_dataStorePre (addr := pushAddr) (len := 8) (s := attemptState s i.bits) pc).mpr
        ⟨by change (pushAddr s).toNat + 8 ≤ _; rw [slot]; decide,write⟩)
    have ip : u.RIP = 0x400160 := target.trans site.target
    exact ⟨memory,ReadyToStepAt.of_inputs next,control.1,by rw [ip]; exact sp.trans slot,by rw [ip]; decide,control.2.1⟩
  · exact simple (locatedSite F400160.row400160) (BitVec.toNat_inj.mp r10) 0x400163 (BitVec.toNat_inj.mp r10) rfl rfl rfl rfl (by decide)
  · exact simple (locatedSite F400160.row400163) (BitVec.toNat_inj.mp r8) 0x400166 (BitVec.toNat_inj.mp r8) rfl rfl rfl rfl (by decide)
  · exact simple (locatedSite F400160.row400166) (BitVec.toNat_inj.mp r9) 0x400169 (BitVec.toNat_inj.mp r9) rfl rfl rfl rfl (by decide)
  · exact simple (locatedSite F400160.row400169) (BitVec.toNat_inj.mp nr) 0x40016e (BitVec.toNat_inj.mp nr) rfl rfl rfl rfl (by decide)

private theorem SavedAt.peer {h e tid ph} (arch : SavedAt h e.before tid ph)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (index : outstandingChild (h ++ [e]) = outstandingChild h)
    (carry : ∀ p, Holds rules tid p ph e.before → Changes tid ph e ph ∧ Holds rules tid p ph e.after)
    (context : taskResume? e.after tid = taskResume? e.before tid)
    (bytes : ∀ a, taskByte e.after tid a = taskByte e.before tid a) : SavedAt (h ++ [e]) e.after tid ph := by
  have tracked := index.trans arch.record.index
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,saved⟩ := arch
  obtain ⟨change,row⟩ := carry p walk.last
  refine ⟨pre,f,tail ++ [e],p,by simp [cut],birth,?_,walk.step step change row,saved.of_saved context bytes⟩
  intro j bound
  by_cases early : j ≤ tail.length
  · simpa only [List.take_append_of_le_length early] using live j early
  · have full : j = (tail ++ [e]).length := by simp at bound ⊢; omega
    rw [full,List.take_length]
    simpa [cut] using tracked

/-- A negative result reached the reporter through the actual dup2 walk.
Follow the byte store, the write arguments, and the shared write wrapper. -/
inductive MarkerPrefix (tid : Tid) : List Edge → KernelState → Prop where
  | load {h s u i es} : DupDispatch tid h s → KernelData.UserExecution s.external tid →
      childExecutable s tid ≠ some 4 → s.RIP = 0x405db1 → MarkerPrefix tid (h ++ [⟨s,.run i,u,es⟩]) u
  | run {h s u i es} : MarkerPrefix tid h s → KernelData.UserExecution s.external tid → childExecutable s tid ≠ some 4 →
      s.RIP.toNat ≠ 0x40016e → MarkerPrefix tid (h ++ [⟨s,.run i,u,es⟩]) u
  | current {h s u pick es} : MarkerPrefix tid h s → s.external.current = some pick →
      MarkerPrefix tid (h ++ [⟨s,.schedule pick,u,es⟩]) u
  | network {h s u id event es} : MarkerPrefix tid h s → MarkerPrefix tid (h ++ [⟨s,.network id event,u,es⟩]) u

private theorem MarkerPrefix.state {h s w tid} (span : MarkerPrefix tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) : MarkerState h s tid := by
  induction span generalizing w with
  | @load h s u i es span ref gate pc =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨_,src,past⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildDupDispatch
      ProvableZdr.Gate.Proof.Extra.ChildTrack.forkSource_snoc) inv prior
    have track := (prior (pre := h) (e := e) (tail := []) rfl).2.2.2.1
    obtain ⟨mem,ready,setup,sp,ip,saved⟩ := span.reporter_load other src past track ref gate pc (last_segment inv.reached).1
    exact ⟨mem,ready,setup,by rw [ip]; exact sp,by rw [ip]; decide,saved⟩
  | @run h s u i es before ref gate notSys ih =>
    obtain ⟨_,src,past⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildDupDispatch
      ProvableZdr.Gate.Proof.Extra.ChildTrack.forkSource_snoc) inv prior
    have old := ih src past
    have step : Engine.step P s (.run i) = .next u es := (last_segment inv.reached).1
    obtain ⟨mem,ready,setup,sp,pos,_⟩ := old.run_cpu ref ((List.mem_cons.mp old.pos).resolve_left notSys) step
    exact ⟨mem,ready,setup,sp,pos,old.next_saved src past ref gate step⟩
  | @current h s u picked es before on ih =>
    obtain ⟨_,src,past⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildDupDispatch
      ProvableZdr.Gate.Proof.Extra.ChildTrack.forkSource_snoc) inv prior
    obtain ⟨mem,ready,setup,sp,pos,ph,saved⟩ := ih src past
    have step : Engine.step P s (.schedule picked) = .next u es := (last_segment inv.reached).1
    obtain ⟨state,events⟩ := Procs.schedule_current_identity on step
    subst u; subst es
    let e : Edge := ⟨s,.schedule picked,s,[]⟩
    refine ⟨mem,ready,setup,sp,pos,ph,saved.peer (e := e) step (outstandingChild_snoc h e) ?_ rfl (fun _ => rfl)⟩
    intro p walk; refine ⟨?_,walk⟩
    cases ph <;> first | exact Or.inl rfl | rfl | exact walk.2
  | @network h s u id event es before ih =>
    obtain ⟨_,src,past⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildDupDispatch
      ProvableZdr.Gate.Proof.Extra.ChildTrack.forkSource_snoc) inv prior
    obtain ⟨mem,ready,setup,sp,pos,ph,saved⟩ := ih src past
    let e : Edge := ⟨s,.network id event,u,es⟩
    have step : Engine.step P s (.network id event) = .next u es := (last_segment inv.reached).1
    have cpu := congrArg (fun x : EngineProjection.EngineSocketView => {x.machine with external := u.external}) (EngineProjection.network_view step)
    change u = {s with external := u.external} at cpu
    have view := PeerView.network step tid
    exact ⟨mem.network step,cpu ▸ EngineProjection.ready_replaceKernel s u.external _ _ ready,cpu ▸ setup.external _,
      by rw [cpu]; exact sp,by rw [cpu]; exact pos,ph,saved.peer (e := e) step (outstandingChild_snoc h e)
        (fun p held => network_step held step) view.saved view.byte⟩

theorem MarkerPrefix.operands {h s w tid} (span : MarkerPrefix tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) (ref : KernelData.UserExecution s.external tid) (i : StepInputs) :
    VM.CodeInSpace Img.image s.external ref.task.space ∧ ReadyToStepAt i.tsc i.pageFaultPresent s ∧ RunOperandsAt h s tid := by
  have st := span.state other inv prior
  exact ⟨(st.mem ref.task (TaskAt.lookup ref.toTaskAt)).1,ReadyToStepAt.of_inputs st.ready,st.operands ref⟩

/-- Resolve the open description from the reporter's saved fd. A write that
parks retains that same description and the unchanged one-byte user range. -/
theorem MarkerWriteEntry.block_reason {s tid p entry answers result cpu} (pkt : MarkerWriteEntry s tid p entry)
    (selected : s.external.current = some tid) (small : p.statusFd < 2^32)
    (ran : Syscalls.execute s.external 1 (Engine.syscallArguments entry.context) answers cpu = .ok result)
    (blocked : result.outcome = .blocked) :
    ∃ id, descriptorId s tid p.statusFd = some id ∧ ∃ parked t e,
      result.kernel.current = some parked ∧ result.kernel.task? parked = some t ∧
      t.phase = .blocked e (.pipeWrite id (Engine.syscallArguments entry.context).arg2 1 0) := by
  obtain ⟨id,fd,opened⟩ := pkt.file
  refine ⟨id,fd,?_⟩
  cases task : s.external.task? tid with
  | none => simp [descriptorId,task] at fd
  | some t =>
    cases table : s.external.fileTable? t.fileTable with
    | none => simp [descriptorId,task,table] at fd
    | some files =>
      simp only [descriptorId,task,table,Option.bind_eq_bind,Option.bind_some] at fd
      cases slot : files.descriptors.get? p.statusFd with
      | none => rw [slot] at fd; contradiction
      | some desc =>
        rw [slot] at fd
        have target : desc.openFileId = id := Option.some.inj fd
        subst id
        let d : Syscalls.Files.DescriptorContext s.external files := ⟨p.statusFd,desc,Llama2c.pipeFile p.status 1,slot,opened⟩
        have lookup : s.external.currentFileTable? = some files := by
          simp [KernelData.currentFileTable?,KernelData.currentTask?,selected,task,table]
        have number : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = p.statusFd := by
          rw [BitVec.toNat_setWidth,pkt.fd,Nat.mod_eq_of_lt small]
        exact marker_dispatch_wait d number lookup (show d.openFile.target = .pipe p.status from rfl) pkt.count ran blocked

end ProvableZdr.Gate.Proof.Extra.ChildTrack
