import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameArchive
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterOperands

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup Sub.ChildExecPath

/-- The same physical frame is available when a setup instruction branches into the
reporter, whether the branch followed a failed dup2 or one of the post-body calls. -/
theorem reporter_entry_run {s u : KernelState} {tid p j i es} (old : SetupFrame s tid p)
    (mi : MachineInv s) (held : Holds rules tid p (.setup j) s) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (small : p.statusFd < 8) :
    ForkMemory u tid ∧ ChildProcessor u tid ∧ (∀ r, taskResume? u tid = some r → r.ctx.get .rsp = setupSp r.pc) ∧
      SessionFrame u tid p ∧ SavedOperands u tid p := by
  have path := old.path.child_run mi held owner step
  obtain ⟨session, saved⟩ := old.session.self_run_saved old.path owner step held old.saved small
  exact ⟨path.storage.memory, path.cpu, fun r hr => (path.stack r hr).1, session, saved⟩

namespace ReporterStep

/-- The register, memory and processor facts preserved alongside the reporter's wrapper operands. -/
structure Frame (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  memory : ForkMemory s tid
  cpu : ChildProcessor s tid
  stack : ∀ r, taskResume? s tid = some r → r.ctx.get .rsp = setupSp r.pc
  session : SessionFrame s tid p

private abbrev RunFrame (s u : KernelState) (tid : Tid) (p : AttemptChannels) : Prop :=
  Frame u tid p ∧ u.external.spaces = s.external.spaces

private theorem Frame.live {s u tid p back} {i : StepInputs} (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (tables : u.external = {s.external with backing := back})
    (memory : ForkMemory u tid) (ready : ReadyToStepAt i.tsc i.pageFaultPresent u) (setup : VM.SyscallSetup u)
    (stack : stackPtr u = setupSp u.RIP.toNat) (rbx : u.regValue .rbx = s.regValue .rbx) (word : StatusReads tid s u) :
    RunFrame s u tid p := by
  have shown := live_frame owner tables
  refine ⟨⟨memory, ChildProcessor.ordinary owner tables (i := i) ready setup, ?_, old.session.of_live owner shown rbx word⟩, by rw [tables]⟩
  intro r hr
  cases Option.some.inj (shown.symm.trans hr)
  exact stack

private theorem Frame.simple {s u tid p i es} (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (site : FastEffectSite) (pc : s.RIP = site.pc)
    (pre : site.pre (attemptState s i.bits))
    (noStore : (applyWrites s (site.effect (attemptState s i.bits)).writes).external = s.external)
    (apart : Component.reg 3 ∉ (site.effect (attemptState s i.bits)).components ∧
      Component.reg 4 ∉ (site.effect (attemptState s i.bits)).components)
    (stack : setupSp (site.effect (attemptState s i.bits)).rip.toNat = setupSp s.RIP.toNat) : RunFrame s u tid p := by
  have hit := TaskAt.lookup owner.toTaskAt
  obtain ⟨_, ran, ready, eff, applied⟩ := census_run site owner (user_execution_lookup owner)
    (old.memory _ hit).1 i (old.cpu.ready owner i) pc pre
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have same := applied.trans noStore
  apply old.live (i := i) owner (back := s.external.backing) same
    (fun t h => by simpa only [same] using old.memory t (same ▸ h)) ready
    ((old.cpu.cpu _ hit).2.of_fixedPart eff.agrees.rest) _ (eff.agrees.agree (.reg 3) apart.1 rfl) (.same same)
  have sp : stackPtr u = stackPtr s := eff.agrees.agree (.reg 4) apart.2 rfl
  rw [eff.rip, stack, sp]
  exact old.stack _ (resume_live owner)

private theorem reg_class {addr site} (member : addr ∈ failPcs) (found : reporterReg? addr = some site) :
    Component.reg 4 ∉ (site.row.effect default).components ∧ setupSp site.next.toNat = setupSp addr := by
  have table : ∀ a ∈ failPcs, (reporterReg? a).all (fun op =>
    decide (Component.reg 4 ∉ (op.row.effect default).components ∧ setupSp op.next.toNat = setupSp a)) = true := by
    decide +kernel
  have ok := table addr member
  rw [found] at ok
  exact of_decide_eq_true ok

private theorem reg_frame {s u tid p i es site} (atBody : s.RIP.toNat ∈ failPcs) (found : reporterReg? s.RIP.toNat = some site)
    (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : RunFrame s u tid p := by
  have pc := BitVec.toNat_inj.mp site.pc.symm
  apply old.simple owner step site.row pc (site.guard _ pc) (site.external _ _)
  · rw [site.fixed]
    exact ⟨site.base, (reg_class atBody found).1⟩
  · rw [site.fall]
    exact (reg_class atBody found).2

private theorem jump_stack {addr site} (found : reporterJump? addr = some site) :
    ∀ t : Bool, setupSp ((if t then site.form.target addr else addr + BitVec.ofNat 64 site.form.length) : BitVec 64).toNat =
      setupSp addr.toNat := by
  unfold reporterJump? at found
  split at found <;> cases found <;> decide +kernel

private theorem jump_frame {s u tid p i es site} (found : reporterJump? s.RIP = some site) (old : Frame s tid p)
    (owner : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es) : RunFrame s u tid p := by
  have hit := TaskAt.lookup owner.toTaskAt
  have ready := old.cpu.ready owner i
  have image := (old.memory _ hit).1
  obtain ⟨_, ran, next, same, keep, ip⟩ := region_jump site.form owner (user_execution_lookup owner)
    image i ready rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have setup := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkJump
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.jump_control) site.form owner
    (VM.codeIn_of_space owner.selected hit rfl image) ready (old.cpu.cpu _ hit).2 step rfl site.checked
  apply old.live (i := i) owner (back := s.external.backing) same
    (fun t h => by simpa only [same] using old.memory t (same ▸ h)) next setup _ (keep 3) (.same same)
  rw [ip, jump_stack found]
  exact (keep 4).trans (old.stack _ (resume_live owner))

private theorem load_frame {s u tid p i es} (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x405db1) (small : p.statusFd < 8) : RunFrame s u tid p := by
  obtain ⟨base, bytes⟩ := old.session _ (resume_live owner)
  let word := BitVec.ofNat 32 p.statusFd
  have repr : word.toNat = p.statusFd := Nat.mod_eq_of_lt (by omega)
  have hit := TaskAt.lookup owner.toTaskAt
  have ready := old.cpu.ready owner i
  have data : taskBytes s tid 0x451094 (leBytes 4 word.toNat) := repr ▸ bytes
  have bx : s.regValue .rbx = 0x44e040 := BitVec.toNat_inj.mp base
  obtain ⟨_, ran, ip, same, next, _, keep⟩ := descriptor_load_step .status owner (user_execution_lookup owner)
    (old.memory _ hit).1 i ready pc bx word data
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have setup := setup_descriptor owner (VM.codeIn_of_space owner.selected hit rfl (old.memory _ hit).1)
    ready (old.cpu.cpu _ hit).2 step .status pc bx word data
  apply old.live (i := i) owner (back := s.external.backing) same
    (fun t h => by simpa only [same] using old.memory t (same ▸ h)) next setup.1 _ (keep 3 (by decide)) (.same same)
  have sp := old.stack _ (resume_live owner)
  change stackPtr s = setupSp s.RIP.toNat at sp
  rw [ip]
  rw [pc] at sp
  exact (keep 4 (by decide)).trans sp

set_option maxRecDepth 4096 in
private theorem store_frame {s u tid p i es} (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x405db8) : RunFrame s u tid p := by
  have hit := TaskAt.lookup owner.toTaskAt
  have sp : s.regValue .rsp = 0x4479d0 := (old.stack _ (resume_live owner)).trans (by change setupSp s.RIP.toNat = _; rw [pc]; rfl)
  have low : (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat + 1 ≤ LinuxUserProofs.Memory.userLimit := by rw [sp]; decide
  have write : Accessible .Memory_Write s.external (s.regValue .rsp + 0x1e0) 1 := by
    rw [sp]
    exact old.memory.access owner _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ n : Fin 1, Pid1BssAddress (0x447bb0 + n.val)) ⟨j,hj⟩)
  have guard := (forAllInputs_dataStorePre (addr := fun s => s.regValue .rsp + (0x1e0 : BitVec 64)) (len := 1)
    (s := attemptState s i.bits) pc).mpr ⟨low,write⟩
  obtain ⟨_, ran, next, eff, ext⟩ := census_run F4011a0P19.row405db8 owner (user_execution_lookup owner)
    (old.memory _ hit).1 i (old.cpu.ready owner i) pc guard
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let value := (s.regValue .rbp).setWidth 8
  have mem : u.external = memStore s.external (0x447bb0 : BitVec 64) value := by
    simp only [F4011a0P19.row405db8, FastEffectSite.ofPhaseRspStore, movM8R8Effect, storeEffect,
      applyWrites, List.foldl_cons, List.foldl_nil, Write.apply, Operand.write] at ext
    let mode := AddrMode.sib 4 none 0 (.d32 0x1e0)
    have addr (next : BitVec 64) : mode.addr (attemptState s i.bits) next = 0x447bb0 := by
      calc
        _ = (0x4479d0 : BitVec 64) + (Disp.d32 0x1e0).value :=
          (privconst% ProvableZdr.Gate.Census.FastSite ProvableZdr.Gate.Proof.Census.addrMode_rsp_eval)
            mode next _ (.inl rfl) (attemptState s i.bits) sp
        _ = _ := by decide +kernel
    change u.external = memStore s.external (mode.addr _ _) value at ext
    rwa [addr] at ext
  obtain ⟨_, back⟩ := memStore_kernel_eq s.external 0x447bb0 value
  have keep (r : BitVec 5) : u.GPR[gprIndex r] = s.GPR[gprIndex r] :=
    eff.agrees.agree (.reg r) (by change Component.reg r ∉ [Component.mem _ _,.rip]; simp) rfl
  have ip : u.RIP = 0x405dc0 := eff.rip
  refine old.live (i := i) owner (mem.trans back) (old.memory.word owner ?_ mem) next
    ((old.cpu.cpu _ hit).2.of_fixedPart eff.agrees.rest) ?_ (keep 3) ?_
  · intro j hj
    have eq : j = 0 := by omega
    subst j; decide
  · rw [ip]; exact (keep 4).trans sp
  · exact fun j => taskByte_word_apart value mem
      (fun n => (by decide +kernel : ∀ a : Fin 4, ∀ k : Fin 1,
        ((0x447bb0 : BitVec 64) + BitVec.ofNat 64 k.val).toNat % BackingStore.pageSize ≠
          (0x451094 + a.val) % BackingStore.pageSize) j n)

private theorem call_stack {addr site} (found : reporterCall? addr = some site) :
    setupSp addr.toNat = 0x4479d0 ∧ setupSp site.entry.toNat = 0x4479c8 := by
  unfold reporterCall? at found
  split at found <;> cases found <;> decide +kernel

private theorem call_frame {s u : KernelState} {tid p i es site} (found : reporterCall? s.RIP = some site) (old : Frame s tid p)
    (owner : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es) : RunFrame s u tid p := by
  have hit := TaskAt.lookup owner.toTaskAt
  have sp : stackPtr s = 0x4479d0 := (old.stack _ (resume_live owner)).trans (call_stack found).1
  have slot : pushAddr s = 0x4479c8 := by rw [pushAddr, sp]; decide
  have low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit := by rw [slot]; decide
  have write : Accessible .Memory_Write s.external (pushAddr s) 8 := by
    rw [slot]
    exact old.memory.access owner _ (.inr rfl)
      (fun j hj => (by decide +kernel : ∀ n : Fin 8, Pid1BssAddress (0x4479c8 + n.val)) ⟨j,hj⟩)
  have image := (old.memory _ hit).1
  have ready := old.cpu.ready owner i
  obtain ⟨_, ran, ip, pushed, mem, next, keep, _⟩ := region_call_step site.toRegionCall owner (user_execution_lookup owner)
    image i ready rfl low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have control := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildForkControl ProvableZdr.Gate.Proof.Extra.ChildTrack.setup_effect)
    owner (VM.codeIn_of_space owner.selected hit rfl image) ready (old.cpu.cpu _ hit).2 step rfl site.text site.allowed
    (by simp [encodeCallRel32,immBytes])
    (StepEffectAt.of_models (fun eq => call_rel32_effect_step_data s.RIP site.disp (eq ▸ (site.target ▸ site.low))) _ _)
    ((forAllInputs_dataStorePre (addr := pushAddr) (len := 8) (s := attemptState s i.bits) rfl).mpr
      ⟨by change (pushAddr s).toNat + 8 ≤ _; rw [slot]; decide,write⟩)
  rw [slot] at mem
  obtain ⟨_, back⟩ := memStore_kernel_eq s.external 0x4479c8 (s.RIP + 5)
  apply old.live (i := i) owner (mem.trans back) (old.memory.word owner _ mem) next control.1 _
    (keep 3 (by decide)) (.call _ mem)
  · exact fun j hj => (by decide +kernel : ∀ n : Fin 8, Pid1BssAddress (((0x4479c8 : BitVec 64) + BitVec.ofNat 64 n.val).toNat)) ⟨j,hj⟩
  · rw [ip, (call_stack found).2]; exact pushed.trans slot

/-- All 26 reporter body instructions preserve the child's physical frame, including the
marker store, the three calls and the two control-flow loops. -/
private theorem body_frame {s u tid p i es} (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (atBody : s.RIP.toNat ∈ failPcs) (small : p.statusFd < 8) :
    RunFrame s u tid p := by
  have cover := reporter_body_coverage _ atBody
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := by simp
  rw [repr] at cover
  rcases cover with plain | read | write | push | branch
  · obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp plain
    exact reg_frame atBody found old owner step
  · exact load_frame old owner step (BitVec.toNat_inj.mp read) small
  · exact store_frame old owner step (BitVec.toNat_inj.mp write)
  · obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp push
    exact call_frame found old owner step
  · obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp branch
    exact jump_frame found old owner step

private theorem line {s u tid p i es site} (found : wrapperLine? s.RIP.toNat = some site)
    (old : Frame s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : RunFrame s u tid p := by
  have pc := BitVec.toNat_inj.mp site.pc.symm
  apply old.simple owner step site.row pc (site.guard _ pc) (site.external _ _)
  · rw [site.fixed]
    exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupFrameRun
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SessionFrame.wrapper_rbx) found, site.stack⟩
  · obtain ⟨before, after_, _⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkWrapper
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.wrapper_class) found
    rw [site.fall]
    simp only [setupSp, ite_eq_left before, ite_eq_left after_]

private theorem ret {s u tid p i es} (svc : ChildService) (member : svc.wrapper ∈ failWrappers)
    (pc : s.RIP.toNat = svc.wrapper.sys + 2) (pos : s.RIP.toNat ∈ svc.wrapper.pcs)
    (old : Frame s tid p) (caller : ReporterReturn s tid) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : RunFrame s u tid p := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  let target := BitVec.ofNat 64 (reporterContinuation svc.wrapper)
  have rip : s.RIP = addr := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
  have repr : target.toNat = reporterContinuation svc.wrapper := by cases svc <;> rfl
  have slot := caller _ (resume_live owner) svc.wrapper member (.inl pos)
  obtain ⟨read,word⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) owner.selected
    (by rw [repr]; exact slot)
  have hit := TaskAt.lookup owner.toTaskAt
  have code := VM.codeIn_of_space owner.selected hit rfl (old.memory _ hit).1
  have ready := old.cpu.ready owner i
  have text := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPost
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.service_ret_text) svc
  have low : target.toNat < LinuxUserProofs.Memory.userLimit := by cases svc <;> decide +kernel
  obtain ⟨_,ran,ip,same,next,popped,keep⟩ := gate_ret_frame owner i (user_execution_lookup owner) ready rip
    (fun x hx => code x (text x hx)) (by cases svc <;> decide +kernel) read word low
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have control := setup_ret owner code ready (old.cpu.cpu _ hit).2 step rip text read word low
  apply old.live (i := i) owner (back := s.external.backing) same
    (fun t h => by simpa only [same] using old.memory t (same ▸ h)) next control.1 _ (keep 3 (by decide)) (.same same)
  have sp := old.stack _ (resume_live owner)
  change stackPtr s = setupSp s.RIP.toNat at sp
  rw [popped,sp,pc,ip]
  cases svc <;> rfl

private theorem issue {s u tid p i es j} (svc : ChildService) (pc : s.RIP.toNat = svc.wrapper.sys)
    (held : Holds rules tid p (svc.region.phase j) s) (old : Frame s tid p) (saved : SavedOperands s tid p)
    (owner : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es) : RunFrame s u tid p := by
  let entry := Syscall.entryOf (attemptState s i.bits)
  let updated := {owner.task with phase := Task.Phase.syscall entry}
  let mid := Syscall.pending s tid owner.task i.bits
  have hit := TaskAt.lookup owner.toTaskAt
  have ready := old.cpu.ready owner i
  have setup := (old.cpu.cpu _ hit).2
  obtain ⟨ran,_,_,_,_,_,registers⟩ := service_issue svc held saved.serviceNumbers saved.reporterFd
    saved.reporterReturn owner (old.memory _ hit).1 i ready setup pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  change RunFrame s mid tid p
  refine ⟨?_,rfl⟩
  have found : mid.external.task? tid = some updated := by simp [mid,updated,entry,Syscall.pending,Syscall.entryOf,task?_setTask]
  have row : taskResume? mid tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by simp [taskResume?,found,updated]
  have read (a : Nat) : taskByte mid tid a = taskByte s tid a := by
    simp only [taskByte,hit,found,Option.bind_eq_bind,Option.bind_some]; rfl
  refine ⟨?_, ⟨fun _ _ => ⟨(VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor ready) i.bits).external _,
    ⟨setup.lstar,setup.sce⟩⟩,?_⟩,?_,old.session.transport ?_ (fun _ _ j => read _)⟩
  · apply old.memory.of_tables (u := mid) rfl rfl
    intro t ht
    cases Option.some.inj (found.symm.trans ht)
    exact ⟨_,hit,rfl⟩
  · intro t ht
    cases Option.some.inj (found.symm.trans ht)
    exact fun v => restorable_complete ((ReadyToStepAt.of_inputs ready).attemptState _) v
  · intro r hr
    cases Option.some.inj (row.symm.trans hr)
    change entry.context.get .rsp = setupSp entry.returnPoint.rip.toNat
    have sp := old.stack _ (resume_live owner)
    change stackPtr s = setupSp s.RIP.toNat at sp
    have atPC : s.RIP = BitVec.ofNat 64 svc.wrapper.sys := BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))
    apply (registers .rsp (by decide) (by decide)).trans
    change stackPtr s = setupSp entry.returnPoint.rip.toNat
    rw [sp,pc]
    unfold entry
    rw [Syscall.entryOf_returnPoint]
    change _ = setupSp (s.RIP + 2).toNat
    rw [atPC]
    cases svc <;> rfl
  · intro r hr
    cases Option.some.inj (row.symm.trans hr)
    exact ⟨_,resume_live owner,registers .rbx (by decide) (by decide)⟩

/-- A selected reporter instruction preserves the physical frame and the syscall
operands for the next edge, including when the instruction creates a pending syscall. -/
theorem self_run_with_spaces {s u tid p i es j} (held : Holds rules tid p (.reporter j) s)
    (old : Frame s tid p) (saved : SavedOperands s tid p) (owner : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) (small : p.statusFd < 8) : (Frame u tid p ∧ u.external.spaces = s.external.spaces) ∧ SavedOperands u tid p := by
  have hit := TaskAt.lookup owner.toTaskAt
  have facts := reporter_run_facts held owner old.memory (old.cpu.cpu _ hit).2 (old.stack _ (resume_live owner))
    saved (fun _ => old.session _ (resume_live owner))
  obtain ⟨_,_,ran,_,_,args⟩ := preexec_run (.reporter j) held owner (user_execution_lookup owner)
    (old.memory _ hit).1 i (old.cpu.ready owner i) facts small
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  refine ⟨?_,args⟩
  rcases held.1.1.1 _ (resume_live owner) with ⟨_,atBody⟩ | ⟨w,mem,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · exact body_frame old owner step atBody small
  · obtain ⟨svc,side,rfl⟩ := wrapper_service .reporter mem
    change s.RIP.toNat ∈ svc.wrapper.pcs at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | pop | instruction
    · apply issue (j := j) svc sys _ old saved owner step
      rw [side]; exact held
    · exact ret svc mem pop pos old saved.reporterReturn owner step
    · obtain ⟨op,found,_⟩ := Option.map_eq_some_iff.mp instruction
      exact line found old owner step
  · cases bad

end ReporterStep
end ProvableZdr.Gate.Proof.Extra.ChildTrack
