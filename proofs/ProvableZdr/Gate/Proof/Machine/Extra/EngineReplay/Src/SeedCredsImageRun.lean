import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsImage

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

private theorem wrapper_table {addr line} (found : wrapperLine? addr = some line) (post : line.svc.region = .post) :
    place addr = .wrapper line.svc ∧ place line.next.toNat = .wrapper line.svc ∧
      addr ≠ line.svc.wrapper.sys + 2 ∧ line.next.toNat ≠ line.svc.wrapper.sys + 2 := by
  unfold wrapperLine? at found
  split at found <;> cases found <;> first | exact ⟨rfl,rfl,by decide,by decide⟩ | cases post

theorem wrapper_position {s u tid i es addr line xs} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (old : Positions s tid xs)
    (pc : s.RIP.toNat = addr) (found : wrapperLine? addr = some line) (post : line.svc.region = .post)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,eff,written⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := eff.rip.trans (line.fall _)
  have same := written.trans (line.external _ _)
  obtain ⟨source,dest,notRet,notNext⟩ := wrapper_table found post
  have seen := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at seen
  rw [pc,source] at seen
  obtain ⟨k,svc,word,good⟩ := seen
  rw [ite_eq_right (fun h => notRet (pc.symm.trans h.1))] at good
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  change At u tid xs (live u) (place u.RIP.toNat)
  have ip := congrArg BitVec.toNat next
  rw [ip,dest]
  refine ⟨k,svc,LimitWords.bytes_transfer (fun a => by simp only [taskByte,same]) word,?_⟩
  rw [ite_eq_right (fun h => notNext (ip.symm.trans h.1))]
  exact good

theorem issue_position {s u tid p i es xs} (svc : ChildService) (post : svc.region = .post)
    (held : Holds rules tid p (.setup 3) s) (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : Positions s tid xs) (pc : s.RIP.toNat = svc.wrapper.sys)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨ran,_,_,_,_,_,_⟩ := service_issue (j := 3) svc (by rw [post]; exact held) facts.serviceNumbers
    facts.reporterFd facts.reporterReturn ref (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i
    (path.cpu.ready ref i) (path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2 pc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  let en := Syscall.entryOf (attemptState s i.bits)
  let u := Syscall.pending s tid ref.task i.bits
  have found : u.external.task? tid = some {ref.task with phase := .syscall en} := by
    simp [u,en,Syscall.pending,Syscall.entryOf,task?_setTask]
  have view : taskResume? u tid = some (entryView en) := by simp [taskResume?,found,entryView]
  have ip : (entryView en).pc = svc.wrapper.sys + 2 := by
    unfold entryView en
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    rw [show s.RIP = BitVec.ofNat 64 svc.wrapper.sys from BitVec.toNat_inj.mp (pc.trans (by cases svc <;> rfl))]
    cases svc <;> rfl
  have src : place svc.wrapper.sys = .wrapper svc := by cases svc <;> first | rfl | cases post
  have before := old _ (resume_live ref)
  change At s tid xs (live s) (place s.RIP.toNat) at before
  rw [pc,src] at before
  obtain ⟨k,which,word,good⟩ := before
  rw [ite_eq_right (fun h => (by omega : svc.wrapper.sys ≠ svc.wrapper.sys + 2) (pc.symm.trans h.1))] at good
  have reads (a : Nat) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte,found,TaskAt.lookup ref.toTaskAt,Option.bind_eq_bind,Option.bind_some]
    rfl
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  rw [ip,wrapper_ret_place _ post]
  exact ⟨k,which,LimitWords.bytes_transfer reads word,by rw [ite_eq_right (by rintro ⟨_,h⟩; cases h)]; exact good⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

private theorem post_position {s u tid p i es xs} (path : PathState s tid) (facts : PreExecRunFacts s tid p)
    (ref : KernelData.UserExecution s.external tid) (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) (old : Positions s tid xs)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  rcases region with ⟨_,body⟩ | ⟨w,member,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have table := post_body_coverage _ body
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at table
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at table
    rcases table with body | call | jump
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp body
      exact body_position path held ref old rfl found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact call_position path ref facts old found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
      exact jump_position path ref old found step
  · obtain ⟨svc,post,eq⟩ := wrapper_service .post member
    rw [←eq] at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | ret | line
    · exact issue_position svc post held path ref facts old sys step
    · exact ret_position svc post path ref old ret step
    · obtain ⟨site,found,which⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_position path ref old rfl found (which ▸ post) step
  · cases bad

/-- Every accepted child CPU step preserves the reply history required at its next instruction. -/
theorem self_run_position {s u tid p j i es xs} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (old : Positions s tid xs)
    (step : Engine.step P s (.run i) = .next u es) : Positions u tid xs := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := frame.path.setup_run_facts held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,pc,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_position frame.path ref held facts old ⟨row,mem,pc⟩ step
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_position frame.path facts ref held region old step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

/-- Signal delivery preserves the value installed by a returning handler in
every surviving caller. The trace records that same value on the reply edge. -/
theorem surviving_return {s u tid answers es result value r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (out : result.outcome = .returns value) (done_ : Engine.completeSyscall P s tid result = .next u es)
    (shown : taskResume? u tid = some r) :
    r.pending = false ∧ r.ctx.get .rax = value ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨tid,(Engine.syscallNumber call.entry.context).toNat,
        Engine.syscallArguments call.entry.context,some value.toInt⟩ := by
  obtain ⟨c,delivery⟩ := returning_delivery out done_
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup c
  let m := Engine.resumeSyscall {s with external := result.kernel} c (Engine.returnFromSyscall c.entry value)
  have start : m.external.task? tid = some {c.task with phase := .user} := by simp [m,Engine.resumeSyscall,task?_setTask]
  obtain ⟨⟨_,ready,_⟩,_⟩ := KernelFrame.handlerKept mi pending ran
  have good : Files.DeliveryReady m.external :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ready found rfl
  have bare : ∀ t, m.external.task? tid = some t → t.rseq = none := by
    intro t ht
    cases Option.some.inj (start.symm.trans ht)
    exact KernelFrame.handler_unregistered mi call ran tid c.task found
  obtain ⟨phases,_⟩ := PhaseFrame.delivery good bare delivery
  obtain ⟨t,atTask,alive⟩ := CredentialConfig.live_of_resume shown
  have noExit : t.exitWork = none := by cases ph : t.phase <;> simp [Task.exitWork,ph]; exact (alive _ ph).elim
  obtain ⟨old,h,phase⟩ := phases _ _ atTask noExit
  cases Option.some.inj (start.symm.trans h)
  have user : t.phase = .user := phase
  have machine : u = {m with external := u.external} := by
    rcases delivery_cpu good delivery with eq | ⟨_,_,impossible,_⟩
    · exact eq
    · cases impossible
  have ax : (Machine.ThreadContext.capture u).get .rax = value := by
    calc
      _ = (Machine.ThreadContext.capture m).get .rax := by
        have projected := congrArg (fun z : KernelState => (Machine.ThreadContext.capture z).get .rax) machine
        exact projected
      _ = value := Contracts.Attempt.complete_rax _ _
  simp only [taskResume?,atTask,Option.bind_eq_bind,Option.bind_some,user] at shown
  split at shown <;> cases shown
  exact ⟨rfl,ax,by simp [Edge.call,call.selected,pending,atTask,user,ax]⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

theorem kernel_pc {s u tid r} (ker : KernelPath s u tid) (shown : taskResume? u tid = some r)
    (call : KernelData.PendingSyscall s.external tid)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code) :
    r.pc = call.entry.returnPoint.rip.toNat := by
  have before : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  cases ker.context r shown with
  | saved old => exact congrArg Resume.pc (Option.some.inj (old.symm.trans before))
  | completed e v old => exact congrArg Resume.pc (Option.some.inj (old.symm.trans before))
  | restarted t en code got ph => exact (clean t en code got ph).elim

/-- Peer replies, socket events, scheduling, and instruction edges cannot
append a setter to this child's call history. -/
theorem quiet_of_no_reply {s u tid p j d es} (mi : MachineInv s)
    (held : Holds rules tid p (.setup j) s) (inside : ¬ Outside s tid)
    (off : ∀ a, d = .reply a → s.external.pendingSyscall? tid = none)
    (step : Engine.step P s d = .next u es) : Quiet tid ⟨s,d,u,es⟩ := by
  intro c hit same
  cases d with
  | reply a =>
    obtain ⟨call,pending,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl hit
    subst tid
    rw [off a rfl] at pending
    contradiction
  | resume id a =>
    have idEq := (Contracts.Attempt.call_resume (e := ⟨s,.resume id a,u,es⟩) rfl hit).1
    cases idEq.symm.trans same
    exact (setup_no_resume mi held (fun h => inside (fun _ _ => .inl h)) step).elim
  | _ => cases hit

theorem quiet_position {h s u w d es tid p j xs} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (frame : SetupFrame s tid p)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (held : Holds rules tid p (.setup j) s) (old : Positions s tid xs)
    (off : ∀ a, d = .reply a → s.external.pendingSyscall? tid = none)
    (step : Engine.step P s d = .next u es) : Positions u tid (xs ++ [⟨s,d,u,es⟩]) := by
  intro r shown
  apply At.quiet _ (quiet_of_no_reply src.machine held inside off step)
  rcases setup_action inv src other index inside next ⟨r,shown⟩ frame held step with ⟨i,eq,ref⟩ | ⟨same,bytes⟩ | ⟨_,ker⟩
  · exact self_run_position frame held ref old (eq ▸ step) r shown
  · exact (old _ (same ▸ shown)).reads bytes
  · apply At.reads _ (ker.reads r shown)
    cases ker.context r shown with
    | saved kept => exact old _ kept
    | restarted t en code found phase => exact (clean t en code found phase).elim
    | completed en v prior =>
      obtain ⟨call,pending,_⟩ := pending_of_setup_view inv src held inside clean prior rfl
      have nonreply (a) (eq : d = .reply a) : False := by
        rw [off a eq] at pending
        contradiction
      obtain ⟨same,_⟩ := nonreply_pending src.machine call nonreply step
      exact old _ (same ▸ shown)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
