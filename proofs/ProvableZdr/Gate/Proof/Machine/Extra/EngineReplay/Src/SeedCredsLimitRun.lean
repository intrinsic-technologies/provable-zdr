import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsLimitRows

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census CallSetup

private theorem call_class {addr site} (found : postCall? addr = some site) :
    offPc site.entry.toNat || limits.any (fun c => c.pc == addr && site.entry == 0x400120) := by
  unfold postCall? at found
  split at found <;> cases found <;> rfl

private theorem push_keeps {s u : KernelState} {tid} (c : LimitCall) (v : BitVec 64)
    (put : u.external = memStore s.external 0x4479c8 v) (old : Payload s tid c) : Payload u tid c := by
  have apart : ∀ k : Fin 8, ∀ n : Fin 16,
      ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 k.val).toNat % BackingStore.pageSize ≠
      (0x447bb0 + n.val) % BackingStore.pageSize := by decide +kernel
  intro n hn
  have bound : n < 16 := by cases c <;> exact hn
  exact (taskByte_word_apart v put (fun k => apart k ⟨n,bound⟩)).trans (old n hn)

section
variable {s u : KernelState} {tid p i es} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es)

include path ref step

theorem call_rows {site} (facts : PreExecRunFacts s tid p) (old : Rows s tid)
    (found : postCall? s.RIP = some site) : Rows u tid := by
  obtain ⟨low,write⟩ := facts.post.push (Option.isSome_of_eq_some found)
  have img := (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  obtain ⟨_,ran,ip,_,put,_,_,_⟩ := region_call_step site ref (user_execution_lookup ref) img i (path.cpu.ready ref i) rfl low write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (s.RIP + 5)
  have view := live_frame ref (put.trans back)
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  rcases Bool.or_eq_true_iff.mp (call_class found) with away | active
  · apply Row.off
    change Off u.RIP.toNat
    rw [ip]; exact off_of_check away
  · obtain ⟨c,_,eq⟩ := List.any_eq_true.mp active
    obtain ⟨atCall,entry⟩ := Bool.and_eq_true_iff.mp eq
    have pc := (beq_iff_eq.mp atCall).symm
    have src : (live s).pc = c.pc.toNat := congrArg BitVec.toNat pc
    have ready := (old _ (resume_live ref)).body c .call (by rw [src]; cases c <;> rfl)
    obtain ⟨_,run,_,caller,_⟩ := limit_caller_at_call c ref (user_execution_lookup ref) img i
      (path.cpu.ready ref i) pc ready.2.2 low write
    obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans run)
    have ptr : s.regValue .rsi = 0x447bb0 := ready.2.1
    rw [ptr] at caller
    have addr : pushAddr s = 0x4479c8 := by
      rw [pushAddr,path.stack_at ref,pc,setupSp,ite_eq_right (by cases c <;> decide)]; rfl
    rw [addr] at put
    have loc : (live u).pc ∈ ChildService.limit.wrapper.pcs := by
      change u.RIP.toNat ∈ _
      rw [ip,beq_iff_eq.mp entry]; decide
    exact .wrapperOnly loc (push_keeps c _ put ready.1) (caller _ view loc)

theorem jump_rows {site} (found : postJump? s.RIP = some site) : Rows u tid := by
  obtain ⟨_,ran,_,same,_,next⟩ := region_jump site.form ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  apply Row.off
  change Off u.RIP.toNat
  have away {addr site} (pos : postJump? addr = some site) :
      offPc (site.form.target addr).toNat && offPc (addr + BitVec.ofNat 64 site.form.length).toNat := by
    unfold postJump? at pos
    split at pos <;> cases pos <;> rfl
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (away found)
  rw [next]
  split <;> first | exact off_of_check yes | exact off_of_check no

theorem ret_rows (svc : ChildService) (pc : s.RIP.toNat = svc.wrapper.sys + 2) : Rows u tid := by
  obtain ⟨ret,member,_,ip,same,_⟩ := setup_return svc path ref pc step
  intro r shown
  cases Option.some.inj ((live_frame ref same).symm.trans shown)
  apply Row.off
  change Off u.RIP.toNat
  rw [ip]
  exact off_of_check ((by decide +kernel : ∀ a ∈ setupReturns, offPc a = true) _ member)

theorem arm_rows {j} (held : Holds rules tid p (.setup j) s) (facts : PreExecRunFacts s tid p)
    (loc : ∃ row ∈ armRows, row.1 = s.RIP.toNat) : Rows u tid := by
  obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i)
    (fun pc => ⟨(path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2,facts.dupNumber pc⟩)
    facts.flagWrite facts.dupPush facts.dupFailure loc
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact fun r shown => .off (off_of_check ((by decide +kernel :
    ∀ a ∈ forkDestinations, offPc a = true) _ (dest _ shown)))

end
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

theorem wrapper_rows {s u tid i es addr line} (path : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (old : Rows s tid)
    (pc : s.RIP.toNat = addr) (found : wrapperLine? addr = some line)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  have atSite := BitVec.toNat_inj.mp (pc.trans line.pc.symm)
  obtain ⟨_,ran,_,eff,written⟩ := census_run line.row ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) atSite (line.guard _ atSite)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have next := eff.rip.trans (line.fall _)
  have same := written.trans (line.external _ _)
  have view := live_frame ref same
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  by_cases isLimit : line.svc = .limit
  · have before : addr ∈ ChildService.limit.wrapper.pcs := isLimit ▸ line.source
    have atSource : (live s).pc ∈ ChildService.limit.wrapper.pcs := by change s.RIP.toNat ∈ _; rw [pc]; exact before
    have atTarget : (live u).pc ∈ ChildService.limit.wrapper.pcs := by
      change u.RIP.toNat ∈ _; rw [next]; exact isLimit ▸ line.inside
    obtain ⟨c,bytes,caller⟩ := (old _ (resume_live ref)).wrapper atSource
    have moved := limit_caller_line found before (caller.caller (resume_live ref)) ref pc i same next eff
    exact .wrapperOnly atTarget (bytes_transfer (fun _ => by simp only [taskByte,same]) bytes) (moved _ view atTarget)
  · apply Row.off
    change Off u.RIP.toNat
    rw [next]
    have inactive (svc : ChildService) (away : svc ≠ .limit) :
        ∀ a ∈ svc.wrapper.pcs, offPc a = true := by cases svc <;> first | contradiction | decide +kernel
    exact off_of_check (inactive _ isLimit _ line.inside)

theorem issue_rows {s u tid p j i es} (svc : ChildService) (held : Holds rules tid p (svc.region.phase j) s)
    (path : PathState s tid) (ref : KernelData.UserExecution s.external tid) (facts : PreExecRunFacts s tid p)
    (old : Rows s tid) (pc : s.RIP.toNat = svc.wrapper.sys)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  have image := (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have setup := (path.cpu.cpu _ (TaskAt.lookup ref.toTaskAt)).2
  obtain ⟨ran,_,_,_,_,_,_⟩ := service_issue svc held facts.serviceNumbers facts.reporterFd facts.reporterReturn
    ref image i (path.cpu.ready ref i) setup pc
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
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  by_cases isLimit : svc = .limit
  · subst svc
    have atSrc : (live s).pc ∈ ChildService.limit.wrapper.pcs := by change s.RIP.toNat ∈ _; rw [pc]; decide
    have atDst : (entryView en).pc ∈ ChildService.limit.wrapper.pcs := by rw [ip]; decide
    obtain ⟨c,bytes,caller⟩ := (old _ (resume_live ref)).wrapper atSrc
    have access : VM.AccessOk s.external .read 0x447bb0 16 := by
      apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
        (p := (0x447bb0 : BitVec 64))
      refine ⟨by decide,path.storage.memory.access ref _ (.inl rfl) ?_⟩
      intro n hn
      exact (by decide +kernel : ∀ v : Fin 16, Pid1BssAddress (0x447bb0 + v.val)) ⟨n,hn⟩
    obtain ⟨v,run,after_,_⟩ := limit_wrapper_step c 0x447bb0 held facts.serviceNumbers facts.reporterFd
      facts.reporterReturn (caller.caller (resume_live ref)) access ref (user_execution_lookup ref) image i
      (path.cpu.ready ref i) atSrc (by rw [pc]; decide) (fun _ => setup)
    have eq := (Step.Result.next.inj (ran.symm.trans run)).1
    subst v
    have reads (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,found,TaskAt.lookup ref.toTaskAt,Option.bind_eq_bind,Option.bind_some]
      rfl
    exact .wrapperOnly atDst (bytes_transfer reads bytes) (after_ _ view atDst)
  · apply Row.off
    rw [ip]
    have away (k : ChildService) (ne : k ≠ .limit) : offPc (k.wrapper.sys + 2) = true := by
      cases k <;> first | contradiction | decide +kernel
    exact off_of_check (away svc isLimit)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

private theorem post_rows {s u tid p i es} (path : PathState s tid) (facts : PreExecRunFacts s tid p)
    (ref : KernelData.UserExecution s.external tid) (held : Holds rules tid p (.setup 3) s)
    (region : InRegion s tid postPcs postWrappers (live s)) (old : Rows s tid)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  rcases region with ⟨_,body⟩ | ⟨w,member,_,_,_,⟨_,pos⟩ | ⟨bad,_⟩⟩
  · have table := post_body_coverage _ body
    change (postBody? s.RIP.toNat).isSome = true ∨ (postCall? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true ∨
      (postJump? (BitVec.ofNat 64 s.RIP.toNat)).isSome = true at table
    rw [show BitVec.ofNat 64 s.RIP.toNat = s.RIP by simp] at table
    rcases table with body | call | jump
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp body
      exact body_rows path held ref old rfl found step
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
      exact call_rows path ref step facts old found
    · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
      exact jump_rows path ref step found
  · obtain ⟨svc,post,eq⟩ := wrapper_service .post member
    rw [←eq] at pos
    rcases wrapper_line_coverage svc svc.listed _ pos with sys | ret | line
    · exact issue_rows (j := 3) svc (by rw [post]; exact held) path ref facts old sys step
    · exact ret_rows path ref step svc ret
    · obtain ⟨site,found,_⟩ := Option.map_eq_some_iff.mp line
      exact wrapper_rows path ref old rfl found step
  · cases bad

/-- From the fork arm to exec, each accepted child CPU step carries the prepared limit arguments and memory. -/
theorem self_run_rows {s u tid p j i es} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (ref : KernelData.UserExecution s.external tid)
    (old : Rows s tid)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := frame.path.setup_run_facts held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,mem,pc,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · exact arm_rows frame.path ref step held facts ⟨row,mem,pc⟩
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    exact post_rows frame.path facts ref held region old step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame Census
open Sub.ChildExecPath Sub.ExecIsolation

/-- A step on a surviving setup walk either runs the selected child, leaves its
context and private memory alone, or exposes its kernel completion frame. -/
inductive SetupAction (s u : KernelState) (d : Decision) (tid : Tid) : Prop where
  | child (i : StepInputs) (run : d = .run i) (ref : KernelData.UserExecution s.external tid)
  | kept (saved : taskResume? u tid = taskResume? s tid)
      (bytes : ∀ n, taskByte u tid n = taskByte s tid n)
  | kernel (kind : SetupFrame.KernelDecision s d) (frame : KernelPath s u tid)

theorem setup_action {h s w u d es tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (next : ¬ Outside u tid) (after_ : ∃ r, taskResume? u tid = some r)
    (frame : SetupFrame s tid p) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s d = .next u es) : SetupAction s u d tid := by
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index,Option.some.injEq] using who
  have kernel (kind : SetupFrame.KernelDecision s d) : SetupAction s u d tid := by
    have k := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index
      inside held step kind CompleteNoGrowthProof.execNoGrowth
    exact .kernel kind (k.resolve_left next)
  cases d with
  | run i =>
    cases current : s.external.current with
    | none => simp [Engine.step,current] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,current,user] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · have parent := run_selected current step
          refine .kept (CredentialConfig.parent_saved inv src.machine other parent step) ?_
          obtain ⟨r,shown⟩ := after_
          cases found : u.external.task? tid with
          | none => simp [taskResume?,found] at shown
          | some t => exact parent_run_reads inv src.machine parent other frame.path.storage.isolated step found
        · exact .child i rfl ref
  | schedule pick =>
    by_cases same : s.external.current = some pick
    · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity same step
      exact .kept rfl (fun _ => rfl)
    · exact kernel same
  | network id event => exact .kept (PeerView.network step tid).saved (PeerView.network step tid).byte
  | reply answers => exact kernel trivial
  | resume id answers =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with parent | child
    · exact kernel parent
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

/-- Induct on this fork's archived setup steps. The predicate can retain its
exact list of edges. A live endpoint rules out an earlier exit by the proved
outside-child frame, and supplies the measured setup operands at each source. -/
theorem setup_history {h s w pre f tail tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (inside : ¬ Outside s tid)
    (Q : List Edge → KernelState → Prop) (born : Q [] f.after)
    (advance : ∀ {xs k n v} {e : Edge}, Invariant installed ((pre ++ [f]) ++ xs) e.before v →
      SourceFacts ((pre ++ [f]) ++ xs) e.before → outstandingChild ((pre ++ [f]) ++ xs) = some tid →
      ¬ Outside e.before tid → ¬ Outside e.after tid → SetupFrame e.before tid p →
      (∀ t en code, e.before.external.task? tid = some t → t.phase ≠ .interrupted en code) →
      Holds rules tid p (.setup k) e.before → Holds rules tid p (.setup n) e.after →
      Engine.step P e.before e.decision = .next e.after e.events → Q xs e.before → Q (xs ++ [e]) e.after) :
    Q tail s := by
  have kept : PathState.OutsideKept := Sub.SealSite.ChildGate.outsideKept
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing h w j with
  | born held => exact born
  | @step xs a b e prev ran change held ih =>
    subst b
    cases a with
    | setup k =>
      have hist : h = ((pre ++ [f]) ++ xs) ++ e :: [] := by simp [cut]
      obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src hist
      have childLive : ∀ n ≤ xs.length, outstandingChild ((pre ++ [f]) ++ xs.take n) = some tid := by
        intro n hn
        have bound : n ≤ (xs ++ [e]).length := by simp; omega
        simpa only [List.take_append_of_le_length hn] using live n bound
      have index := childLive xs.length (Nat.le_refl _)
      rw [List.take_length] at index
      have previous : ¬ Outside e.before tid := fun out => inside (kept before facts other index ran out)
      have short : (pre ++ [f]) ++ xs = pre ++ f :: xs := by simp
      have frame := (SetupFrame.along_uninterrupted_of_exec before facts other spill engine
        CompleteNoGrowthProof.execNoGrowth kept short birth childLive prev).resolve_left previous
      exact advance before facts index previous inside frame.1 frame.2 prev.last held ran
        (ih before facts short childLive previous (j := k) rfl)
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
