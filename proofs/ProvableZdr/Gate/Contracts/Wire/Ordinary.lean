import ProvableZdr.Gate.Proof.LowPageFrame
import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser X86.UserProcess LinuxUserPrelude

/-- Away from the terminal REP and pause loop, a selected PID 1 in user
mode has neither a parked pause context nor a saved pause syscall. -/
theorem user_away_pause {s} (user : gateUser s)
    (off : s.RIP.toNat ∉ 0x4000a7 :: ReleasePC.pauseLoop) : ¬ TerminalPauseContext s := by
  rintro (⟨ctx,found,pc⟩ | ⟨task,entry,found,pending,_⟩)
  · have eq := Option.some.inj ((Control.activeContext user.1 user.2).symm.trans found)
    cases eq
    exact off pc
  · have live := user.2
    rw [found] at live
    cases mode : task.phase <;> simp_all [Task.Phase.isUser,Task.Phase.syscallEntry?]

/-- Instantiate the shared edge algebra for an event-free PID 1 instruction.
The caller supplies the memory cuts, cleanup, wire and attempt refinement,
and the file, socket, tty and NSM effects. The shared edge algebra then
preserves the monitor validity and the frame plan. -/
theorem ordinary_effect {h s w input u}
    (inv : Invariant installed h s w) (nonempty : h ≠ [])
    (files : ProvableZdr.Ladder.FileSystemUnchanged s u) (sockets : EngineSocketFree u)
    (tty : ∀ t, ttyWritten s u t = []) (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (tasks : u.external.tasks = s.external.tasks) (groups : u.external.processes = s.external.processes)
    (root : u.external.hostFacts.nestedPidNamespace = s.external.hostFacts.nestedPidNamespace)
    (reaper : u.external.namespaceReaper = s.external.namespaceReaper)
    (openFiles : u.external.openFiles = s.external.openFiles) (kvm : u.external.drivers.kvm = s.external.drivers.kvm)
    (cuts : MachineCuts installed (h ++ [⟨s,.run input,u,[]⟩]) u w)
    (cleanup : OverflowCleanup installed (h ++ [⟨s,.run input,u,[]⟩]) u)
    (refined : Refinement installed (h ++ [⟨s,.run input,u,[]⟩]) u w) :
    let e := Edge.mk s (.run input) u []
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  intro e
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot => contradiction
    | @snoc pre before d _ es _ _ => exact shape_after (inv.edges ⟨before,d,s,es⟩ (by simp)).files
  have call : e.call = none := rfl
  have empty : e.events = [] := rfl
  have ns := nsm_silent (e := e) log
  have observeEq (a : Monitor) : observe installed a e = a := by
    simp [observe, call, empty, ns, Id.run, bind, pure, forIn]
    rfl
  have valid : (monAt installed (h ++ [e])).valid = true := by
    simpa [monAt, monitor, List.foldl_append, observeEq] using inv.endpoint.monitor
  have edge : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape files, inv.endpoint.sockets, sockets, tty, ?_, ?_⟩
    · simp [call]
    · intro t ht; contradiction
  have noKvm : LinuxUserProofs.VM.NoKvm u.external :=
    ⟨by simpa only [openFiles] using inv.endpoint.noKvm.files,
      by simpa only [kvm] using inv.endpoint.noKvm.vms⟩
  have facts : ChildFacts h w e := ⟨.other rfl log, by simp [call],edge,valid,cuts,cleanup,refined,
    inv.endpoint.pid1Quiet.of_tables tasks groups,
    inv.endpoint.pid1Process.of_tables root reaper tasks groups, noKvm⟩
  refine ⟨child_effect inv facts, ?_, congrArg Prod.fst ns⟩
  simp [planned, framesAt, sessionFrames, vsockOut, empty]

/-- User-mode locations where the record, serving, send and pause cuts
impose no additional memory condition. The overflow guard also has no
control-flow trigger at these addresses. -/
abbrev OutsideCuts (pc : Nat) : Prop :=
  pc ≠ ReleasePC.readFrame ∧ pc ∉ [ReleasePC.launchCall,ReleasePC.replySeal,ReleasePC.replyAES] ∧
  pc ∉ ReleasePC.frameWrites ∧ pc ≠ ReleasePC.pause ∧ pc ∉ 0x4000a7 :: ReleasePC.pauseLoop ∧
  pc ∉ ReleasePC.cleanup :: ReleasePC.truncateOpens ∧ pc ≠ 0x4003b0

private theorem user_cuts {h u w} (user : gateUser u) (off : OutsideCuts u.RIP.toNat)
    (pending : SendPendingCut installed h)
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none) :
    MachineCuts installed h u w := by
  refine ⟨?_,fun _ hit => (off.2.1 hit).elim,fun _ hit => (off.2.2.1 hit).elim,
    fun _ hit => (off.2.2.2.1 hit).elim,fun ctx => (user_away_pause user off.2.2.2.2.1 ctx).elim,
    CreateOpenCut.away (fun pc => off.2.2.2.2.2.2 (congrArg BitVec.toNat pc)),pending,low⟩
  intro record
  have addr := congrArg BitVec.toNat record.2.2
  exact (off.1 addr).elim

private theorem overflow_away {h s w i u backing} (inv : Invariant installed h s w)
    (user : gateUser s) (same : u.external = {s.external with backing}) (off : u.RIP.toNat ∉ ReleasePC.cleanup :: ReleasePC.truncateOpens) :
    OverflowCleanup installed (h ++ [⟨s,.run i,u,[]⟩]) u := by
  let e := Edge.mk s (.run i) u []
  obtain ⟨_,mon⟩ := Successor.run_observations (h := h) (i := i) user.1 (show u.external.drivers.nsmRequests = s.external.drivers.nsmRequests by rw [same])
  intro seen
  have past : OverflowSeen h := by
    obtain ⟨x,member,late⟩ := seen
    rcases List.mem_append.mp member with old | last
    · exact ⟨x,old,late⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨_,_,call,_⟩ := late
      contradiction
  obtain ⟨phase,old,pipes⟩ := inv.endpoint.overflow past
  rw [mon]
  refine ⟨phase,old,?_⟩
  rintro (⟨_,location⟩ | opened)
  · exact (off location).elim
  · intro fd f found
    have desc : descriptorFile? u pid1 fd = descriptorFile? s pid1 fd := by
      unfold descriptorFile?
      rw [same]
      rfl
    exact pipes (.inr opened) fd f (desc ▸ found)

/-- An instruction that updates private backing retains the edge observations
outside the memory cuts when its writes preserve file data. -/
theorem store_effect_away {h s w i u backing} (inv : Invariant installed h s w) (hist : h ≠ [])
    (user : gateUser s) (ext : u.external = {s.external with backing})
    (files : ProvableZdr.Ladder.FileSystemUnchanged s u) (off : OutsideCuts u.RIP.toNat)
    (ref : Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w) :
    let e := Edge.mk s (.run i) u []
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  have selected : gateUser u := by rw [gateUser,ext]; exact user
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [ext]
  have mon := (Successor.run_observations (h := h) (i := i) user.1 log).2
  apply ordinary_effect inv hist _ _ _ _ _ _ _ _ _ _
    (user_cuts selected off (SendPendingCut.frame inv.endpoint.memory.sendPending (by rw [mon]))
      (fun a lo hi => Control.gateByte_none_of_backing ext (inv.endpoint.memory.lowPagesClear a lo hi)))
    (overflow_away inv user ext off.2.2.2.2.2.1) ref
  · exact files
  · unfold EngineSocketFree; simp only [descriptorFile?,ext]; exact inv.endpoint.sockets
  · intro id; unfold ttyWritten; have same : u.external.tty? id = s.external.tty? id := by rw [ext]; rfl
    rw [same]; cases s.external.tty? id <;> simp
  all_goals rw [ext]

/-- Complete the Effect of a register-only instruction outside the memory
cuts, using its unchanged kernel and its proved successor refinement. -/
theorem register_effect_away {h s w i u} (inv : Invariant installed h s w) (hist : h ≠ [])
    (user : gateUser s) (ext : u.external = s.external) (off : OutsideCuts u.RIP.toNat)
    (ref : Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w) :
    let e := Edge.mk s (.run i) u []
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  exact store_effect_away (backing := s.external.backing) inv hist user ext
    ⟨by rw [ext],fun _ _ _ _ => by rw [ext]⟩ off ref

end ProvableZdr.Gate.Contracts.Wire
