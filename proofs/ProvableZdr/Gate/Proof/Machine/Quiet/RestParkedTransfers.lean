import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
import ProvableZdr.Gate.Proof.Machine.Cut.LowPages

import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarReadGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeGrowth
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Sub.PhaseWindows

open Extra.KernelStop.IoFrames Sub.IoRetry.GrewWalk

private structure KeepsSpace (base k : KernelData) : Prop where
  same : k.space? ⟨0⟩ = base.space? ⟨0⟩
  plain : ChildReadsIO.Space0Plain k

private theorem KeepsSpace.extend {base k u : KernelData} (old : KeepsSpace base k)
    (same : u.space? ⟨0⟩ = k.space? ⟨0⟩) : KeepsSpace base u :=
  ⟨same.trans old.same, old.plain.of_eq same⟩

private instance (base : KernelData) : ExactWalk.BodyCore (KeepsSpace base) where
  tables h _ spaces _ _ _ _ _ _ := h.extend (by simp only [KernelData.space?,spaces])
  task h _ _ _ _ _ := h.extend rfl
  stores h edits := h.extend (ChildReadsIO.stores_space0 h.plain edits)
  queue _ _ h := h.extend rfl
  fatal {k} pid p status h _ _ _ := h.extend (by simp only [KernelData.space?,(Stored.groupExit k pid p status _).spaces])

private instance (base : KernelData) : ExactIO.RegularEdits (KeepsSpace base) where
  tables h _ spaces _ _ _ _ := h.extend (by simp only [KernelData.space?,spaces])
  sync id h := h.extend (ChildReadsIO.sync_reads h.plain id).2
  written id pos bytes h := h.extend (ChildReadsIO.writeFile_reads h.plain id pos bytes).2

private theorem write_pipe {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : (Engine.syscallNumber call.entry.context).toNat = 1) :
    PipeFd ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat s.external := by
  by_cases engine : childExecutable s tid = some 4
  · exact engine_pipe_fd src.machine child engine call (.inl nr)
  obtain ⟨p, small, write, _⟩ := Sub.ChildSetup.pendingMarker inv src call child engine (BitVec.eq_of_toNat_eq nr)
  obtain ⟨id, entry, opened⟩ := write.file
  have fd : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = p.statusFd := by
    rw [BitVec.toNat_setWidth, write.fd, Nat.mod_eq_of_lt (by omega)]
  have live : (descriptorId s tid p.statusFd).bind s.external.openFiles.openFiles.get? = some (Llama2c.pipeFile p.status 1) := by
    rw [entry]; exact opened
  have found : descriptorFile? s tid p.statusFd = some (Llama2c.pipeFile p.status 1) := by
    simpa [descriptorFile?, descriptorId, Option.bind_assoc] using live
  intro table slot file atTable atSlot atFile
  have raw : Quiet.rawFile? s.external (Engine.syscallArguments call.entry.context) = some file := by
    simp only [Quiet.rawFile?, atTable, Option.bind_eq_bind, Option.bind_some, atSlot, atFile]
  rw [Quiet.rawFile_eq call.selected, fd, found] at raw
  cases Option.some.inj raw
  exact ⟨p.status,rfl⟩

private theorem transfer {s : KernelState} {tid answers r nr raw} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (body : RawArguments → SysM Outcome) (which : catalog.lookup nr = some (fun a => growingStacks (body a)))
    {T : KernelData → Prop} (initial : T s.external)
    (grow : ∀ {k}, T k → ∀ id start count perms kind, T (StackGrowth.grow k id start count perms kind))
    (owns : ∀ {c : Context} {id start count rem}, OwnState call.task.space c.kernel → T c.kernel →
      (body raw).run c = .error (.input (.grewStack id start count rem)) → id = call.task.space.val)
    (keeps : ∀ {c last : Context} {out}, ExactWalk.State (KeepsSpace s.external) c.kernel → Transfers.CallerTargets c.kernel →
      (body raw).run c = .ok (out,last) → ExactWalk.State (KeepsSpace s.external) last.kernel)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  have off := (mi.peerPages.2.peers tid call.task child (pendingSyscall_lookup call).2.1).1
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have own : OwnState call.task.space s.external := by
    refine ⟨?_,ready,mi.sockets⟩
    intro t found
    have atTask : s.external.currentTask? = some call.task := by
      simp only [KernelData.currentTask?,call.selected,Option.bind_some]
      exact Option.get_mem call.present
    exact congrArg Task.space (Option.some.inj (found.symm.trans atTask))
  have start : ExactWalk.State (KeepsSpace s.external) s.external :=
    ⟨⟨rfl,.of_prefix pk⟩, ready, mi.pid1.noKvm, mi.sockets⟩
  suffices result : ExactWalk.State (KeepsSpace s.external) r.kernel from result.1.same
  apply Walk.dispatch_noKvm (fun h : ExactWalk.State (KeepsSpace s.external) _ => h.2.2.1) which _ ran
  intro last out completed
  apply stack_retries_with (S := fun k => ExactWalk.State (KeepsSpace s.external) k ∧ OwnState call.task.space k ∧
    Transfers.CallerTargets k ∧ T k) (Q := fun _ k => ExactWalk.State (KeepsSpace s.external) k)
    ⟨start,own,callerTargets mi call,initial⟩ _ _ completed
  · rintro c id start count rem stack ⟨state, owner, targets, desc⟩ failed _
    obtain rfl := owns owner desc failed
    have same := state.1.extend (Cut.LowFloor.grow_peer c.kernel off start count stack.permissions stack.kind)
    refine ⟨?_,?_,targets.grow _ _ _ _ _,grow desc _ _ _ _ _⟩
    · unfold StackGrowth.grow at same ⊢
      split at same <;> rename_i eq <;> simp only [eq,ite_true] <;>
        exact ⟨same,⟨state.2.1.root,state.2.1.init,state.2.1.actions⟩,⟨state.2.2.1.files,state.2.2.1.vms⟩,state.2.2.2⟩
    · unfold StackGrowth.grow
      split <;> exact owner.tables rfl rfl ⟨owner.ready.root,owner.ready.init,owner.ready.actions⟩ owner.sockets
  · rintro c last out ⟨state, _, targets, _⟩ ok
    exact keeps state targets ok

/-- The scalar and vectored I/O bodies preserve PID 1's space. A retry grows
the actual caller's stack, and file-cache edits preserve the parent's file-free mappings. -/
theorem parked_transfer_space {h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  let raw := Engine.syscallArguments call.entry.context
  have mi := src.machine
  have pk := src.extra.prefixData mi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at io
  rcases io with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact transfer mi pk call child (fun a => Files.Read.execute (.decode a)) rfl
      (scalarTargets_of_call mi call raw) (fun d => d.grow)
      (fun owner d => read_growth_selected (Files.Read.Arguments.decode raw) owner d)
      (fun state targets => (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
        ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO.readBody) _ state targets) ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact transfer mi pk call child (fun a => Files.Write.execute (.decode a)) rfl
      (write_pipe inv src call child n) (fun d => d.grow)
      (fun owner d => write_pipe_growth (Files.Write.Arguments.decode raw) owner d)
      (fun state targets => (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
        ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO.writeBody) _ state targets) ran
  · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
    exact transfer mi pk call child (fun a => Files.Readv.execute (.decode a)) rfl
      (engine_read_fd mi child (engine_of_readv mi call n).2 call (.inr n)) (fun d => d.grow)
      (fun owner d => readv_growth (Files.Readv.Arguments.decode raw) owner d)
      (fun state _ => (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
        ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO.readvBody) _ state) ran
  · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
    exact transfer mi pk call child (fun a => Files.Writev.execute (.decode a)) rfl
      (engine_pipe_fd mi child (engine_of_writev mi call n).2 call (.inr n)) (fun d => d.grow)
      (fun owner d => writev_pipe_growth (Files.Writev.Arguments.decode raw) owner d)
      (fun state targets => (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
        ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO.writevBody) _ state targets) ran

end ProvableZdr.Gate.Proof.QuietRest
