import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorAllocation
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorBacked
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private structure ParentAllocation (source : KernelData) (owner : FileTableId) (k : KernelData) : Prop where
  rows : AllocationRows (· ≠ owner) source k
  free : VM.NoKvm k
  backed : AllEntriesBacked source → AllEntriesBacked k

namespace ParentAllocation
variable {source k : KernelData} {owner : FileTableId}

private theorem currentTask (h : ParentAllocation source owner k) :
    k.currentTask? = source.currentTask? := by
  have lookup : k.task? = source.task? := funext fun _ => by simp only [KernelData.task?, h.rows.tasks]
  simp only [KernelData.currentTask?, lookup, h.rows.current]

private theorem grow (h : ParentAllocation source owner k) (id addr n perm kind) :
    ParentAllocation source owner (StackGrowth.grow k id addr n perm kind) := by
  refine ⟨h.rows.grow .., ?_, fun b => (h.backed b).grow id addr n perm kind⟩
  unfold StackGrowth.grow
  split <;> exact ⟨h.free.files, h.free.vms⟩

private theorem capacity (h : ParentAllocation source owner k) (n : DescriptorNumber) :
    ParentAllocation source owner (k.modifyFileTable owner (·.retainCapacity n)) := by
  refine ⟨h.rows.trans ⟨rfl, rfl, fun _ => rfl, ?_⟩, ⟨h.free.files, h.free.vms⟩, fun b => (h.backed b).capacity owner n⟩
  rintro id off fd entry ⟨table, hit, slot, file⟩
  exact ⟨table, by simpa only [fileTable?_modifyFileTable, ite_eq_right off] using hit, slot, file⟩

private theorem install (h : ParentAllocation source owner k) (fd f flag)
    (safe : ∀ o, f.target ≠ .driver (.kvm o)) : ParentAllocation source owner (k.installOpenFile owner fd f flag) := by
  refine ⟨h.rows.trans (AllocationRows.other_install ..), ⟨?_, h.free.vms⟩, fun b => (h.backed b).install owner fd f flag⟩
  intro id opened got
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got; exact safe
  · exact h.free.files _ _ got

private theorem write (addr bytes full) : Files.WriteActions.KernelKeeps (ParentAllocation source owner)
    (writeUserBytes addr bytes full) := by
  intro ctx last v held ran
  have quiet := Walk.Quiets.write addr bytes full ran
  have mem := Procs.MemoryFrame.write ran
  refine ⟨held.rows.trans ⟨quiet.current, quiet.tasks, quiet.exe, ?_⟩, ?_, fun b => (held.backed b).of_rows (.of_eq quiet.tables) ((DescriptorOps.refl held.free).memory mem).entries⟩
  · have tables := (DescriptorOps.refl held.free).memory mem
    exact fun _ _ => tables.entries _
  · exact ((DescriptorOps.refl held.free).memory mem).free

end ParentAllocation

theorem devices_descriptor_result {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [41,293])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec ∧ (AllEntriesBacked s.external → AllEntriesBacked r.kernel) := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro off
    have allowed := mi.childCalls.pending_number off call
    exact (show ∀ n ∈ [41,293], n ∉ childGateNumbers ++ Llama2c.allowedNumbers by decide) _ member allowed
  subst tid
  obtain ⟨sel, init, _⟩ := pendingSyscall_lookup call
  let S := ParentAllocation s.external call.task.fileTable
  have start : S s.external := ⟨.refl _ _, mi.pid1.noKvm, id⟩
  have owner {k : KernelData} {t : Task} (h : S k) (found : k.currentTask? = some t) : t.fileTable = call.task.fileTable := by
    rw [h.currentTask, KernelData.currentTask?, sel, Option.bind_some, init, Option.some.injEq] at found
    cases found; rfl
  suffices post : S r.kernel from ⟨post.rows.engine (fun id t off row _ => mi.childFds.own id t call.task off row init) exec, post.backed⟩
  have returning {nr f} (which : catalog.lookup nr = some (Handler.returning f))
      (keep : Files.WriteActions.KernelKeeps S (f (Engine.syscallArguments call.entry.context)))
      (accepted : Syscalls.execute s.external nr (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
      S r.kernel := by
    obtain ⟨_, last, space, after_, body, _, sweep, eq⟩ := Files.dispatch_return which accepted
    have post := keep start body
    change Kvm.releaseUnheld space last = .ok ((), after_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ post.free.allKvmReferenced] at sweep
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    exact eq ▸ post
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n
  · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    apply returning (f := fun a => Socket.Create.execute (.decode a)) rfl _ ran
    apply Installs.socket_preserves_at S
    · intro k t fd held atT
      rw [owner held atT]; exact held.capacity _
    · intro k t fd sockets id status flag held atT
      rw [owner held atT]
      have socket : S {k with sockets} := ⟨held.rows.trans .same, ⟨held.free.files, held.free.vms⟩, fun b => (held.backed b).same⟩
      exact socket.install _ _ _ (fun _ eq => nomatch eq)
  · rw [show Engine.syscallNumber call.entry.context = 293 from BitVec.eq_of_toNat_eq n] at ran
    apply returning (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl _ ran
    intro ctx last value held body
    apply Installs.retry_fields (P := S) (Q := S) (fun _ _ _ _ _ _ h => h.grow ..) _ held body
    apply Procs.pipe_body_preserves (owns := (· = call.task.fileTable)) _ _ (fun h atT => owner h atT)
    · exact ParentAllocation.write
    · rintro table rfl fd id status flag _ _ _ h ⟨⟩
      exact h.install _ _ _ (fun _ eq => nomatch eq)
    · rintro id _ _ _ h ⟨⟩
      exact ⟨h.rows.trans .same, ⟨h.free.files, h.free.vms⟩, fun b => (h.backed b).same⟩

theorem engine_descriptor_devices {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [41,293])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec :=
  (devices_descriptor_result mi call member ran exec).1

end ProvableZdr.Gate.Proof.KernelFrame
