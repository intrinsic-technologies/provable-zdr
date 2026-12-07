import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorLifetime
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem erase_entry {k : KernelData} {tbl owner n fd e}
    (other : tbl ≠ owner ∨ fd ≠ n) (old : TableEntry k tbl fd e) :
    TableEntry (k.modifyFileTable owner (·.erase n)) tbl fd e := by
  obtain ⟨t, hit, slot, opened⟩ := old
  by_cases same : tbl = owner
  · subst tbl
    have ne := other.resolve_left (fun h => h rfl)
    exact ⟨t.erase n, by rw [fileTable?_modifyFileTable, ite_eq_left rfl, hit]; rfl,
      by simpa only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase,
        ite_eq_right (fun h => ne (Std.LawfulEqCmp.eq_of_compare h).symm)] using slot, opened⟩
  · exact ⟨t, by simpa only [fileTable?_modifyFileTable, ite_eq_right same] using hit, slot, opened⟩

private theorem checked_free {k u : KernelData} {f es} (free : VM.NoKvm k) (net : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE f = .ok (u, es)) : VM.NoKvm u := by
  rw [KernelData.releaseOpenFileCheckedE_eq] at ran
  split at ran <;> first | contradiction | exact (release_file_devices free net ran).1

theorem engine_descriptor_close {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 3)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  let raw := Engine.syscallArguments call.entry.context
  rw [nr] at ran
  obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return
    (body := fun a => Syscalls.Files.Close.execute (.decode a)) rfl ran
  suffices h : EngineDescriptorFrame s last.kernel exec ∧ VM.NoKvm last.kernel by
    change Kvm.releaseUnheld space last = .ok ((), post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ h.2.allKvmReferenced] at sweep
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    exact eq ▸ h.1
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  rcases Files.close_run_selected (.decode raw) body with same | ⟨owner, f, es, selected, release⟩
  · rw [same]; exact ⟨.refl _ _, mi.pid1.noKvm⟩
  · change s.external.currentTask? = some owner at selected
    have atOwner : s.external.task? tid = some owner := by
      simpa only [KernelData.currentTask?, current, Option.bind_some] using selected
    have eqOwner : call.task = owner := Option.some.inj (found.symm.trans atOwner)
    let n := (raw.arg1.setWidth 32).toNat
    let closed := s.external.modifyFileTable owner.fileTable (·.erase n)
    change closed.releaseOpenFileCheckedE f = .ok (last.kernel, es) at release
    have free : VM.NoKvm closed := ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
    have net : OnlyVsockSockets closed := mi.sockets
    have rows := Quiet.releaseChecked net release
    refine ⟨?_, checked_free free net release⟩
    intro id t child now live image
    have before : s.external.task? id = some t := by
      change closed.task? id = some t
      simpa only [KernelData.task?, rows.tasks] using now
    have engine : childExecutable s id = some 4 := by
      have exe := childExecutable_of_task (s := s) (u := {s with external := last.kernel})
        rows.exe now before rfl
      exact exe.symm.trans image
    refine .inl ⟨⟨t, before, live, engine⟩, ?_⟩
    intro fd small e prior
    obtain ⟨old, atId, prev⟩ := resolved_iff.mp prior
    cases Option.some.inj (before.symm.trans atId)
    apply resolved_iff.mpr
    refine ⟨t, now, EntriesKept.releaseChecked free net release _ _ _ (erase_entry ?_ prev)⟩
    by_cases parent : tid = pid1
    · subst tid
      exact .inl (eqOwner ▸ mi.childFds.own id t call.task child before found)
    · obtain rfl := ((loneChild mi found parent).alone id t before).resolve_right child
      have args := (mi.childCalls.engine.pending _ parent call engine).1.args
      rw [nr] at args
      change Llama2c.fdIn raw.arg1 [3,4] = true at args
      simp only [Llama2c.fdIn, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at args
      right
      intro bad
      subst fd
      change (raw.arg1.setWidth 32).toNat ∈ [0,1,2] at small
      rcases args with eq | eq <;> rw [eq] at small <;> exact absurd small (by decide)

theorem engine_descriptor_dup {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 33)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  obtain ⟨_, actor, phase⟩ := pendingSyscall_lookup call
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending actor phase
    have allowed := regs.1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  rw [nr] at ran
  obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return
    (body := fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl ran
  have q : Quiet last.kernel r.kernel := eq ▸ Resume.Quiets.driver space sweep
  have classFrame : last.kernel.tasks = s.external.tasks ∧
      ∀ id, (last.kernel.space? id).bind (·.executable) = (s.external.space? id).bind (·.executable) := by
    rcases Installs.dup2_run _ body with same | ⟨_, caller, d, _, _, _, placed | ⟨f, es, released⟩⟩
    · rw [same]; exact ⟨rfl, fun _ => rfl⟩
    · rw [placed]; exact ⟨rfl, fun _ => rfl⟩
    · have finish := Quiet.releaseChecked (by exact fun id sock h => mi.sockets id sock h) released
      exact ⟨finish.tasks, finish.exe⟩
  intro id t off row _ engine
  have was : s.external.task? id = some t := by simpa only [KernelData.task?, q.tasks, classFrame.1] using row
  obtain rfl := ((loneChild mi actor child).alone id t was).resolve_right off
  have eqExe := childExecutable_of_task (s := s) (u := {s with external := r.kernel})
    (fun id => (q.exe id).trans (classFrame.2 id)) row was rfl
  have allowed := (mi.childCalls.engine.pending _ child call (eqExe.symm.trans engine)).1.allowed
  rw [nr] at allowed
  exact absurd allowed (by decide)

end ProvableZdr.Gate.Proof.KernelFrame
