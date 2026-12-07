import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkRowState
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWArms
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIORegular

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk

variable {tid : Tid} {sink : PipeId} {row : LinuxUser.Pipe} {k : KernelData}

theorem Held.setTask (h : Held tid sink row k) {id t} (has : k.task? id = some t)
    (next : Task) (kept : next.signalPending = t.signalPending) : Held tid sink row (k.setTask id next) := by
  refine ⟨h.queue,h.reader,?_⟩
  intro y got
  rw [task?_setTask] at got
  split at got
  · rename_i eq
    cases Option.some.inj got
    exact kept.trans (h.quiet _ (eq ▸ has))
  · exact h.quiet _ got

theorem Held.sync (h : Held tid sink row k) (file : FileId) : Held tid sink row (k.syncFile file) :=
  h.tables (Sub.KfFields.SinkRWArms.syncFile_pipes _ _) (BssStep.syncFile_meta k file).2.2.1
    (Handlers.syncFile k file).tasks

theorem basic {nr raw ans cpu r} (h : Held tid sink row k)
    (number : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218)
    (ran : Syscalls.execute k nr raw ans cpu = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  rcases number with rfl | rfl | rfl | rfl | rfl | rfl
  · exact returning (body := fun a => LinuxUser.Syscalls.Files.Lseek.execute (.decode a)) rfl
      (fun inner => Procs.Seek.body_preserves (fun held hit n => held.offset hit n) _ h inner) ran
  · exact returning (body := fun a => Memory.Mmap.execute (.decode a)) rfl
      (fun inner => Procs.MmapCall.body_preserves Held.memory Held.sync _ h inner) ran
  · exact returning (body := fun a => Memory.Mprotect.execute (.decode a)) rfl
      (fun inner => Procs.protect_body_preserves Held.memory _ h inner) ran
  · exact returning (body := fun a => Memory.Munmap.execute (.decode a)) rfl
      (fun inner => Procs.unmap_body_preserves Held.memory _ h inner) ran
  · exact returning (body := fun a => Memory.Brk.execute (.decode a)) rfl
      (fun inner => Procs.break_body_preserves Held.memory _ h inner) ran
  · apply returning (body := fun a => SetTidAddress.execute a.arg1) rfl _ ran
    intro v last inner
    apply Procs.tid_address_preserves _ _ h inner
    intro ctx after val pre action
    obtain ⟨id,t,_,found,eq⟩ := run_modifyCurrentTask action
    rw [eq]
    exact pre.setTask found _ rfl

/-- Usable descriptors of this caller, with a separate condition on the bounded read/close fds. -/
def Descriptors (k : KernelData) (sink : PipeId) : Prop :=
  ∀ {table : FileTable}, k.currentFileTable? = some table → ∀ {fd slot f},
    table.descriptors.get? fd = some slot → k.openFiles.openFiles.get? slot.openFileId = some f →
    ((∃ p, f.target = .pipe p) ∨ ∃ i, f.target = .file i) ∧ (fd ∈ [0,3,4] → f.target ≠ .pipe sink)

theorem Descriptors.ofSite {s t e} (site : SinkCallSite s tid t e sink) : Descriptors s.external sink := by
  intro table tableAt fd slot f desc found
  have tab : s.external.fileTable? t.fileTable = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,site.pending.current,site.pending.found,
      Option.bind_some] using tableAt
  have seen : LinuxUserPrelude.descriptorFile? s tid fd = some f := by
    simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,site.pending.found,tab,desc,found,Option.bind_some]
  exact ⟨site.plain _ _ seen,fun mem => site.off _ mem _ seen⟩

theorem Descriptors.grown {u} (h : Descriptors k sink) (g : KernelFrame.Grows k u) : Descriptors u sink := by
  apply g.induct_state (A := fun v => Descriptors v sink) @h
  intro v id a n reg _ prev
  unfold StackGrowth.grow
  split <;> exact @prev

theorem ioctl {s e t raw ans cpu r} (site : SinkCallSite s tid t e sink) (h : Held tid sink row s.external)
    (ran : Syscalls.execute s.external 16 raw ans cpu = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  have files : SoloFileRows tid s.external := by
    intro task table fd slot f found tab desc opened
    exact site.plain fd f (by simp only [LinuxUserPrelude.descriptorFile?,Option.bind_eq_bind,found,tab,desc,opened,Option.bind_some])
  apply dispatch (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun o v => Held tid sink row v ∧ NoRestore o) _ body
  intro c after val growth inner
  obtain ⟨eq,v,rfl⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloControl
    ProvableZdr.Gate.Proof.Extra.EngineReplay.soloIoctlBody) _ (growth.quiet.current.trans site.pending.current)
      (files.quiet growth.quiet) inner
  exact ⟨eq ▸ h.grown growth,fun _ _ => nofun,fun _ _ => nofun⟩

theorem arch {s t e ans r} (site : SinkCallSite s tid t e sink) (h : Held tid sink row s.external)
    (nr : Engine.syscallNumber e.context = 158)
    (ran : Syscalls.execute s.external (Engine.syscallNumber e.context) (Engine.syscallArguments e.context)
      ans (Engine.cpuInfo P) = .ok r) : Held tid sink row r.kernel ∧ NoRestore r.outcome := by
  have number : (e.context.get .rax &&& 0xffffffff) = ArchPrctl.number := (VM.syscallNumber_eq _).symm.trans nr
  have option : (Engine.syscallArguments e.context).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
    have ok := site.call.args
    rw [nr] at ok
    have arg : (Engine.syscallArguments e.context).arg1 = Llama2c.ARCH_SET_FS := beq_iff_eq.mp ok
    rw [arg]; rfl
  have perform (call : StartupCall e) (frame : Held tid sink row (call.kernel s.external tid t)) :
      Held tid sink row r.kernel ∧ NoRestore r.outcome := by
    have eq := StartupCall.execute site.pending call ans
    rw [VM.syscallNumber_eq] at ran
    rw [eq] at ran
    split at ran <;> try contradiction
    cases ran
    exact ⟨frame,fun _ _ => nofun,fun _ _ => nofun⟩
  by_cases bound : (Engine.syscallArguments e.context).arg2.toNat < Memory.Range.taskSize
  · exact perform (.setFS number option bound) (h.setTask site.pending.found _ rfl)
  · exact perform (.refusedFS number option (Nat.le_of_not_lt bound)) h

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SinkFrame
