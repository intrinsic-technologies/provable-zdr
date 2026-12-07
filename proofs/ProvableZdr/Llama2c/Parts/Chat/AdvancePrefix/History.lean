import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Prefix
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekReply

namespace ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
open X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Parts.Chat
open Parts.Chat.NativePrompt

private theorem oldArgs {n a} (ne : n ≠ 8) (ok : Llama2c.argsOk n a = true) :
    Llama2c.ttyArgsOk n a = true := by
  have eq : Llama2c.argsOk n a = Llama2c.ttyArgsOk n a := by
    unfold Llama2c.argsOk Llama2c.ttyArgsOk
    simp only [show n ≠ Llama2c.SYS_lseek from ne, ↓reduceIte]
  rwa [eq] at ok

private theorem nonPipeArgs {l s e} (kind : ChatNonPipeSyscall l s e)
    (noSeek : e.context.get .rax &&& 0xffffffff = 8 → (pipeArgs e).arg1 ≠ 0) :
    Llama2c.ttyArgsOk (pipeNumber e) (pipeArgs e) = true ∧ pipeNumber e ≠ 2 := by
  cases kind with
  | ioctl nr fd cmd =>
    rw [show pipeNumber e = 16 by unfold pipeNumber; rw [nr]; rfl]
    exact ⟨by change ((_ == _) && (_ == _)) = true; simp [pipeArgs, fd, cmd], by decide⟩
  | lseek nr fd _ => exact (noSeek nr fd).elim
  | brk nr _ | munmap nr _ =>
    unfold pipeNumber
    rw [nr]
    exact ⟨rfl, by decide⟩
  | mprotect nr page =>
    unfold pipeNumber
    rw [nr]
    exact ⟨by change ((pipeArgs e).arg3 == 3) = true; rw [page.protection]; rfl, by decide⟩
  | mmap nr args _ =>
    unfold pipeNumber
    rw [nr]
    refine ⟨?_, by decide⟩
    change Spec.Llama2c.mmapOk (pipeArgs e) = true
    obtain ⟨p0 | p3, m22 | m32, fd, offset⟩ := args <;>
      simp [Spec.Llama2c.mmapOk, pipeArgs, *, Spec.Llama2c.fdNone, Spec.Llama2c.PROT_NONE, Spec.Llama2c.PROT_RW,
        Spec.Llama2c.MAP_PRIVATE_ANON, Spec.Llama2c.MAP_PRIVATE_ANON_FIXED]

theorem ruleAtReply {l ds J visits p x y answers} (cur : Cursor l ds J visits p x)
    (src : Source l x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers) = .next y [])
    (eff : PipeEffects l x.machine (.reply answers) y.machine) :
    replyRule (x.machine, .reply answers) := by
  rcases src.phase with ⟨u, run⟩ | pending
  · obtain ⟨t, hit, user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current hit user)] at go
    contradiction
  obtain ⟨f, site, cont, st, regs, call⟩ := pending
  have pend : ChatPending l x := ⟨f, site, cont, st, regs, call⟩
  obtain ⟨t, e, found, phase, _⟩ := call.entry
  intro pair member
  change pair ∈ Llama2c.callAt x.machine (.reply answers) at member
  cases record : Ladder.completedSyscall Spec.P x.machine answers with
  | none => simp [Llama2c.callAt, record] at member
  | some c =>
    simp only [Llama2c.callAt, record, Option.map_some, Option.toList_some, List.mem_singleton] at member
    subst pair
    obtain ⟨tid, number, args⟩ := Llama2c.ReadCheckpoint.CheckpointSeekReply.completedSyscallOf call
      cur.phys.kernel.quiet.current found phase record
    refine ⟨tid ▸ call.current, rfl, ?_, ?_⟩
    · by_cases pipe : PendingPipe l x.machine e
      · obtain ⟨r, post⟩ := eff e pipe
        obtain ⟨c', _, rec', _, _, _, ok, _⟩ := post.completed
        cases Option.some.inj (record.symm.trans rec')
        have ne : c.number ≠ 8 := by
          rw [number]
          change pipeNumber e ≠ 8
          rcases pipe.2.2 with ⟨h | h, _⟩ | h | h <;> rw [h] <;> decide
        exact oldArgs ne ok.2.1
      · have reached : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e := ⟨t, found, phase⟩
        have shape := src.requests.other e pend pipe reached
        rw [number, args]
        exact (nonPipeArgs shape (src.noStdinSeek e pend pipe reached)).1
    · intro isOpen
      have num : pipeNumber e = 2 := number.symm.trans isOpen
      by_cases pipe : PendingPipe l x.machine e
      · rcases pipe.2.2 with ⟨h | h, _⟩ | h | h <;> rw [h] at num <;> contradiction
      · have reached : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e := ⟨t, found, phase⟩
        exact ((nonPipeArgs (src.requests.other e pend pipe reached)
          (src.noStdinSeek e pend pipe reached)).2 num).elim

end ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
