import ProvableZdr.Llama2c.Launch.Basic
import ProvableZdr.Llama2c.Img.Load
import X86Proofs.Lift.Sections

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86.UserProcess X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM ProvableZdr.Spec

/-- The current user processor can resume the linked code. Only the code map of an image is
    used by `CodeInSpace`, so this also applies to a certified view of the same code. -/
structure Reentry (s : KernelState) : Prop where
  cpl : s.CPL = 3
  thread : ThreadReady (ThreadContext.capture s)
  processor : ProcessorReady s
  syscall : SyscallSetup s
  code : ∀ (img : Image KernelData), img.code = Llama2c.Img.code →
    ∀ task, s.external.currentTask? = some task → CodeInSpace img s.external task.space

theorem Reentry.atLaunch (l : Launch) : Reentry l.initial := by
  obtain ⟨program, choice, read, _, loaded⟩ := l.ok.loaded
  have eq := load_ok_eq_build loaded (engineStatic read)
  let initial := Loader.build Machine.Profile.platform program Llama2c.input l.launch choice l.tid none
  have ready : Reentry initial := by
    refine ⟨build_CPL .., build_ready .., build_processorReady .., build_syscallSetup .., ?_⟩
    intro img linked task current
    obtain ⟨t, found, _, space, _⟩ := build_task program Llama2c.input l.launch choice l.tid none
    have current' : initial.external.currentTask? = some t := by
      simp only [KernelData.currentTask?, initial, build_current, Option.bind_some, found]
    obtain rfl := Option.some.inj (current'.symm.trans current)
    rw [space]
    have bytes : CodeLoaded Gate.engineElf img.code = true := by
      rw [linked]
      exact Llama2c.Img.codeLoaded
    rw [← show l.initial = initial from eq]
    exact codeInSpace_of_loadedWith l.ok.loaded bytes
  exact eq ▸ ready

/-- Four bytes at each cut suffice to recognize its first opcode. The bytes come from the
    executable section already checked by the loader. -/
private noncomputable def cutBytes (c : Cut) : List UInt8 :=
  chunkedRead Llama2c.Img.load1Section.bytes (c.pc.toNat - 0x401000) 4

private theorem cutBytes_subset (c : Cut) :
    ∀ x ∈ codeRange c.pc (cutBytes c), x ∈ Llama2c.Img.code :=
  codeRange_sub_section (s := Llama2c.Img.load1Section) (.head _) (c.pc.toNat - 0x401000) 4
    rfl (by decide +kernel) (by cases c <;> decide +kernel) (by cases c <;> rfl)

/-- From the native VM at the end of a leg, recover all physical re-entry facts at once.
    Every cut's linked opcode rules out being part-way through a REP instruction. -/
theorem Reentry.ofRunning {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (linked : img.code = Llama2c.Img.code) {x : State img} {tid : Tid} {th : Thread KernelData}
    (ag : Agrees G.lifting x) (run : Running x tid th) (c : Cut) (rip : x.machine.RIP = c.pc) :
    Reentry x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, cpl, ready, _⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid, resident, tasks⟩, processor, syscall⟩ := ag.machine ⟨tid, _, run.position⟩
  obtain ⟨t, found', space⟩ := tasks tid _ run.position
  have same := Option.some.inj (found'.symm.trans found)
  subst t
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeating
    have rep := ready.rep repeating
    apply rep.not_of_codeIn code (ib := cutBytes c)
    · cases c <;> decide +kernel
    · rw [rip, linked]
      exact cutBytes_subset c
    · cases c <;> decide +kernel
    · cases c <;> decide +kernel
  refine ⟨cpl, ready.threadReady clear, processor, syscall, ?_⟩
  intro img' linked' task' current
  have sel : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, run.current, found]
  obtain rfl := Option.some.inj (sel.symm.trans current)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked', ← linked]

/-- Start a VM at any registered block at the physical RIP with the caller's abstract frames.
    The abstract stack's return masks and signal resumptions are checked by the same lifting. -/
theorem Reentry.enterAt {img : Image KernelData} (G : Image.Instrs engineMachine img)
    (linked : img.code = Llama2c.Img.code) {s : KernelState} (r : Reentry s) {tid : Tid} {task : Task}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (user : task.phase = .user) {f : Sym} {b : Nat} {stack : List (Frame KernelData)}
    (pc : img.blockAddr f b = some s.RIP) (accepted : G.lifting.StackOk f stack)
    (signals : SignalsOk G.lifting stack) {th : Thread KernelData}
    (entered : Thread.enter img f b (argsOf (ThreadContext.capture s)) s.external stack = some th) :
    Agrees G.lifting (launchThread img s tid (some th)) ∧
      Running (launchThread img s tid (some th)) tid th := by
  have pos : (launchThread img s tid (some th)).positions tid = some (.user th) := by
    simp [launchThread]
  have selected : ∀ t p, (launchThread img s tid (some th)).positions t = some p →
      t = tid ∧ p = .user th := by
    intro t p h
    by_cases same : t = tid
    · subst t
      exact ⟨rfl, Option.some.inj (h.symm.trans pos)⟩
    · simp [launchThread, same] at h
  have resident := r.code img linked task (by simp [KernelData.currentTask?, current, found])
  refine ⟨⟨fun _ => ⟨⟨task.space, resident, ?_⟩, r.processor, r.syscall⟩, ?_⟩,
    ⟨current, pos, task, found, user⟩⟩
  · intro t p hp
    obtain ⟨rfl, _⟩ := selected t p hp
    exact ⟨task, found, rfl⟩
  · intro t p hp
    obtain ⟨rfl, rfl⟩ := selected t p hp
    have boundary := G.lifting.enter s.external (r.thread.readyIn img.code) pc accepted entered
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some entered
    exact ⟨task, ThreadContext.capture s, found, user ▸ userContext?_user current,
      r.thread.readyIn img.code, boundary, signals, rfl, fun _ => r.cpl⟩

end ProvableZdr.Llama2c.Composition.Concrete
