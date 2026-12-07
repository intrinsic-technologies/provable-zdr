import ProvableZdr.Llama2c.ChatLoop.Output.FirstPipeCall

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio StdoutWrite

/-- The callback installs its writer and line mode, pushes the nested return
    address and leaves both pipes alone across the accepted ioctl. -/
structure Prefix (c inner : Call) : Prop where
  pipes : inner.mem.pipes=c.mem.pipes
  space : Memory.space inner.mem=Memory.space c.mem
  load : ∀ p n, p.toNat+n/8 ≤ Memory.userLimit →
    (∀ w ∈ writes c, Apart c.mem p (n/8) w.1 w.2) → memLoad inner.mem p n=memLoad c.mem p n

theorem Probed.prefix {a before m inner} (io : Probed a before m)
    (child : Child a.caller Syscalls.Errno.ENOTTY.result m inner) : Prefix a.caller inner := by
  obtain ⟨prior,time,entered⟩ := io.entered
  have phases := entered.trans io.resumed
  have motion := phases.memory (entered.current.symm.trans io.current)
  have hs := motion.1.trans time.memory.1
  have hb := motion.2.trans time.memory.2.1
  have install := installedFrame a.caller
  have stores := childFrame a.caller Syscalls.Errno.ENOTTY.result m
  rw [←child.memory] at stores
  have view : Memory.space m = Memory.space a.caller.mem := (congrArg (·.getD {}) hs).trans install.space
  refine ⟨?_,stores.space.trans view,?_⟩
  · have timerPipes {x y : KernelData} (shift : TimersExpired x y) : y.pipes=x.pipes := by
      induction shift with
      | refl => rfl
      | expire _ _ _ _ _ ih => exact ih
    have phasePipes : m.pipes=prior.pipes := by obtain ⟨_,_,_,_,_,eq⟩ := phases; rw [eq]; rfl
    obtain ⟨_,nestedStore⟩ := stores.eq
    obtain ⟨_,installedStore⟩ := install.eq
    have unchanged : (installed a.caller).pipes=a.caller.mem.pipes := by rw [installedStore]
    rw [nestedStore]
    exact phasePipes.trans ((timerPipes time).trans unchanged)
  · intro p n low away
    have original := install.load low (by
      intro w member; obtain rfl := List.mem_singleton.mp member; exact away _ (by simp [writes]))
    have nested := stores.load low (by
      intro w member
      exact Apart.of_space' view (away _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))))
    exact nested.trans ((Musl.memLoad_of_memory hs hb p n).trans original)

end ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
