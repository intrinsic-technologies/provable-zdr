import ProvableZdr.Mallocng.ScratchDepth.Interior.WrapperIdentity
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Llama2c.Img.Evals152

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

private theorem next_of_one {t u} (one : StepsN image 1 t u) : t.step image = .next u := by
  cases one with
  | succ step rest => cases rest; exact step

local macro "wrapper_jump" sym:str backend:str place:ident fn:ident ir:ident block:ident ev:ident backendLookup:ident : tactic =>
  `(tactic| (
    intro args k stack t entered m
    have lookup : image.func $sym = some ($ir $place) :=
      Image.ofList_func (code := code) namesNodup (e := ⟨$fn,$place⟩)
        (i := entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == $sym)) rfl
    let start : Thread KernelData := ⟨$sym,0,0,⟨args,$block $place,m⟩,stack⟩
    have eqn : t.withStore m = start := by
      rw [Thread.enterFn_of_func lookup] at entered
      cases entered
      rfl
    have front : ∃ w, start.blockStep image = .ofOption (Thread.enterFn image $backend w m stack) := by
      refine ⟨?_,?jump⟩
      case jump => rw [Thread.blockStep_enter lookup,($ev),Thread.transfer_jump_fn]
    obtain ⟨w,front⟩ := front
    obtain ⟨u,en⟩ : ∃ u, Thread.enterFn image $backend w m stack = some u := by
      rw [Thread.enterFn_of_func $backendLookup]
      exact ⟨_,rfl⟩
    rw [en] at front
    refine ⟨u,eqn ▸ next_of_one (StepsN.of_blockStep (F := $ir $place) lookup front),?_⟩
    obtain ⟨_,_,_,_,shape⟩ := Thread.enterFn_eq_some en
    rw [shape]
    exact ⟨by assumption,.root⟩))

theorem malloc_wrapperJump {C : ClosureCertificate} (member : C.Member "__libc_malloc_impl") : WrapperJump "malloc" C := by
  wrapper_jump "malloc" "__libc_malloc_impl" place_malloc Fn.malloc.fn Fn.malloc.ir Fn.malloc.b0 Fn.malloc.b0_eval Malloc.func_malloc

theorem free_wrapperJump {C : ClosureCertificate} (member : C.Member "__libc_free") : WrapperJump "free" C := by
  wrapper_jump "free" "__libc_free" place_free Fn.free.fn Fn.free.ir Fn.free.b0 Fn.free.b0_eval Free.func_free

/-- A post-jump malloc certificate excludes the exported wrapper. At a repeated
    reach of its PC the actual heap and resource limits have only seen timer expiries. -/
theorem malloc_wrapperIdentity (C : ClosureCertificate) (member : C.Member "__libc_malloc_impl")
    (outside : ∀ {name addr}, C.Member name → C.userPC name addr → addr ≠ 0x40639d)
    (rule : KernelState × Decision → Prop) : AdmittedProperty "malloc" (mallocSpec rule) (WrapperIdentity 0x40639d) := by
  intro l entry start stack c args t pre enter ag run only floor sockets zombies
  have walked := admitted_walk (public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  intro now x inside same
  exact wrapperIdentity_of_walk walked ag run only enter (malloc_wrapperJump member) outside (by decide) inside same

end ProvableZdr.Mallocng.ScratchDepth.Interior
