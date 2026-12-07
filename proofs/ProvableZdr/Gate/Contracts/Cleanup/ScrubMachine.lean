import ProvableZdr.Gate.Contracts.Cleanup.ScrubGuard
import ProvableZdr.Gate.Contracts.Cleanup.ScrubSuccessor

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Control
open X86 X86.UserProcess X86Proofs X86Proofs.Lift

private theorem pause_location : Control.locate 0x4000a9 = some
    ⟨⟨Img.Fn.f_400083.fn,Img.place_f_400083⟩,4,8,Img.Fn.f_400083.b4 Img.place_f_400083⟩ := by kernel_rfl

private theorem positive_remaining {h s} (progress : ScrubProgress h s) (active : selected s)
    (pc : s.RIP = 0x4000a7) : rcx.read s ≠ 0 := by
  obtain ⟨n,bound,_,count,_⟩ := progress.terminalInputs (Control.activeContext active.1 active.2) pc
  change (rcx.read s).toNat = 0x14c728 - n at count
  change n < 0x14c728 at bound
  intro zero
  rw [zero] at count
  change 0 = _ at count
  omega

theorem terminal_rep_guard_framed {h s} (active : selected s) (layout : ImageLayout h s)
    (priv : PrivateWrites s.external) (progress : ScrubProgress h s)
    (pc : s.RIP = 0x4000a7) (v : KernelState)
    (frame : GuardFrame v s) (i : StepInputs) :
    guards v.RIP (attemptState v i.bits) (Img.Fn.f_400083.b3 Img.place_f_400083) := by
  have vpc := frame.rip
  have placed : Img.place_f_400083.pc Img.Fn.f_400083.code 7 = 0x4000a7 := rfl
  simp only [Img.Fn.f_400083.b3,guards,placed,←vpc.trans pc,true_and,and_true,forall_const]
  have ctx := Control.activeContext active.1 active.2
  obtain ⟨n,small,dst,_⟩ := progress.terminalInputs ctx pc
  change n < 0x14c728 at small
  change (rdi.read s).toNat = 0x408000+n at dst
  obtain ⟨_,_,_,p⟩ := progress.stos _ ctx (by change s.RIP.toNat ∈ _; rw [pc]; decide)
  have writable := writable_gate_bss layout priv active (a := rdi.read s) (by omega) (by omega)
  have dstEq : rdi.read v = rdi.read s := frame.regValue .rdi
  have write : Writable Img.code v.external (rdi.read v) 1 := by
    rw [dstEq]
    exact (frame.writable _ _ _).mpr writable
  let t := attemptState v i.bits
  have count : rcx.read v = rcx.read s := frame.regValue .rcx
  have nonzero : rcx.read t ≠ 0 := by
    change rcx.read v ≠ 0
    rw [count]
    exact positive_remaining progress active pc
  have flags : v.RFLAGS = s.RFLAGS := congrArg Machine.ThreadContext.RFLAGS frame.context
  have direction := congrArg (fun f : X86.RFLAGS_Type => f.DF) flags
  change Guard Img.code (ForAllInputs (RepStosStepPre v.RIP 1)) (repStosStepEffect 8 v.RIP 2) t t.external
  constructor
  · apply (forAllInputs_repStosStepPre (show t.RIP = v.RIP from rfl)).2
    exact .inr ⟨direction.trans p.forward,write.1,write.2.1⟩
  · apply (writesOk_store_iff (a := rdi.read t) (len := 1) ?_).mpr write.2.2
    rw [repStosStepEffect, ite_eq_right_iff.mpr (fun h => (nonzero h).elim),repStosIterEffect_components]
    rfl

private theorem guard_pause {s} (pc : s.RIP = 0x4000a9) (i : StepInputs) :
    guards s.RIP (attemptState s i.bits) (Img.Fn.f_400083.b4 Img.place_f_400083) := by
  have placed : Img.place_f_400083.pc Img.Fn.f_400083.code 8 = 0x4000a9 := rfl
  simp only [Img.Fn.f_400083.b4,guards,placed,←pc,true_and,and_true,forall_const,Guard]
  apply WriteGuard.writesOk_of_noMem
  intro c inside a
  change c ∈ [Component.reg 0,Component.rip] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl <;> exact fun impossible => impossible

/-- A real terminal STOSB step preserves the whole machine-control invariant.
At the last byte the restored gate instruction is the actual MOV before pause. -/
theorem terminal_scrub_machine {h s w u} (inv : Invariant installed h s w)
    (active : selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u []) :
    MachineControl (h ++ [⟨s,.run i,u,[]⟩]) u := by
  let old := inv.endpoint.refined.machine
  obtain ⟨ref,execution,sid⟩ := old.user active
  have gate := old.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))
  have ins : CodeIn (codeRange s.RIP [0xf3,0xaa]) s := pc ▸ old.fetch active terminal_code
  obtain ⟨after,run,ready,repeatFlag,effect,_⟩ := pid1_stosb_effect execution (gate.mid i) ins
    (terminal_stos_guard gate pc i) (positive_remaining old.scrub active pc)
  cases (Step.Result.next.inj (run.symm.trans step)).1
  have images := terminal_scrub_images inv active pc i step
  obtain ⟨dispatcher,priv⟩ := terminal_scrub_dispatcher_private inv active pc i step
  obtain ⟨v,vRun,scrub⟩ := terminal_scrub_progress inv active pc i
  cases (Step.Result.next.inj (vRun.symm.trans step)).1
  obtain ⟨_,v,_,_,vRun,_,_,_,_,_,_,store,_⟩ := terminal_scrub_iteration inv active pc i
  cases (Step.Result.next.inj (vRun.symm.trans step)).1
  rw [Memory.writeByte_eq] at store
  have cur : u.external.current = some pid1 := by rw [store]; exact active.1
  have lookup : u.external.task? pid1 = some ref.task := by rw [store]; exact Option.get_mem ref.present
  have selected' : selected u := ⟨cur,by rw [store]; exact active.2⟩
  have pages : PrivateBacking u := old.backingPages.of_frame (by rw [store]; rfl) (by
    rw [store]
    change _ ≤ (LinuxUserProofs.Memory.writeByte _ _ _ _).nextPage
    unfold LinuxUserProofs.Memory.writeByte
    split <;> exact Nat.le_refl _)
  have code := gate_code_in_image images
  have fetch := VM.codeIn_of_space cur lookup sid code
  refine ⟨fun _ => code,?_,?_,fun _ => fetch,
    fun _ => (old.syscall active).of_fixedPart_clearRep effect.agrees.rest,?_,scrub,images,dispatcher,priv,pages⟩
  · intro initial current earlier now x mem
    apply old.mappings initial current (by cases h <;> exact earlier) (by rw [store] at now; exact now) x mem
  · intro _
    have present : (u.external.space? ref.task.space).isSome := by rw [store]; exact ref.spacePresent
    have user : ref.task.phase = .user := by
      have live := ref.user
      change ref.task.phase.isUser = true at live
      cases eq : ref.task.phase <;> simp_all [Task.Phase.isUser]
    obtain ⟨newRef,live,id⟩ := userExecution?_of cur lookup user present
    exact ⟨newRef,live,id ▸ sid⟩
  · intro _
    apply Or.inl
    have result := effect.rip
    change u.RIP = (if rcx.read s - 1 = 0 then s.RIP + 2 else s.RIP) at result
    by_cases last : rcx.read s - 1 = 0
    · have here : u.RIP = 0x4000a9 := by simp only [result,last,↓reduceIte,pc]; rfl
      refine ⟨⟨_,here ▸ pause_location,fun v view => guard_pause (s := v) (view.rip.trans here)⟩,fun _ => ready.of_inputs,?_⟩
      intro flag
      rw [repeatFlag,repIterFlag,last] at flag
      contradiction
    · have here : u.RIP = 0x4000a7 := by simp only [result,last,↓reduceIte,pc]
      refine ⟨⟨_,here ▸ terminal_location,terminal_rep_guard_framed selected' images priv scrub here⟩,fun _ => ready.of_inputs,?_⟩
      intro _
      refine ⟨by rw [here]; decide,?_⟩
      have rep : RepStringIn Img.code u.RIP := ⟨[0xf3,0xaa],by decide,by decide,here ▸ terminal_code⟩
      exact rep.repStringAt fetch

end ProvableZdr.Gate.Proof.Cleanup
