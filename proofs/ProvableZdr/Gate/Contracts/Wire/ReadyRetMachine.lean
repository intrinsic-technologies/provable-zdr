import ProvableZdr.Gate.Contracts.Wire.ReadyMachine
import ProvableZdr.Gate.Contracts.Wire.WrapperReturn
import ProvableZdr.Gate.Proof.Successor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Proof.Control

private theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by simpa using List.all_eq_true.mp check c mem

private theorem ret_instruction {s : KernelState} {tsc pfp} (pc : s.RIP = 0x400170)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  refine ⟨⟨wrapperRetLocation true,pc ▸ (by kernel_rfl),?_⟩,fun _ => mid.of_inputs,?_⟩
  · intro t view j
    have rip : t.RIP = 0x400170 := view.rip.trans pc
    have access : Readable t.external (stackPtr t) 8 := by
      rw [view.stackPtr]; exact (view.readable _ _).mpr read
    have word : stackTop t = stackTop s := view.stackTop
    have pre : ForAllInputs (DataRetPre 0x400170) (attemptState t j.bits) :=
      (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr ⟨access,by change (stackTop t).toNat < _; rw [word]; exact low⟩
    rw [rip]
    simp [wrapperRetLocation,Img.Fn.f_400160.b2,guards, show Img.place_f_400160.pc Img.Fn.f_400160.code 5 = 0x400170 from rfl]
    refine ⟨pre,writesOk_noMem ?_⟩
    exact writes_not_mem (by kernel_rfl)
  · intro repeated
    rw [next.ready.repeatClear] at repeated
    contradiction

/-- At the live write RET, the saved stack word discharges the only memory
guard. A packet kernel update transports the image and prior wipe observations. -/
theorem ready_ret_machine {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (frame : PacketKernelUpdate e.before e.after) (active : selected e.after) (pc : e.after.RIP = 0x400170)
    (setup : VM.SyscallSetup e.after) {tsc pfp} (next : ReadyToStepAt tsc pfp e.after)
    (read : Readable e.after.external (stackPtr e.after) 8) (low : (stackTop e.after).toNat < LinuxUserProofs.Memory.userLimit) :
    MachineControl (h ++ [e]) e.after := by
  let m := inv.endpoint.refined.machine
  have bytes := (packet_kernel_facts inv.endpoint frame).gateByte
  obtain ⟨⟨old,ph,cur,sockets,pre,_,update⟩⟩ := frame
  have found : e.after.external.task? pid1 = some {old with phase := ph} := by rw [update,task?_setTask]; rfl
  have spaces : e.after.external.spaces = e.before.external.spaces := by rw [update]; rfl
  have backing : e.after.external.backing = e.before.external.backing := by rw [update]; rfl
  have files : e.after.external.fileSystem = e.before.external.fileSystem := by rw [update]; rfl
  have captured := activeContext active.1 active.2
  have preserve {a b v} (before : filled e.before a b v) : filled e.after a b v :=
    fun addr lo hi => (bytes addr).trans (before addr lo hi)
  have scrub : ScrubProgress (h ++ [e]) e.after := by
    constructor
    · intro ctx live site
      cases Option.some.inj (captured.symm.trans live)
      exact (show (0x400170 : BitVec 64).toNat ∉ ReleasePC.stos by decide) (pc ▸ site) |>.elim
    · intro pre edge tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
      · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
        exact preserve progress.observed
      · have eqn : h ++ [e] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
        exact m.scrub.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live site a n v progress
    · intro paused
      apply preserve
      apply m.scrub.terminal
      rcases paused with ⟨ctx,live,cut⟩ | ⟨z,member,pause⟩
      · cases Option.some.inj (captured.symm.trans live)
        exact (show (0x400170 : BitVec 64).toNat ∉ ReleasePC.pauseLoop by decide) (pc ▸ cut) |>.elim
      · rcases List.mem_append.mp member with past | last
        · exact .inr ⟨z,past,pause⟩
        · obtain rfl := List.mem_singleton.mp last
          exact .inl pause
    · rintro (⟨ctx,live,rep | loop⟩ | ⟨t,ent,lookup,phase,_⟩)
      · cases Option.some.inj (captured.symm.trans live)
        change e.after.RIP = _ at rep
        rw [pc] at rep; contradiction
      · cases Option.some.inj (captured.symm.trans live)
        exact (show (0x400170 : BitVec 64).toNat ∉ ReleasePC.pauseLoop by decide) (pc ▸ loop) |>.elim
      · have user := active.2
        simp only [lookup,Option.any_some] at user
        rcases phase with ph | ph <;> simp [ph,Task.Phase.isUser] at user
  have images : ImageLayout (h ++ [e]) e.after := by
    obtain ⟨arg,cfg,choice,vm,boot,atVM,bound,map⟩ := m.images.source
    refine ⟨?_,arg,cfg,choice,vm,?_,?_,backing ▸ bound,?_⟩
    · intro t lookup
      obtain rfl := Option.some.inj (found.symm.trans lookup)
      exact m.images.taskSpace old pre
    · cases h <;> exact boot
    · simpa only [KernelData.space?,spaces] using atVM
    · simpa only [backing] using map
  apply Successor.machine_of_layout images scrub (Successor.dispatcher_main active (pc ▸ (by decide)))
  · exact ⟨by simpa only [KernelData.space?,spaces] using m.privateWrites.anonymous,
      by simpa only [KernelData.space?,spaces,files] using m.privateWrites.disjoint⟩
  · exact m.backingPages.of_frame (by simp only [KernelData.space?,spaces]) (by rw [backing]; exact Nat.le_refl _)
  · exact fun _ => setup
  · exact fun _ => .inl (ret_instruction pc next read low)

end ProvableZdr.Gate.Contracts.Wire
