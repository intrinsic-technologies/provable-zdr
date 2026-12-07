import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionRet

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

/-- The seven post-dup and reporter SYSCALL instructions create their
actual pending kernel entry. RAX, the arguments, and the physical return
word survive the switch to the entry's saved context. -/
theorem service_issue {s : KernelState} {tid p j} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (number : ServiceNumbers s tid)
    (fd : ReporterFd s tid p) (caller : ReporterReturn s tid) (ref : KernelData.UserExecution s.external tid)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s) (pc : s.RIP.toNat = svc.wrapper.sys) :
    let u := Syscall.pending s tid ref.task i.bits
    let entry := Syscall.entryOf (attemptState s i.bits)
    Engine.step P s (.run i) = .next u [] ∧ Holds rules tid p (svc.region.phase j) u ∧
      ServiceNumbers u tid ∧ ReporterFd u tid p ∧ ReporterReturn u tid ∧
      ReporterWriteFrame s u tid ∧ ∀ r : Syntax.Reg, r.fin.val ≠ 1 → r.fin.val ≠ 11 → entry.context.get r = s.regValue r := by
  let u := Syscall.pending s tid ref.task i.bits
  let entry := Syscall.entryOf (attemptState s i.bits)
  let updated := {ref.task with phase := Task.Phase.syscall entry}
  let addr := BitVec.ofNat 64 svc.wrapper.sys
  have exactAddr : addr.toNat = svc.wrapper.sys := by cases svc <;> rfl
  have hit := BitVec.toNat_inj.mp (pc.trans exactAddr.symm)
  have previous := TaskAt.lookup ref.toTaskAt
  have installed : u.external.task? tid = some updated := by simp [u,updated,entry,Syscall.pending,Syscall.entryOf,task?_setTask]
  have ip : entry.returnPoint.rip.toNat = svc.wrapper.sys + 2 := by
    unfold entry
    rw [Syscall.entryOf_returnPoint]
    change (BitVec.add s.RIP 2).toNat = _
    rw [hit]
    cases svc <;> rfl
  have img := VM.codeIn_of_space ref.selected previous rfl image
  have text : ∀ x ∈ codeRange addr [0x0f,0x05], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (addr.toNat - 0x400000) 2
    all_goals cases svc <;> decide +kernel
  have fetch : CodeIn (codeRange s.RIP [0x0f,0x05]) s := by rw [hit]; exact fun x hx => img x (text x hx)
  obtain ⟨code,low⟩ := codeAt_of_codeIn fetch (by decide) (by decide)
  refine ⟨Syscall.engineStep_syscall s tid ref.task i ref.selected previous (Procs.user_of_isUser ref.user)
    ref.spacePresent ready setup.lstar setup.sce code low,?_⟩
  have registers (r : Syntax.Reg) (ne1 : r.fin.val ≠ 1) (ne11 : r.fin.val ≠ 11) : entry.context.get r = s.regValue r := by
    change (Syscall.afterSyscall (attemptState s i.bits)).GPR[_] = s.GPR[_]
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by exact ne11.symm), Vector.getElem_set_ne _ _ (by exact ne1.symm)]
  have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte,previous,installed,Option.bind_eq_bind,Option.bind_some]
    rfl
  have saved : taskResume? u tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by simp [taskResume?,installed,updated]
  have nr : (entry.context.get .rax).toNat = svc.wrapper.nr :=
    (congrArg BitVec.toNat (registers .rax (by decide) (by decide))).trans (number svc _ (resume_live ref) (.inl ⟨rfl,pc⟩))
  have sp := registers .rsp (by decide) (by decide)
  obtain ⟨ret,member,word⟩ := wrapper_return_word svc.region held ref pc (by cases svc <;> decide +kernel)
    (by cases svc <;> decide +kernel)
  have region : ∀ r, taskResume? u tid = some r → InRegion u tid svc.region.body svc.region.wrappers r := by
    intro r hr
    cases Option.some.inj (saved.symm.trans hr)
    refine .inr ⟨svc.wrapper,svc.member,ret,member,?_,.inr ⟨rfl,ip,?_⟩⟩
    · simpa only [sp,taskBytes,bytes] using word
    · change ((entry.context.get .rax).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,nr,Nat.mod_eq_of_lt (show svc.wrapper.nr < 2^32 by cases svc <;> decide +kernel)]
  have noBlock : BlockedAt u tid p := by
    intro t e w found phase
    cases Option.some.inj (installed.symm.trans found)
    change Task.Phase.syscall entry = .blocked e w at phase
    cases phase
  have tableAt (k : Fin 4) (old : SetupRow s tid p k) (route : ∀ r, taskResume? u tid = some r → ArmPosition u tid k.val r) :
      SetupRow u tid p k := by
    intro r hr
    obtain ⟨table,_,cwd,input,output,status,flag⟩ := old _ (resume_live ref)
    obtain ⟨t,tab,fi,fo,a,b,fin,fout,ht,lookups⟩ := table
    cases Option.some.inj (previous.symm.trans ht)
    have files (n : Nat) : descriptorFile? u tid n = descriptorFile? s tid n := by
      simp only [descriptorFile?,installed,previous,Option.bind_eq_bind,Option.bind_some]
      rfl
    have flags (n : Nat) : descriptorCloexec u tid n = descriptorCloexec s tid n := by
      simp only [descriptorCloexec,installed,previous,Option.bind_eq_bind,Option.bind_some]
      rfl
    refine ⟨⟨updated,tab,fi,fo,a,b,fin,fout,installed,lookups⟩,route r hr,?_,
      (files _).trans input,(files _).trans output,(files _).trans status,(flags _).trans flag⟩
    obtain ⟨t,fs,ht,hfs,root⟩ := cwd
    cases Option.some.inj (previous.symm.trans ht)
    exact ⟨updated,fs,installed,hfs,root⟩
  refine ⟨?_,?_,?_,?_,?_,registers⟩
  · cases side : svc.region with
    | post =>
      rw [side] at held region
      exact ⟨⟨fun r hr => .inr (.inr ⟨rfl,region r hr⟩),fun _ => noBlock⟩,
        tableAt 3 held.2 (fun r hr => .inr (.inr (.inl ⟨rfl,region r hr⟩)))⟩
    | reporter =>
      rw [side] at held region
      have load : ReporterLoad u tid p := by
        intro r hr pending _
        cases Option.some.inj (saved.symm.trans hr)
        cases pending
      exact ⟨⟨⟨region,load⟩,fun _ => noBlock⟩,tableAt j held.2.1 (fun r hr => .inr (.inr (.inr (region r hr)))),load⟩
  · intro k r hr sys
    cases Option.some.inj (saved.symm.trans hr)
    rcases sys with ⟨bad,_⟩ | ⟨_,atPc⟩
    · cases bad
    · have equal : svc.wrapper.sys = k.wrapper.sys := by have h := ip.symm.trans atPc; omega
      have unique : ∀ a ∈ childServices, ∀ b ∈ childServices, a.wrapper.sys = b.wrapper.sys → a = b := by decide +kernel
      cases unique svc svc.listed k k.listed equal
      exact nr
  · intro r hr member
    cases Option.some.inj (saved.symm.trans hr)
    change entry.returnPoint.rip.toNat ∈ reporterFdPcs at member
    rw [ip] at member
    have was : svc.wrapper.sys + 2 ∈ reporterFdPcs → svc.wrapper.sys ∈ reporterFdPcs := by cases svc <;> decide +kernel
    exact (congrArg BitVec.toNat (registers .rdi (by decide) (by decide))).trans (fd _ (resume_live ref)
      (by change s.RIP.toNat ∈ reporterFdPcs; rw [pc]; exact was member))
  · intro r hr w wm after
    cases Option.some.inj (saved.symm.trans hr)
    have atNew : svc.wrapper.sys + 2 ∈ w.pcs ∨ svc.wrapper.sys + 2 = w.sys + 2 := by
      rcases after with h | ⟨_,h⟩
      · exact .inl (ip ▸ h)
      · exact .inr (ip.symm.trans h)
    have before : ∀ w ∈ failWrappers, (svc.wrapper.sys + 2 ∈ w.pcs ∨ svc.wrapper.sys + 2 = w.sys + 2) →
        svc.wrapper.sys ∈ w.pcs := by cases svc <;> decide +kernel
    have word := caller _ (resume_live ref) w wm (.inl (by
      change s.RIP.toNat ∈ _; rw [pc]; exact before w wm atNew))
    change taskBytes u tid (entry.context.get .rsp).toNat _
    change taskBytes s tid (s.regValue .rsp).toNat _ at word
    simpa only [sp,taskBytes,bytes] using word

  · intro r hr
    cases Option.some.inj (saved.symm.trans hr)
    exact ⟨registers .rdi (by decide) (by decide),registers .rsi (by decide) (by decide),registers .rdx (by decide) (by decide)⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
