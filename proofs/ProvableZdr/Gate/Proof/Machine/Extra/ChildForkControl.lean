import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkStore
import ProvableZdr.Gate.Contracts.CallSetup.OrdinaryEffect

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The attempt completes in user mode and leaves the system call controls intact. -/
def OrdinarySetup (tid : Tid) (s : KernelState) (i : StepInputs) (u : KernelState) : Prop :=
  VM.SyscallSetup u ∧ Bridge.Ordinary tid s i u ∧ u.external.tasks = s.external.tasks

/-- A measured ordinary instruction preserves LSTAR and EFER.SCE in the
actual child CPU state. Fetch and execute the bytes in the selected space. -/
private theorem setup_effect {s u : KernelState} {tid i es addr bs pre effect}
    (ref : KernelData.UserExecution s.external tid) (code : CodeIn Img.code s)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (pc : s.RIP = addr)
    (text : ∀ x ∈ codeRange addr bs, x ∈ Img.code) (free : refusalFree bs = true)
    (short : bs.length < 2^32) (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange addr bs) effect)
    (guard : pre (attemptState s i.bits)) : OrdinarySetup tid s i u := by
  have fetch : CodeIn (codeRange addr bs) s := fun x hx => code x (text x hx)
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bs) s from pc ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v,ran,_,holds⟩ := engineStep_of_stepEffect s tid ref i (user_execution_lookup ref) ready
    model fetch guard (refusal_of_codeAt s bs free bytes low)
  obtain ⟨states,_⟩ := Step.Result.next.inj (edge.symm.trans ran)
  obtain ⟨_,backing⟩ := holds.agrees.grow
  refine ⟨states ▸ setup.of_fixedPart holds.agrees.rest,?_,?_⟩
  rotate_left
  · rw [states,backing]
  exact CallSetup.ordinary_of_accepted_effect ref (user_execution_lookup ref) ready model fetch guard
    (refusal_of_codeAt s bs free bytes low) edge

theorem setup_census {s u : KernelState} {tid i es} (ref : KernelData.UserExecution s.external tid)
    (code : CodeIn Img.code s) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (row : FastEffectSite)
    (pc : s.RIP = row.pc) (guard : row.pre (attemptState s i.bits)) : OrdinarySetup tid s i u :=
  setup_effect ref code ready setup edge pc row.text row.free row.short (row.model _ _) guard

theorem setup_ret {s u : KernelState} {tid i es addr target} (ref : KernelData.UserExecution s.external tid)
    (code : CodeIn Img.code s) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (pc : s.RIP = addr)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) (read : Readable s.external (stackPtr s) 8)
    (saved : memLoad s.external (stackPtr s) 64 = target) (low : target.toNat < LinuxUserProofs.Memory.userLimit) :
    OrdinarySetup tid s i u :=
  setup_effect ref code ready setup edge pc text (by decide) (by decide)
    (StepEffectAt.of_models (fun _ => ret_effect_step_data addr) _ _)
    ((forAllInputs_dataRetPre (s := attemptState s i.bits) (p := addr) pc).mpr ⟨read,by
      change (memLoad s.external (stackPtr s) 64).toNat < _; rwa [saved]⟩)

theorem setup_jcc {s u : KernelState} {tid i es addr} (ref : KernelData.UserExecution s.external tid)
    (code : CodeIn Img.code s) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (pc : s.RIP = addr) (cc : BitVec 4) (disp : BitVec 32)
    (text : ∀ x ∈ codeRange addr (0x0f :: jccOpcode32 cc :: immBytes 32 disp), x ∈ Img.code)
    (free : refusalFree (0x0f :: jccOpcode32 cc :: immBytes 32 disp) = true)
    (low : (branchTarget addr 6 (disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit) :
    OrdinarySetup tid s i u := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  exact setup_effect ref code ready setup edge pc text free (by simp [immBytes]) (jcc_rel32_effect_step (σ := KernelData) addr cc disp)
    ⟨pc,fun _ => low⟩

theorem setup_call {s u : KernelState} {tid i es} (ref : KernelData.UserExecution s.external tid)
    (code : CodeIn Img.code s) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (site : DupCall) (pc : s.RIP = site.pc)
    (stack : stackPtr s = 0x4479d0) (memory : ForkMemory s tid) : OrdinarySetup tid s i u := by
  have slot : pushAddr s = 0x4479c8 := by rw [pushAddr,stack]; decide
  have write : Accessible .Memory_Write s.external (pushAddr s) 8 := by
    rw [slot]
    apply memory.access ref _ (.inr rfl)
    have inside : ∀ n : Fin 8, Pid1BssAddress (0x4479c8 + n.val) := by decide +kernel
    exact fun n lt => inside ⟨n,lt⟩
  have low : (branchTarget site.pc 5 (site.disp.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit := by
    cases site <;> decide +kernel
  exact setup_effect ref code ready setup edge pc
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildCall ProvableZdr.Gate.Proof.Extra.ChildTrack.text) site)
    (by cases site <;> decide +kernel) (by simp [encodeCallRel32,immBytes])
    (StepEffectAt.of_models (fun eq => call_rel32_effect_step_data site.pc site.disp (eq ▸ low)) _ _)
    ((forAllInputs_dataStorePre (addr := pushAddr) (len := 8) (s := attemptState s i.bits) pc).mpr
      ⟨by change (pushAddr s).toNat + 8 ≤ _; rw [slot]; decide,write⟩)

/-- The two descriptor loads and the reporter's status load read the signed
word at RBX plus their respective displacements. -/
theorem setup_descriptor {s u : KernelState} {tid i es} (ref : KernelData.UserExecution s.external tid)
    (code : CodeIn Img.code s) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (site : DescriptorLoad) (pc : s.RIP = site.row.pc)
    (base : s.regValue .rbx = 0x44e040) (word : BitVec 32)
    (bytes : taskBytes s tid site.addr.toNat (leBytes 4 word.toNat)) : OrdinarySetup tid s i u := by
  obtain ⟨read,_⟩ := operand_of_taskBytes (n := 4) word (by decide) ref.selected bytes
  let am := AddrMode.base 3 (.d32 site.disp)
  have address : am.addr (attemptState s i.bits) (site.row.pc + (7 : BitVec 64)) = site.addr := by
    change s.regValue .rbx + _ = _
    rw [base]
    cases site <;> rfl
  have guard := (forAllInputs_dataLoadPre (addr := fun m => am.addr m (site.row.pc + (7 : BitVec 64)))
    (s := attemptState s i.bits) (len := 4) pc).mpr (by rw [address]; exact read)
  exact setup_census ref code ready setup edge site.row pc (by cases site <;> exact guard)

theorem setup_flag {s u : KernelState} {tid i es} (ref : KernelData.UserExecution s.external tid)
    (code : CodeIn Img.code s) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (edge : Engine.step P s (.run i) = .next u es) (pc : s.RIP = 0x404444)
    (access : Accessible .Memory_Write s.external 0x44e000 1) : OrdinarySetup tid s i u := by
  let am := AddrMode.rip (Img.place_f_4011a0.rel32 Img.Fn.f_4011a0.code 63)
  have address : storeAddrAt 0x404444 am (3 + am.tail.length) (attemptState s i.bits) = 0x44e000 := by
    change (0x40444b : BitVec 64) + _ = _
    decide +kernel
  apply setup_census ref code ready setup edge F4011a0P13.row404444 pc
  apply (forAllInputs_dataStorePre (s := attemptState s i.bits) pc).mpr
  change (storeAddrAt 0x404444 am _ (attemptState s i.bits)).toNat + 1 ≤ _ ∧ _
  rw [address]
  exact ⟨by decide,access⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
