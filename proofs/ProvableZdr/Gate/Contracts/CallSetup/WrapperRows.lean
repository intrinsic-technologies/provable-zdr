import ProvableZdr.Gate.Contracts.CallSetup.WrapperPrelude

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

private abbrev NumberAt (pc number : BitVec 64) :=
  ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → u.regValue .rax = number

/-- Each non-final instruction leads to the next listed instruction. The
last one reaches SYSCALL and writes its number to EAX. -/
private inductive Rows (issue number : BitVec 64) : BitVec 64 → List (BitVec 64) → Prop where
  | last {pc} : StackNeutralInstruction pc issue → NumberAt pc number → Rows issue number pc [pc]
  | cons {pc next tail} : StackNeutralInstruction pc next → next ≠ issue →
      Rows issue number next tail → Rows issue number pc (pc :: tail)

private theorem Rows.head {issue number pc pcs} (r : Rows issue number pc pcs) : pc ∈ pcs := by
  cases r <;> exact List.mem_cons_self

private theorem Rows.lookup {issue number pc pcs ip} (r : Rows issue number pc pcs) (place : ip ∈ pcs) :
    ∃ next, (next ∈ pcs ∨ next = issue) ∧ StackNeutralInstruction ip next ∧
      (next = issue → NumberAt ip number) := by
  induction r with
  | last step nr =>
    have eq : ip = _ := List.mem_singleton.mp place
    subst ip
    exact ⟨issue,.inr rfl,step,fun _ => nr⟩
  | cons step skip rest ih =>
    rcases List.mem_cons.mp place with rfl | after
    · exact ⟨_,.inl (List.mem_cons_of_mem _ rest.head),step,fun hit => (skip hit).elim⟩
    · obtain ⟨j,ins,run,nr⟩ := ih after
      exact ⟨j,ins.imp (List.mem_cons_of_mem _) id,run,nr⟩

private def ofRows {entry issue number sites} (code : Rows issue number entry sites)
    (fits : (number.setWidth 32).setWidth 64 = number) (distinct : entry ≠ issue) (measured : issue ∈ syscallPCs) (retSite : WrapperRetSite (issue+2)) : SyscallPrelude where
  entry := entry
  issue := issue
  number := number
  numberFits := fits
  sites := sites
  begins := code.head
  distinct := distinct
  measured := measured
  retSite := retSite
  frame pc mem := by
    obtain ⟨next,inside,step,_⟩ := code.lookup mem
    exact ⟨next,inside,step⟩
  syscallNumber m sel mem run dest := by
    obtain ⟨next,_,row,numbered⟩ := code.lookup mem
    exact numbered ((row.frame m sel rfl run).1.symm.trans dest) m sel rfl run

local macro "neutral " offset:num "," bytes:term "," width:num "," step:term "," model:term : tactic =>
  `(tactic|
    (apply stackNeutral_of_effect (bytes := $bytes)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) $offset $width <;> decide +kernel)
      (by decide +kernel) (by decide) (by decide)
      (fun _ => StepEffectAt.of_model $step _ _) (fun _ => StepExactAt.of_model $model _ _)
      (fun _ => rfl) (fun _ => by simp <;> decide) (fun _ _ => rfl)))

local macro "load_number " pc:num "," bytes:term "," nr:num : tactic =>
  `(tactic|
    (intro h s i u es m sel ip run
     have code : ∀ x ∈ codeRange $pc $bytes, x ∈ Img.code := by
       apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
         (by simp [Img.sections]) ($pc - 0x400000) 5 <;> decide +kernel
     obtain ⟨task,live,_⟩ := m.user sel
     have ready := (m.gateAt sel (ip ▸ (by decide)) (ip ▸ (by decide))).ready (ip ▸ (by decide)) i
     have fetch := m.fetch sel code
     obtain ⟨enc,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP $bytes) s from ip ▸ fetch)
       (by decide) (by decide)
     obtain ⟨v,actual,_,holds,_⟩ := engineStep_of_stepExact s pid1 task i live ready
       (StepEffectAt.of_model (mov_r32_imm32_effect_step $pc 0xb8 (by decide) $nr) i.tsc i.pageFaultPresent)
       (StepExactAt.of_model (mov_r32_imm32_effect_exact $pc 0xb8 (by decide) $nr) i.tsc i.pageFaultPresent)
       fetch ip (refusal_of_codeAt s $bytes (by decide) enc low)
     cases (Step.Result.next.inj (actual.symm.trans run)).1
     exact holds.writes))

def readPrelude : SyscallPrelude := by
  apply ofRows (entry := 0x4000c0) (issue := 0x4000ce) (number := 0)
    (sites := [0x4000c0,0x4000c3,0x4000c6,0x4000c9]) _ (by decide) (by decide) (by decide +kernel) (by unfold WrapperRetSite; decide +kernel)
  apply Rows.cons (next := 0x4000c3) (by neutral 0xc0, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x4000c0 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x4000c0 0x45 0xd2 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x4000c6) (by neutral 0xc3, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x4000c3 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x4000c3 0x45 0xc0 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x4000c9) (by neutral 0xc6, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x4000c6 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x4000c6 0x45 0xc9 (by decide) (by decide))) (by decide)
  exact .last (by neutral 0xc9, [0xb8,0x0,0x0,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x4000c9 0xb8 (by decide) 0x0),
    (mov_r32_imm32_effect_exact 0x4000c9 0xb8 (by decide) 0x0)) (by load_number 0x4000c9, [0xb8,0x0,0x0,0x0,0x0], 0)

def getrandomPrelude : SyscallPrelude := by
  apply ofRows (entry := 0x400140) (issue := 0x400155) (number := 318)
    (sites := [0x400140,0x400145,0x400147,0x40014a,0x40014d,0x400150]) _ (by decide) (by decide) (by decide +kernel) (by unfold WrapperRetSite; decide +kernel)
  apply Rows.cons (next := 0x400145) (by neutral 0x140, [0xbe,0x20,0x0,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x400140 0xbe (by decide) 0x20),
    (mov_r32_imm32_effect_exact 0x400140 0xbe (by decide) 0x20)) (by decide)
  apply Rows.cons (next := 0x400147) (by neutral 0x145, [0x31,0xd2], 2,
    (xor_r32_r32_effect_step 0x400145 0xd2 (by decide)),
    (xor_r32_r32_effect_exact 0x400145 0xd2 (by decide))) (by decide)
  apply Rows.cons (next := 0x40014a) (by neutral 0x147, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x400147 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400147 0x45 0xd2 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x40014d) (by neutral 0x14a, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x40014a 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x40014a 0x45 0xc0 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x400150) (by neutral 0x14d, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x40014d 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x40014d 0x45 0xc9 (by decide) (by decide))) (by decide)
  exact .last (by neutral 0x150, [0xb8,0x3e,0x1,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x400150 0xb8 (by decide) 0x13e),
    (mov_r32_imm32_effect_exact 0x400150 0xb8 (by decide) 0x13e)) (by load_number 0x400150, [0xb8,0x3e,0x1,0x0,0x0], 318)

def writePrelude : SyscallPrelude := by
  apply ofRows (entry := 0x400160) (issue := 0x40016e) (number := 1)
    (sites := [0x400160,0x400163,0x400166,0x400169]) _ (by decide) (by decide) (by decide +kernel) (by unfold WrapperRetSite; decide +kernel)
  apply Rows.cons (next := 0x400163) (by neutral 0x160, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x400160 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400160 0x45 0xd2 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x400166) (by neutral 0x163, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x400163 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400163 0x45 0xc0 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x400169) (by neutral 0x166, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x400166 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400166 0x45 0xc9 (by decide) (by decide))) (by decide)
  exact .last (by neutral 0x169, [0xb8,0x1,0x0,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x400169 0xb8 (by decide) 0x1),
    (mov_r32_imm32_effect_exact 0x400169 0xb8 (by decide) 0x1)) (by load_number 0x400169, [0xb8,0x1,0x0,0x0,0x0], 1)

def wait4Prelude : SyscallPrelude := by
  apply ofRows (entry := 0x400260) (issue := 0x400270) (number := 61)
    (sites := [0x400260,0x400262,0x400265,0x400268,0x40026b]) _ (by decide) (by decide) (by decide +kernel) (by unfold WrapperRetSite; decide +kernel)
  apply Rows.cons (next := 0x400262) (by neutral 0x260, [0x31,0xd2], 2,
    (xor_r32_r32_effect_step 0x400260 0xd2 (by decide)),
    (xor_r32_r32_effect_exact 0x400260 0xd2 (by decide))) (by decide)
  apply Rows.cons (next := 0x400265) (by neutral 0x262, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x400262 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400262 0x45 0xd2 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x400268) (by neutral 0x265, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x400265 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400265 0x45 0xc0 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x40026b) (by neutral 0x268, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x400268 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400268 0x45 0xc9 (by decide) (by decide))) (by decide)
  exact .last (by neutral 0x26b, [0xb8,0x3d,0x0,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x40026b 0xb8 (by decide) 0x3d),
    (mov_r32_imm32_effect_exact 0x40026b 0xb8 (by decide) 0x3d)) (by load_number 0x40026b, [0xb8,0x3d,0x0,0x0,0x0], 61)

def killPrelude : SyscallPrelude := by
  apply ofRows (entry := 0x400280) (issue := 0x400295) (number := 62)
    (sites := [0x400280,0x400285,0x400287,0x40028a,0x40028d,0x400290]) _ (by decide) (by decide) (by decide +kernel) (by unfold WrapperRetSite; decide +kernel)
  apply Rows.cons (next := 0x400285) (by neutral 0x280, [0xbe,0x9,0x0,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x400280 0xbe (by decide) 0x9),
    (mov_r32_imm32_effect_exact 0x400280 0xbe (by decide) 0x9)) (by decide)
  apply Rows.cons (next := 0x400287) (by neutral 0x285, [0x31,0xd2], 2,
    (xor_r32_r32_effect_step 0x400285 0xd2 (by decide)),
    (xor_r32_r32_effect_exact 0x400285 0xd2 (by decide))) (by decide)
  apply Rows.cons (next := 0x40028a) (by neutral 0x287, [0x45,0x31,0xd2], 3,
    (xor_r32_r32_rex_effect_step 0x400287 0x45 0xd2 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x400287 0x45 0xd2 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x40028d) (by neutral 0x28a, [0x45,0x31,0xc0], 3,
    (xor_r32_r32_rex_effect_step 0x40028a 0x45 0xc0 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x40028a 0x45 0xc0 (by decide) (by decide))) (by decide)
  apply Rows.cons (next := 0x400290) (by neutral 0x28d, [0x45,0x31,0xc9], 3,
    (xor_r32_r32_rex_effect_step 0x40028d 0x45 0xc9 (by decide) (by decide)),
    (xor_r32_r32_rex_effect_exact 0x40028d 0x45 0xc9 (by decide) (by decide))) (by decide)
  exact .last (by neutral 0x290, [0xb8,0x3e,0x0,0x0,0x0], 5,
    (mov_r32_imm32_effect_step 0x400290 0xb8 (by decide) 0x3e),
    (mov_r32_imm32_effect_exact 0x400290 0xb8 (by decide) 0x3e)) (by load_number 0x400290, [0xb8,0x3e,0x0,0x0,0x0], 62)

def forkSyscallPrelude : SyscallPrelude :=
  ⟨0x400200,0x400214,57,by decide,forkPreludePCs,by decide,by decide,by decide +kernel,by unfold WrapperRetSite; decide +kernel,
    fun _ h => fork_prelude_certificate h,fork_prelude_number⟩

end ProvableZdr.Gate.Proof.CallSetup
