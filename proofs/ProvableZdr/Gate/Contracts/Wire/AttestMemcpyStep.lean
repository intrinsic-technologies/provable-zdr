import ProvableZdr.Gate.Contracts.Wire.AttestMemcpy
import LinuxUserProofs.Lift.Engine

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

/-- The three repeated instructions in the release memcpy, in execution order. -/
inductive MemcpyPart where
  | lead | words | tail

def MemcpyPart.pc : MemcpyPart → BitVec 64
  | .lead => 0x406807 | .words => 0x406813 | .tail => 0x40681c

def MemcpyPart.width : MemcpyPart → Nat
  | .words => 8 | _ => 1

private def MemcpyPart.code : MemcpyPart → List UInt8
  | .words => [0xf3,0x48,0xa5] | _ => [0xf3,0xa4]

local macro "copy_site " offset:num "," count:num "," block:num "," idx:num "," body:ident "," s:ident "," pc:ident "," i:ident "," gate:ident : tactic =>
  `(tactic|
    (have loc : Control.locate (Img.place_f_4067f0.pc Img.Fn.f_4067f0.code $idx) = some
        ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, $block, $idx, $body Img.place_f_4067f0⟩ := by kernel_rfl
     refine ⟨?_, ?_, ?_⟩
     · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
         (by simp [Img.sections]) $offset $count <;> decide +kernel
     · have ip : ($s).RIP = Img.place_f_4067f0.pc Img.Fn.f_4067f0.code $idx := $pc
       exact ((($gate).pre (ip.symm ▸ loc) $i).2.2.2.1 ip).1
     · unfold pid1Stores
       have ip : ($s).RIP = Img.place_f_4067f0.pc Img.Fn.f_4067f0.code $idx := $pc
       rw [ip,loc]
       rfl))

private theorem copy_site_facts (p : MemcpyPart) {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = p.pc) :
    (∀ x ∈ codeRange p.pc p.code, x ∈ Img.code) ∧
    ForAllInputs (RepMovsStepPre p.pc p.width) (attemptState s i.bits) ∧
    pid1Stores s i = ((repMovsStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).writes).flatMap writeBytes := by
  cases p with
  | lead => copy_site 0x6807,2,1,7,Img.Fn.f_4067f0.b1,s,pc,i,gate
  | words => copy_site 0x6813,3,3,11,Img.Fn.f_4067f0.b3,s,pc,i,gate
  | tail => copy_site 0x681c,2,5,14,Img.Fn.f_4067f0.b5,s,pc,i,gate

/-- Exact register and memory effects for a recorded REP edge. -/
private theorem copy_step {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    (repMovsStepEffect (8*p.width) p.pc p.code.length (attemptState s i.bits)).Holds (clearRep s) (clearRep u) ∧
    es = [] ∧ u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} := by
  have gate := m.gateAt active (by rw [pc]; cases p <;> decide) (by rw [pc]; cases p <;> decide)
  obtain ⟨task,exec,_⟩ := m.user active
  obtain ⟨text,guard,stores⟩ := copy_site_facts p i gate pc
  have fetch := m.fetch active text
  have free : refusalFree p.code = true := by cases p <;> decide
  obtain ⟨placed,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP p.code) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by cases p <;> decide)
  have allow := refusal_of_codeAt s p.code free placed low
  have effect : StepEffectRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepMovsStepPre p.pc p.width))
      (codeRange p.pc p.code) (repMovsStepEffect (8*p.width) p.pc p.code.length) repStepFlag := by
    cases p <;> first
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repMovsStep
          (rep_movsb_zero_effect_step_data _) (rep_movsb_iter_effect_step_data hs _) fun _ h => h.rcx) _ _
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repMovsStep
          (rep_movsq_zero_effect_step_data _ 0x48 (by decide))
          (rep_movsq_iter_effect_step_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  have exactStep : StepExactRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepMovsStepPre p.pc p.width))
      (codeRange p.pc p.code) (repMovsStepEffect (8*p.width) p.pc p.code.length) := by
    cases p <;> first
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repMovsStep
          (rep_movsb_zero_effect_exact_data _) (rep_movsb_iter_effect_exact_data hs _) fun _ h => h.rcx) _ _
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repMovsStep
          (rep_movsq_zero_effect_exact_data _ 0x48 (by decide))
          (rep_movsq_iter_effect_exact_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  obtain ⟨v,step,_,_,holds,back⟩ := engineStep_of_stepEffectRep s pid1 task i exec (gate.mid i)
    effect exactStep fetch guard allow
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  exact ⟨holds,rfl,back.trans ((applyWrites_byteStores ..).trans (by rw [stores]))⟩

/-- Match a recorded engine edge at any of the three REP sites to the actual
ordered stores, including the empty iteration. -/
theorem memcpy_step_stores {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} :=
  (copy_step m active p pc i ran).2

def MemcpyPart.next (p : MemcpyPart) : BitVec 64 := p.pc + BitVec.ofNat 64 p.code.length

/-- A nonempty iteration advances both pointers, decrements RCX and
falls through precisely on the last element. -/
theorem memcpy_step_registers {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) (count : rcx.read s ≠ 0) :
    rsi.read u = rsi.read s + BitVec.ofNat 64 p.width ∧
    rdi.read u = rdi.read s + BitVec.ofNat 64 p.width ∧ rcx.read u = rcx.read s - 1 ∧
    u.RIP = (if rcx.read s - 1 = 0 then p.next else p.pc) := by
  have holds := (copy_step m active p pc i ran).1
  have nz : rcx.read (attemptState s i.bits) ≠ 0 := count
  simp only [repMovsStepEffect,nz,↓reduceIte] at holds
  have width : 8*p.width/8 = p.width := by omega
  obtain ⟨src,dst,dec,_⟩ := holds.writes
  rw [width] at src dst
  exact ⟨src,dst,dec,holds.rip⟩

/-- RCX zero takes one fallthrough step without moving the pointers. -/
theorem memcpy_empty_registers {h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) (count : rcx.read s = 0) :
    rsi.read u = rsi.read s ∧ rdi.read u = rdi.read s ∧ rcx.read u = 0 ∧ u.RIP = p.next := by
  have holds := (copy_step m active p pc i ran).1
  have zero : rcx.read (attemptState s i.bits) = 0 := count
  simp only [repMovsStepEffect,zero,↓reduceIte] at holds
  obtain ⟨src,dst,dec⟩ := holds.writes
  exact ⟨src,dst,dec,holds.rip⟩

/-- REP changes only its two pointers and count among general registers. -/
theorem memcpy_step_keeps {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = s.regValue .rax ∧ u.regValue .rdx = s.regValue .rdx ∧
    u.regValue .r8 = s.regValue .r8 := by
  have holds := (copy_step m active p pc i ran).1
  by_cases zero : rcx.read (attemptState s i.bits) = 0
  all_goals
    simp only [repMovsStepEffect,zero,↓reduceIte] at holds
    exact ⟨holds.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl,
      holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl,
      holds.agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl⟩

theorem memcpy_rep_r12 {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .r12 = s.regValue .r12 := by
  have holds := (copy_step m active p pc i step).1
  by_cases zero : rcx.read (attemptState s i.bits) = 0 <;>
    simp only [repMovsStepEffect,zero,↓reduceIte] at holds <;>
    exact holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl

theorem memcpy_rep_frame {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rsp = s.regValue .rsp := by
  have holds := (copy_step m active p pc i step).1
  by_cases zero : rcx.read (attemptState s i.bits) = 0 <;>
    simp only [repMovsStepEffect,zero,↓reduceIte] at holds <;>
    exact ⟨holds.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,holds.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩

end ProvableZdr.Gate.Contracts.Wire
