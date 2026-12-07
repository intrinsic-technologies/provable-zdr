import ProvableZdr.Gate.Contracts.CallSetup.DispatcherSource

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The five indexed JMPs in the gate release. Offsets below are relative
to the start of the immutable gate rodata segment. -/
inductive GateJumpTable where | mainOp | mainTag | mainPhase | phase | panicFormat
deriving DecidableEq

def GateJumpTable.pc : GateJumpTable → BitVec 64
  | .mainOp => 0x400bd7 | .mainTag => 0x400c02 | .mainPhase => 0x400d21
  | .phase => 0x4011c0 | .panicFormat => 0x405ef2

def GateJumpTable.offset : GateJumpTable → Nat
  | .mainOp => 0 | .mainTag => 0x30 | .mainPhase => 0x58 | .phase => 0x78 | .panicFormat => 0xa8

def GateJumpTable.count : GateJumpTable → Nat
  | .mainOp => 6 | .mainTag => 5 | .mainPhase => 4 | .phase => 6 | .panicFormat => 4

def GateJumpTable.index (j : GateJumpTable) (s : KernelState) : BitVec 64 :=
  match j with | .panicFormat => s.regValue .r8 | _ => s.regValue .rax

private def tableWord (j : GateJumpTable) (row : Fin j.count) :=
  rodataTarget (j.offset + 8*row.val)

set_option maxRecDepth 8192 in
private theorem origins (j : GateJumpTable) : ∀ row : Fin j.count,
    (tableWord j row = 0x401dc5 → j = .phase ∧ row.val = 3) ∧
    (tableWord j row = 0x40133a → j = .phase ∧ row.val = 2) := by
  cases j <;> decide +kernel

private noncomputable def site_mainOp : GateEffectSite :=
  GateEffectSite.ofModels 0x400bd7 [0xff,0x24,0xc5,0x0,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,39,129,Img.Fn.f_400980.b39 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400bd7 (.abs (some 0) 3 0x407000) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400bd7 (.abs (some 0) 3 0x407000) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0xbd7 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

private noncomputable def site_mainTag : GateEffectSite :=
  GateEffectSite.ofModels 0x400c02 [0xff,0x24,0xc5,0x30,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,43,136,Img.Fn.f_400980.b43 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400c02 (.abs (some 0) 3 0x407030) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400c02 (.abs (some 0) 3 0x407030) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0xc02 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

private noncomputable def site_mainPhase : GateEffectSite :=
  GateEffectSite.ofModels 0x400d21 [0xff,0x24,0xc5,0x58,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,72,194,Img.Fn.f_400980.b72 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400d21 (.abs (some 0) 3 0x407058) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400d21 (.abs (some 0) 3 0x407058) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0xd21 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

private noncomputable def site_phase : GateEffectSite :=
  GateEffectSite.ofModels 0x4011c0 [0xff,0x24,0xc5,0x78,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,1,11,Img.Fn.f_4011a0.b1 Img.place_f_4011a0⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x4011c0 (.abs (some 0) 3 0x407078) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x4011c0 (.abs (some 0) 3 0x407078) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x11c0 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

private noncomputable def site_panicFormat : GateEffectSite :=
  GateEffectSite.ofModels 0x405ef2 [0x42,0xff,0x24,0xc5,0xa8,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_405e70.fn,Img.place_f_405e70⟩,10,36,Img.Fn.f_405e70.b10 Img.place_f_405e70⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_rex_effect_step_data 0x405ef2 0x42 (by decide +kernel) (.abs (some 8) 3 0x4070a8) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_rex_effect_exact_data 0x405ef2 0x42 (by decide +kernel) (.abs (some 8) 3 0x4070a8) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by
      apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x5ef2 8 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

private noncomputable def GateJumpTable.site : GateJumpTable → GateEffectSite
  | .mainOp => site_mainOp
  | .mainTag => site_mainTag
  | .mainPhase => site_mainPhase
  | .phase => site_phase
  | .panicFormat => site_panicFormat

private theorem indexed_jump_word {h s w i u es} (inv : Invariant installed h s w) (active : gateUser s)
    (j : GateJumpTable) (pc : s.RIP = j.pc) (bound : (j.index s).toNat < j.count)
    (run : Engine.step P s (.run i) = .next u es) :
    u.RIP = tableWord j ⟨(j.index s).toNat,bound⟩ := by
  let row : Fin j.count := ⟨(j.index s).toNat,bound⟩
  have placed : s.RIP = j.site.pc := pc.trans (by cases j <;> rfl)
  have rip := (j.site.step inv.endpoint.refined.machine active placed run).1.rip
  have target : u.RIP = memLoad s.external ((j.index s <<< 3) + BitVec.ofNat 64 (0x407000+j.offset)) 64 := by
    cases j <;> exact rip
  have index : j.index s = BitVec.ofNat 64 row.val := by
    change j.index s = BitVec.ofNat 64 (j.index s).toNat
    simp
  have address : (j.index s <<< 3) + BitVec.ofNat 64 (0x407000+j.offset) =
      BitVec.ofNat 64 (0x407000+(j.offset+8*row.val)) := by
    rw [index]
    exact (by cases j <;> decide +kernel : ∀ k : Fin j.count,
      (BitVec.ofNat 64 k.val <<< 3) + BitVec.ofNat 64 (0x407000+j.offset) =
        BitVec.ofNat 64 (0x407000+(j.offset+8*k.val))) row
  rw [target,address]
  exact reached_rodata_target inv active _ (by have h := row.isLt; cases j <;> simp [GateJumpTable.count,GateJumpTable.offset] at h ⊢ <;> omega)

/-- All five indexed-jump tables are compared. A destination in the phase
table determines the source table, even if multiple entries have that destination. -/
theorem indexed_jump_origin_row {h s w i u es} (inv : Invariant installed h s w) (active : gateUser s)
    (j : GateJumpTable) (pc : s.RIP = j.pc) (bound : (j.index s).toNat < j.count)
    (run : Engine.step P s (.run i) = .next u es)
    (destination : ∃ k : Fin 6, u.RIP.toNat = Successor.phaseTarget k) :
    j = .phase ∧ s.RIP = 0x4011c0 ∧ ∃ row : Fin 6,
      s.regValue .rax = BitVec.ofNat 64 row.val ∧ u.RIP.toNat = Successor.phaseTarget row ∧
      u.regValue .rdx = s.regValue .rdx := by
  let r : Fin j.count := ⟨(j.index s).toNat,bound⟩
  have word := congrArg BitVec.toNat (indexed_jump_word inv active j pc bound run)
  obtain ⟨k,hk⟩ := destination
  have table : ∀ r : Fin j.count, ∀ k : Fin 6,
      (tableWord j r).toNat = Successor.phaseTarget k → j = .phase := by cases j <;> decide +kernel
  obtain rfl := table r k (word.symm.trans hk)
  let row : Fin 6 := ⟨(s.regValue .rax).toNat,bound⟩
  have idx : s.regValue .rax = BitVec.ofNat 64 row.val := by simp [row]
  have dest := (dispatcher_jump_row inv active pc row idx run).1
  have effect := (site_phase.step inv.endpoint.refined.machine active (show s.RIP = site_phase.pc from pc) run).1
  exact ⟨rfl,pc,row,idx,dest,effect.agrees.agree (.reg 2) (by change Component.reg 2 ∉ [Component.rip]; decide) rfl⟩

/-- A bounded jump through any of the five measured tables landing at LOAD
or WEIGHTS identifies the dispatcher and the observed RAX row. -/
theorem indexed_jump_origin {h s w i u es} (inv : Invariant installed h s w) (active : gateUser s)
    (j : GateJumpTable) (pc : s.RIP = j.pc) (bound : (j.index s).toNat < j.count)
    (run : Engine.step P s (.run i) = .next u es) :
    (u.RIP = 0x401dc5 → s.RIP = 0x4011c0 ∧ s.regValue .rax = 3) ∧
    (u.RIP = 0x40133a → s.RIP = 0x4011c0 ∧ s.regValue .rax = 2) := by
  let row : Fin j.count := ⟨(j.index s).toNat,bound⟩
  have word := indexed_jump_word inv active j pc bound run
  obtain ⟨load,weights⟩ := origins j row
  constructor
  · intro landed
    obtain ⟨rfl,k⟩ := load (word.symm.trans landed)
    exact ⟨pc,BitVec.toNat_inj.mp k⟩
  · intro landed
    obtain ⟨rfl,k⟩ := weights (word.symm.trans landed)
    exact ⟨pc,BitVec.toNat_inj.mp k⟩

/-- After a measured indexed jump the parent remains selected, so its visible
destination is the actual post-state RIP. No index bound is needed here. -/
theorem indexed_jump_parent_pc {h s w i u es target} (inv : Invariant installed h s w)
    (active : gateUser s) (j : GateJumpTable) (pc : s.RIP = j.pc)
    (run : Engine.step P s (.run i) = .next u es) (visible : parentAt u target) : u.RIP = target := by
  have placed : s.RIP = j.site.pc := pc.trans (by cases j <;> rfl)
  have tables := CryptoBridge.kernelTables_of_effect (j.site.step inv.endpoint.refined.machine active placed run).1
  have current := tables.project KernelData.current (fun _ _ => rfl)
  have task := tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  have selected : Control.selected u := ⟨current.trans active.1,task ▸ active.2⟩
  obtain ⟨ctx,found,ip⟩ := visible
  cases Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans found)
  exact ip

end ProvableZdr.Gate.Proof.CallSetup
