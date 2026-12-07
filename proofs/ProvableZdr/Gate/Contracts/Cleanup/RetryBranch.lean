import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory
import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.Contracts.Wire.Ordinary

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

private inductive Check | initialOpen | laterOpen | enoent | interrupted | wake
private def Check.pc : Check → BitVec 64
  | .initialOpen => 0x4008ce | .laterOpen => 0x400905 | .enoent => 0x40090a
  | .interrupted => 0x400956 | .wake => 0x400920
private def Check.compare : Check → Option (BitVec 8)
  | .enoent => some 0xfe | .interrupted => some 0xfc | _ => none
private def Check.bytes (k : Check) : List UInt8 :=
  match k.compare with | some v => 0x48 :: 0x83 :: 0xf8 :: immBytes 8 v | none => [0x48,0x85,0xc0]
private def Check.eff (k : Check) : KernelState → X86Proofs.Effect :=
  match k.compare with
  | some v => cmpR64Imm8Effect k.pc 0 v
  | none => testR64R64Effect k.pc 0 0

private def Check.branch : Check → BitVec 64
  | .initialOpen => 0x4008d1 | .laterOpen => 0x400908 | .enoent => 0x40090e
  | .interrupted => 0x40095a | .wake => 0x400923

private theorem check_code (k : Check) : ∀ x ∈ codeRange k.pc k.bytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    (k.pc.toNat-0x400000) k.bytes.length
  all_goals cases k <;> decide +kernel

private theorem check_effect (k : Check) (i : StepInputs) : StepEffectAt i.tsc i.pageFaultPresent
    (fun s => s.RIP = k.pc) (codeRange k.pc k.bytes) k.eff := by
  cases k <;> first
    | exact StepEffectAt.of_model (test_r64_r64_effect_step _ 0x48 0xc0 (by decide) (by decide)) _ _
    | exact StepEffectAt.of_model (cmp_r64_imm8_effect_step _ 0x48 0xf8 _ (by decide) (by decide) (by decide)) _ _
private theorem check_exact (k : Check) (i : StepInputs) : StepExactAt i.tsc i.pageFaultPresent
    (fun s => s.RIP = k.pc) (codeRange k.pc k.bytes) k.eff := by
  cases k <;> first
    | exact StepExactAt.of_model (test_r64_r64_effect_exact _ 0x48 0xc0 (by decide) (by decide)) _ _
    | exact StepExactAt.of_model (cmp_r64_imm8_effect_exact _ 0x48 0xf8 _ (by decide) (by decide) (by decide)) _ _

private def noExecAt (pc : BitVec 64) {n} : X86Proofs.VM.Body KernelData n → Bool
  | .terminate _ => true
  | .letOp (.exec address _ _ _) _ rest => pc != address && noExecAt pc rest
  | .letOp _ _ rest => noExecAt pc rest

private theorem guards_no_exec {n} (body : X86Proofs.VM.Body KernelData n)
    {pc s} (none : noExecAt pc body) : Control.guards pc s body := by
  induction body with
  | terminate => trivial
  | letOp op args rest ih =>
    cases op <;> simp only [Control.guards,noExecAt,Bool.and_eq_true,bne_iff_ne] at none ⊢
    all_goals first | exact ⟨trivial,ih none⟩ | exact ⟨fun hit => (none.1 hit).elim,ih none.2⟩

private theorem next_branch_guard (k : Check) :
    (Control.locate k.branch).any (fun l => noExecAt k.branch l.body) = true := by
  cases k <;> decide +kernel

private theorem test_effect {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (k : Check) (pc : s.RIP = k.pc) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.branch ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  let m := inv.endpoint.refined.machine
  have ready := (m.gateAt active (by rw [pc]; cases k <;> decide)
    (by rw [pc]; cases k <;> decide)).ready (by rw [pc]; cases k <;> decide) i
  obtain ⟨ref,user,_⟩ := m.user active
  have code := m.fetch active (check_code k)
  have atPc : CodeIn (codeRange s.RIP k.bytes) s := pc ▸ code
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by cases k <;> decide) (by cases k <;> decide)
  obtain ⟨u,ran,next,holds,frame⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (check_effect k i) (check_exact k i) code pc (refusal_of_codeAt s _ (by cases k <;> decide) bytes low)
  have ip : u.RIP = k.branch := holds.rip.trans (by cases k <;> rfl)
  have ext : u.external = s.external := frame.trans (by cases k <;> rfl)
  have user' : Control.selected u := by simpa only [Control.selected,ext] using active
  have atBranch := next_branch_guard k
  obtain ⟨loc,found,unused⟩ : ∃ loc, Control.locate k.branch = some loc ∧ noExecAt k.branch loc.body = true := by
    cases found : Control.locate k.branch with
    | none => simp [found] at atBranch
    | some loc => exact ⟨loc,rfl,by simpa [found] using atBranch⟩
  have guard : Control.GateInstruction u := by
    refine ⟨⟨loc,ip ▸ found,?_⟩,fun _ => next.readyMidRepAt.of_inputs,
      fun rep => by rw [next.repeatClear] at rep; contradiction⟩
    intro t view j
    have target : t.RIP = k.branch := view.rip.trans ip
    exact guards_no_exec _ (target ▸ unused)
  have hist := history_nonempty_of_pc inv (by rw [pc]; cases k <;> decide)
  have enter : enterSite u = none := by
    cases k <;> simp only [enterSite,user'.1,user'.2,ip] <;> rfl
  obtain ⟨_,refined⟩ := Successor.ordinary_registers inv hist active ran frame
    (by cases k <;> simp [Check.eff,Check.compare,cmpR64Imm8Effect,testR64R64Effect])
    holds.agrees.rest guard (by rw [ip]; cases k <;> decide) enter
  exact ⟨u,ran,ip,Contracts.Wire.register_effect_away inv hist active ext
    (by rw [ip]; cases k <;> decide) refined⟩

/-- Each TEST or CMP deciding an open result or retry timer result carries
the full release invariant to the following measured conditional jump. -/
theorem truncate_comparison_effect {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP ∈ ([0x4008ce,0x400905,0x40090a,0x400956,0x400920] : List (BitVec 64))) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      let e := Edge.mk s (.run i) u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  have atTest : ∃ k : Check, s.RIP = k.pc := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
    rcases pc with a|a|a|a|a
    · exact ⟨.initialOpen,a⟩
    · exact ⟨.laterOpen,a⟩
    · exact ⟨.enoent,a⟩
    · exact ⟨.interrupted,a⟩
    · exact ⟨.wake,a⟩
  obtain ⟨k,pos⟩ := atTest
  obtain ⟨u,ran,_,post⟩ := test_effect inv active k pos i
  exact ⟨u,ran,post⟩

end ProvableZdr.Gate.Proof.Cleanup
