import ProvableZdr.Gate.Contracts.CallSetup.LivePush

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- The release's three near-CALL operand forms. -/
inductive CallForm where
  | relative (disp : BitVec 32)
  | throughRip (disp : BitVec 32)
  | throughR12

def CallForm.length : CallForm → Nat
  | .relative _ => 5 | .throughRip _ => 6 | .throughR12 => 3

def CallForm.encoding : CallForm → List UInt8
  | .relative disp => encodeCallRel32 disp
  | .throughRip disp => encodeCallM64 (.rip disp)
  | .throughR12 => [0x41,0xff,0xd4]

def CallForm.target (p : BitVec 64) : CallForm → KernelState → BitVec 64
  | .relative d => fun _ => branchTarget p 5 (d.signExtend 64)
  | .throughRip d => callMemPtr p (.rip d)
  | .throughR12 => (Operand.reg 12 : Operand 64).read

def CallForm.guard (p : BitVec 64) : CallForm → KernelState → Prop
  | .relative _ => ForAllInputs (DataPushPre p)
  | .throughRip d => ForAllInputs (DataCallMemPre p (.rip d))
  | .throughR12 => ForAllInputs (DataCallPre p ((Operand.reg 12 : Operand 64).read))

def CallForm.directTargetValid (p : BitVec 64) : CallForm → Prop
  | .relative d => (branchTarget p 5 (d.signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit
  | _ => True

private theorem models (form : CallForm) (pc : BitVec 64) (i : StepInputs)
    (valid : form.directTargetValid pc) :
    let eff := callEffect (form.target pc) (BitVec.add (n := 64) pc (BitVec.ofNat 64 form.length))
    StepEffectAt i.tsc i.pageFaultPresent (form.guard pc) (codeRange pc form.encoding) eff ∧
      StepExactAt i.tsc i.pageFaultPresent (form.guard pc) (codeRange pc form.encoding) eff := by
  cases form with
  | relative d =>
    exact ⟨StepEffectAt.of_models (fun eq => call_rel32_effect_step_data pc d (eq ▸ valid)) _ _,
      StepExactAt.of_models (fun eq => call_rel32_effect_exact_data pc d (eq ▸ valid)) _ _⟩
  | throughRip d =>
    exact ⟨StepEffectAt.of_models (fun _ => call_m64_effect_step_data pc (.rip d) (by trivial) rfl rfl) _ _,
      StepExactAt.of_models (fun _ => call_m64_effect_exact_data pc (.rip d) (by trivial) rfl rfl) _ _⟩
  | throughR12 =>
    exact ⟨StepEffectAt.of_models (fun _ => call_r64_rex_effect_step_data pc 0x41 0xd4 (by decide) rfl rfl) _ _,
      StepExactAt.of_models (fun _ => call_r64_rex_effect_exact_data pc 0x41 0xd4 (by decide) rfl rfl) _ _⟩

structure GateCallSite where
  pc : BitVec 64
  form : CallForm
  control : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString
  ghost : gateCallLength pc.toNat = some form.length
  encoded : ∀ x ∈ codeRange pc form.encoding, x ∈ Img.code
  accepted : refusalFree form.encoding = true
  valid : form.directTargetValid pc
  pre : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
    form.guard pc (attemptState s i.bits)

/-- The checked CALL transition satisfies the full machine effect, including
the register frame and the actual backing write. -/
theorem GateCallSite.effect {h s i u es} (row : GateCallSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = row.pc) (actual : Engine.step P s (.run i) = .next u es) :
    let eff := callEffect (row.form.target row.pc) (BitVec.add row.pc (BitVec.ofNat 64 row.form.length)) (attemptState s i.bits)
    eff.Holds s u ∧ u.external = (applyWrites s eff.writes).external := by
  obtain ⟨task,live,_⟩ := m.user active
  have range := row.control
  rw [← ip] at range
  have gate := m.gateAt active range.1 range.2.1
  have fetch := m.fetch active row.encoded
  have short : row.form.encoding.length < 2^32 := by
    cases form : row.form with
    | relative d => simp [CallForm.encoding,encodeCallRel32,immBytes]
    | throughRip d => change 6 < 2^32; decide
    | throughR12 => decide
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.form.encoding) s from ip ▸ fetch)
    (refusalFree_ne_nil row.accepted) short
  obtain ⟨step,ex⟩ := models row.form row.pc i row.valid
  obtain ⟨v,ran,_,holds,stored⟩ := engineStep_of_stepExact s pid1 task i live (gate.ready range.2.2 i)
    step ex fetch (row.pre gate ip i) (refusal_of_codeAt s row.form.encoding row.accepted encoded low)
  cases (Step.Result.next.inj (ran.symm.trans actual)).1
  exact ⟨holds,stored⟩

/-- A measured CALL preserves every GPR except RSP. -/
theorem GateCallSite.register {h s i u es} (row : GateCallSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = row.pc) (actual : Engine.step P s (.run i) = .next u es)
    (reg : BitVec 5) (other : reg ≠ 4) : u.GPR[gprIndex reg] = s.GPR[gprIndex reg] := by
  have holds := (row.effect m active ip actual).1
  apply holds.agrees.agree (.reg reg) _ rfl
  simpa [callEffect,pushEffect,Effect.components] using other

/-- The machine loads the decoded CALL target and writes the return slot
in the same accepted step. The target can depend on memory or a register. -/
theorem GateCallSite.enter {h s i u es} (row : GateCallSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = row.pc) (actual : Engine.step P s (.run i) = .next u es) :
    let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,row.form.length⟩
    u.RIP = row.form.target row.pc (attemptState s i.bits) ∧
      stackPtr u = f.slot ∧ memLoad u.external f.slot 64 = f.continuation ∧
      CryptoBridge.KernelTables s u ∧ u.external = memStore s.external f.slot f.continuation := by
  obtain ⟨holds,stored⟩ := row.effect m active ip actual
  dsimp only [CallFrame.slot,CallFrame.continuation]
  rw [ip]
  exact ⟨holds.rip,holds.writes.1,holds.writes.2,CryptoBridge.kernelTables_of_effect holds,
    stored.trans (pushEffect_applyWrites_external ..)⟩

/-- At every certified addressing form, this is the actual near CALL's
push. Its backing write installs an eight-byte return address equal to the
caller RIP plus the instruction length. The post-state RSP points to it. -/
theorem GateCallSite.push {h s i u es} (row : GateCallSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = row.pc) (actual : Engine.step P s (.run i) = .next u es) :
    let f : CallFrame := ⟨⟨s,.run i,u,[]⟩,row.form.length⟩
    stackPtr u = f.slot ∧ memLoad u.external f.slot 64 = f.continuation ∧
      CryptoBridge.KernelTables s u ∧ u.external = memStore s.external f.slot f.continuation :=
  (row.enter m active ip actual).2

/-- Initialize the actual return-slot bytes and extend the historical stack
at an ordinary certified CALL whose eight-byte slot lies in the gate BSS. -/
theorem GateCallSite.live {h s i u} (row : GateCallSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (ip : s.RIP = row.pc) (ordinary : Ordinary pid1 s i u)
    (base : 0x408000 ≤ (pushAddr s).toNat) (limit : (pushAddr s).toNat + 8 ≤ 0x554728) :
    let e : Edge := ⟨s,.run i,u,[]⟩
    let f : CallFrame := ⟨e,row.form.length⟩
    callStack (h ++ [e]) = f :: callStack h ∧ SlotSaved u f ∧ stackPtr u = f.slot := by
  obtain ⟨rsp,word,tables,_⟩ := row.push m active ip ordinary.step
  exact ⟨callStack_push active ordinary (ip ▸ row.ghost),
    pushed_slot_saved m active tables word base limit,rsp⟩

end ProvableZdr.Gate.Proof.CallSetup
