import ProvableZdr.Gate.CryptoBridge.DecodedStack
import LinuxUserProofs.Step.StringModel

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs

/-- All bare rows use the same fixed gate execution profile. -/
abbrev bodyBindings : X86.Machine.Bindings := Platform.Profile.bindings 0
attribute [local instance] bodyBindings

/-- Each backend has a step rule and a rule for the exact successor external state for its own guard and effect.
The Linux and RAM rules refer to the same literal instruction bytes.
A REP row describes one iteration, including its actual repeat condition. -/
inductive BodyEvidence (pc : BitVec 64) (bytes : List UInt8) (guard : KernelState → Prop)
    (effect : KernelState → Effect) (ramGuard : RamState → Prop) (ramEffect : RamState → Effect) : Type where
  | ordinary (step : ∀ t pf, StepEffectAt t pf guard (codeRange pc bytes) effect)
      (exactStep : ∀ t pf, StepExactAt t pf guard (codeRange pc bytes) effect)
      (ramRule : StepEffect ramGuard (codeRange pc bytes) ramEffect)
      (ramExact : StepExact ramGuard (codeRange pc bytes) ramEffect)
  | repeated (again : KernelState → Bool)
      (step : ∀ t pf, StepEffectRepAt t pf guard (codeRange pc bytes) effect again)
      (exactStep : ∀ t pf, StepExactRepAt t pf guard (codeRange pc bytes) effect)
      (ramAgain : RamState → Bool)
      (ramRule : StepEffectRep ramGuard (codeRange pc bytes) ramEffect ramAgain)
      (ramExact : StepExactRep ramGuard (codeRange pc bytes) ramEffect)

structure BodyRule where
  pc : BitVec 64
  bytes : List UInt8
  guard : KernelState → Prop
  effect : KernelState → Effect
  ramGuard : RamState → Prop
  ramEffect : RamState → Effect
  evidence : BodyEvidence pc bytes guard effect ramGuard ramEffect

/-- The image-wide rule agrees with the shared register-save and return decoder. -/
def StackAgreement {σ : Type} [PhysicalMemory σ] (pc : BitVec 64) (bytes : List UInt8)
    (effect : X86.State σ → Effect) : Prop :=
  if bytes = [0xc3] then effect = retEffect
  else match Save.decode? bytes with
    | some save => effect = save.effect pc
    | none => True

abbrev BodyRule.StackAgrees (r : BodyRule) := StackAgreement r.pc r.bytes r.effect

/-- The registration checks this rule's literal encoding against the linked ELF. -/
structure LinkedRule (text : Text) extends BodyRule where
  linked : text.instruction? pc.toNat = some bytes
  stack : toBodyRule.StackAgrees
  ramStack : StackAgreement pc bytes ramEffect

def BodyRule.writes (r : BodyRule) (s : KernelState) (i : StepInputs) : List Write :=
  (r.effect (attemptState s i.bits)).writes

theorem StackAgreement.save {σ : Type} [PhysicalMemory σ] {pc bytes} {effect : X86.State σ → Effect}
    (agreement : StackAgreement pc bytes effect) (x : Save) (encoded : bytes = x.bytes) :
    effect = x.effect pc := by
  subst bytes
  have notRet : x.bytes ≠ [0xc3] := by
    cases x with
    | short op h =>
      intro eq
      have bad : op = 0xc3 := (List.cons.inj eq).1
      exact (show ¬ PushOpcode 0xc3 by decide) (bad ▸ h)
    | rex => simp [Save.bytes]
  simpa [StackAgreement, notRet] using agreement

/-- The split keys choose a small sorted page. The page still checks the requested PC. -/
inductive BodyTable (text : Text) where
  | page (rows : List (LinkedRule text))
  | branch (atPC : Nat) (left right : BodyTable text)

def BodyTable.pageAt {text} : BodyTable text → Nat → List (LinkedRule text)
  | .page rows, _ => rows
  | .branch atPC left right, pc => if pc < atPC then left.pageAt pc else right.pageAt pc

def BodyTable.lookup {text} (table : BodyTable text) (pc : Nat) :=
  (table.pageAt pc).find? fun row => row.pc.toNat == pc

def BodyTable.writes? {text} (table : BodyTable text) (s : KernelState) (i : StepInputs) :=
  (table.lookup s.RIP.toNat).map fun row => row.writes s i

/-- The same table entry selects the RAM writes at the bare machine's RIP. -/
def BodyTable.ramWrites? {text} (table : BodyTable text) (r : RamState) : Option (List Write) :=
  (table.lookup r.RIP.toNat).map fun row => (row.ramEffect r).writes

theorem BodyTable.ramWrites_of_lookup {text} {table : BodyTable text} {r : RamState}
    {row : LinkedRule text} (found : table.lookup r.RIP.toNat = some row) :
    table.ramWrites? r = some (row.ramEffect r).writes := by simp [BodyTable.ramWrites?, found]

theorem BodyTable.at_pc {text : Text} {table : BodyTable text} {pc : Nat} {row : LinkedRule text}
    (found : BodyTable.lookup table pc = some row) :
    row.pc.toNat = pc ∧ text.instruction? pc = some row.bytes := by
  have addr := List.find?_some found
  simp only [beq_iff_eq] at addr
  exact ⟨addr, addr ▸ row.linked⟩

/-- The writes are precisely those of the same rule that supplies the two step proofs,
including register writes, stores that preserve a byte value, and a returning RET. -/
theorem BodyTable.writes_of_lookup {text} {table : BodyTable text} {s : KernelState} {i : StepInputs}
    {row : LinkedRule text}
    (found : table.lookup s.RIP.toNat = some row) :
    table.writes? s i = some (row.effect (attemptState s i.bits)).writes := by
  simp [BodyTable.writes?, found, BodyRule.writes]

end ProvableZdr.Gate.CryptoBridge
