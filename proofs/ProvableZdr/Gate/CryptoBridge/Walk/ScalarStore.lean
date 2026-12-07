import ProvableZdr.Gate.CryptoBridge.Walk.LowOperands
import ProvableZdr.Gate.Proof.Crypto.KeyAccess
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Add.Operation
import X86Proofs.Lift.Lemma.Lockstep
import X86Proofs.Instructions.Inc.Operation
import X86Proofs.Instructions.Xor.Generated.RR.Triple

namespace ProvableZdr.Gate.CryptoBridge
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

inductive StoreSource (bits : Nat) where
  | reg (index : BitVec 5)
  | imm (value : BitVec bits)

inductive StoreOp (bits : Nat) where
  | move (source : StoreSource bits)
  | add (source : StoreSource bits)
  | xorImm (imm : BitVec bits)
  | increment
  | setcc (cc : BitVec 4)

/-- The ModR/M destination, instruction length and typed effect operands of a measured scalar store. -/
structure ScalarStore where
  pc : BitVec 64
  length : Nat
  mode : AddrMode
  bits : Nat
  op : StoreOp bits

namespace ScalarStore

def addr {σ} [PhysicalMemory σ] (x : ScalarStore) (s : X86.State σ) : BitVec 64 :=
  x.mode.addr s (x.pc + BitVec.ofNat 64 x.length)

def source {bits σ} [PhysicalMemory σ] (v : StoreSource bits) (s : X86.State σ) : BitVec bits :=
  match v with
  | .reg idx => (Operand.reg idx : Operand bits).read s
  | .imm value => value

def rmw {bits} : StoreOp bits → Bool
  | .move _ | .setcc _ => false
  | .increment | .add _ | .xorImm _ => true

/-- INC consults carry and SETcc tests its condition. The other stores have no flag input. -/
def flagInput {bits} (op : StoreOp bits) (f : StatusFlags) : Bool :=
  match op with
  | .increment => f.CF
  | .setcc cc => condHolds cc f
  | _ => false

def operand {bits} : StoreOp bits → StoreSource bits
  | .move v | .add v => v
  | .xorImm v => .imm v
  | _ => .imm 0

def result {bits} (op : StoreOp bits) (old val : BitVec bits) (flag : Bool) :
    BitVec bits × Option StatusFlagsOutcome :=
  match op with
  | .move _ => (val, none)
  | .add _ => (old + val, some (.ofStatusFlags (addSpec old val).2))
  | .xorImm _ => (old ^^^ val, some (xorFlags (old ^^^ val)))
  | .increment => (old + 1, some (.ofStatusFlags (incSpec ⟨flag,false,false,false,false,false⟩ old).2))
  | .setcc _ => (if flag then 1 else 0, none)

def effect {σ} [PhysicalMemory σ] (x : ScalarStore) (s : X86.State σ) : Effect :=
  let prior := if rmw x.op then memLoad s.external (x.addr s) x.bits else 0
  let out := result x.op prior (source (operand x.op) s)
    (flagInput x.op (StatusFlags.ofRFLAGS s.RFLAGS))
  { rip := x.pc + BitVec.ofNat 64 x.length, writes := [⟨(Operand.mem (x.addr s) : Operand x.bits), out.1⟩],
    flags := out.2 }

def rawGuard (x : ScalarStore) : RamState → Prop :=
  if rmw x.op then DataRmwPre x.pc x.addr (x.bits/8) else DataStorePre x.pc x.addr (x.bits/8)

def processGuard (x : ScalarStore) : KernelState → Prop :=
  if rmw x.op then ForAllInputs (DataRmwPre x.pc x.addr (x.bits/8)) else ForAllInputs (DataStorePre x.pc x.addr (x.bits/8))

/-- RFL checks at linked PCs connect the normalized operands to all four decoded functions. -/
structure Checked {text} (x : ScalarStore) (row : LinkedRule text) : Prop where
  bareGuard : row.ramGuard = x.rawGuard
  kernelGuard : row.guard = x.processGuard
  bareEffect : row.ramEffect = x.effect
  kernelEffect : row.effect = x.effect

theorem addr_eq {α β} [PhysicalMemory α] [PhysicalMemory β] (x : ScalarStore)
    {r : X86.State α} {s : X86.State β} (regs : r.GPR = s.GPR) : x.addr r = x.addr s := by
  unfold addr
  cases x.mode with
  | base | rip => simp [AddrMode.addr, AddrMode.reg64, Operand.read, regs]
  | sib _ ix _ _ | abs ix _ _ => cases ix <;> simp [AddrMode.addr, AddrMode.reg64, Operand.read, regs]

theorem source_eq {bits α β} [PhysicalMemory α] [PhysicalMemory β] (src : StoreSource bits)
    {r : X86.State α} {s : X86.State β} (regs : r.GPR = s.GPR) : source src r = source src s := by
  cases src <;> simp [source, Operand.read, regs]

def FlagInputEq {α β} (x : ScalarStore) (r : X86.State α) (k : X86.State β) : Prop :=
  flagInput x.op (StatusFlags.ofRFLAGS r.RFLAGS) = flagInput x.op (StatusFlags.ofRFLAGS k.RFLAGS)

def flagReads {bits} : StoreOp bits → List StatusFlag
  | .setcc cc => Lift.condFlags cc
  | .increment => [.CF]
  | _ => []

theorem inputs_of_flags {x : ScalarStore} {r : RamState} {k : KernelState}
    (flags : SameFlags (fun f => f ∈ flagReads x.op) r k) : x.FlagInputEq r k := by
  unfold FlagInputEq
  cases eq : x.op with
  | move | add | xorImm => rfl
  | increment => exact flags .CF (by simp [flagReads, eq])
  | setcc cc => exact Lift.condHolds_congr cc (fun f h => flags f (by simpa [eq, flagReads] using h))

/-- MOV and SETcc retain the incoming live flags. Arithmetic recomputes its output flags. -/
def keepsFlags {bits} : StoreOp bits → Bool
  | .move _ | .setcc _ => true
  | _ => false

def Incoming {bits} (op : StoreOp bits) (live : StatusFlag → Prop) (f : StatusFlag) : Prop :=
  live f ∧ keepsFlags op = true

/-- XOR leaves AF undefined. Every other measured scalar store determines or preserves all six flags. -/
def Live {bits} (op : StoreOp bits) (f : StatusFlag) : Prop :=
  match op with | .xorImm _ => f ≠ .AF | _ => True

theorem effect_eq {α β} [PhysicalMemory α] [PhysicalMemory β] (x : ScalarStore)
    {r : X86.State α} {s : X86.State β} (regs : r.GPR = s.GPR) (flags : x.FlagInputEq r s)
    (load : rmw x.op = true → memLoad r.external (x.addr r) x.bits = memLoad s.external (x.addr s) x.bits) :
    x.effect r = x.effect s := by
  have prior : (if rmw x.op then memLoad r.external (x.addr r) x.bits else 0) =
      (if rmw x.op then memLoad s.external (x.addr s) x.bits else 0) := by
    split <;> first | exact load (by assumption) | rfl
  unfold FlagInputEq at flags
  simp only [effect, prior]
  rw [source_eq (operand x.op) regs, x.addr_eq regs, flags]

theorem destination {σ} [PhysicalMemory σ] (x : ScalarStore) (s : X86.State σ) :
    ∃ wr ∈ (x.effect s).writes, wr.component = .mem (x.addr s) (x.bits/8) := by
  exact ⟨_, List.mem_singleton_self _, Write.component_mem _ _⟩

theorem full {σ} [PhysicalMemory σ] (x : ScalarStore) (s : X86.State σ) (aligned : x.bits % 8 = 0) :
    ∀ wr ∈ (x.effect s).writes, wr.Full := by
  intro wr member
  have eq := List.mem_singleton.mp member
  subst wr
  exact aligned

private theorem determined {bits} (op : StoreOp bits) (old val : BitVec bits) (input : Bool)
    {out : StatusFlagsOutcome} (writes : (result op old val input).2 = some out)
    (f : StatusFlag) (live : Live op f) : ∃ v, out.get f = some v := by
  cases op <;> cases writes
  all_goals cases f <;> first | exact ⟨_, rfl⟩ | exact False.elim (live rfl)

theorem projected {text} {x : ScalarStore} {row : LinkedRule text} (checked : x.Checked row)
    {r : RamState} {k : KernelState} {live : StatusFlag → Prop} (i : StepInputs)
    (eq : x.effect r = x.effect (attemptState k i.bits)) (incoming : SameFlags (Incoming x.op live) r k)
    (defined : ∀ f, live f → Live x.op f) :
    ProjectedEffects live r k (row.ramEffect r) (row.effect (attemptState k i.bits)) := by
  rw [checked.bareEffect, checked.kernelEffect]
  refine ⟨congrArg Effect.rip eq, congrArg Effect.writes eq, ?_⟩
  intro f hf
  rw [← eq]
  cases flag : (x.effect r).flags with
  | none =>
    simp only [Effect.flag, flag]
    have kept : keepsFlags x.op = true := by
      unfold effect at flag
      cases eq : x.op <;> simp [eq, result] at flag <;> rfl
    exact ⟨_, congrArg some (incoming f ⟨hf, kept⟩), rfl⟩
  | some out =>
    obtain ⟨v, known⟩ := determined x.op _ _ _ flag f (defined f hf)
    exact ⟨v, by simp [Effect.flag, flag, known], by simp [Effect.flag, flag, known]⟩

end ScalarStore
end ProvableZdr.Gate.CryptoBridge
