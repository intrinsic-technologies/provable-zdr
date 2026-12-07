import ProvableZdr.Gate.CryptoBridge.Walk.Ordinary
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- A register-only instruction can keep its input status flags or compute a
specified subset of fresh flags. The other status bits may be undefined. -/
inductive FlagResult where
  | keep
  | write (defined : StatusFlag → Prop)

def FlagResult.checked (action : FlagResult) (e : Effect) : Prop :=
  match action with
  | .keep => e.flags = none
  | .write defined => ∃ out, e.flags = some out ∧ ∀ f, defined f → (out.get f).isSome

def FlagResult.supplies (action : FlagResult) (before after : StatusFlag → Prop) : Prop :=
  ∀ f, after f → match action with | .keep => before f | .write defined => defined f

/-- Evaluating both release effects on this RAM tests, by reduction, that the
instruction obtains all its inputs from the GPRs. The separate flag check
also covers instructions that retain the incoming status word. -/
def registers {σ} (s : X86.State σ) : RamState := { (default : RamState) with GPR := s.GPR }

def fullRegister (wr : Write) : Bool :=
  match wr.dst with | .reg _ => wr.n == 64 | _ => false

theorem writesOfRegisters {e : Effect} (checked : e.writes.all fullRegister = true) :
    ∀ wr ∈ e.writes, wr.Full ∧ ∀ a, ¬ wr.component.Covers a := by
  intro wr present
  obtain check := List.all_eq_true.mp checked wr present
  rcases wr with @⟨n, dst, value⟩
  cases dst <;> simp [fullRegister] at check
  subst n
  exact ⟨by trivial, fun _ h => h.elim⟩

structure Registered {text} (table : BodyTable text) (pc next : BitVec 64) (action : FlagResult) : Prop where
  row : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = (fun r => r.RIP = pc) ∧ row.guard = (fun k => k.RIP = pc) ∧
    (∀ r, (row.ramEffect r).rip = next) ∧
    (∀ r, row.ramEffect r = row.ramEffect (registers r)) ∧
    (∀ k, row.effect k = row.ramEffect (registers k)) ∧
    (∀ r, action.checked (row.ramEffect r)) ∧
    (∀ r, ∀ wr ∈ (row.ramEffect r).writes, wr.Full ∧ ∀ a, ¬ wr.component.Covers a) ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem register {text} {table : BodyTable text} {pc next action} {row} (found : table.lookup pc.toNat = some row)
    (guards : (row.ramGuard, row.guard) = (fun r => r.RIP = pc, fun k => k.RIP = pc))
    (fallthrough : ∀ r, (row.ramEffect r).rip = next)
    (ram : ∀ r, row.ramEffect r = row.ramEffect (registers r))
    (process : ∀ k, row.effect k = row.ramEffect (registers k))
    (flags : ∀ r, FlagResult.checked action (row.ramEffect r))
    (full : ∀ r, (row.ramEffect r).writes.all fullRegister = true)
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Registered table pc next action := by
  simp only [Prod.mk.injEq] at guards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at encoding
  obtain ⟨⟨tag, free⟩, size⟩ := encoding
  refine ⟨row, found, ?_, guards.1, guards.2, fallthrough, ram, process, flags, fun r => writesOfRegisters (full r), free, size⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

/-- Check the decoded GPR-only effect and each required flag on the concrete
row. A row fails to register if a live output flag is unspecified. -/
macro "check_register_row" : tactic => `(tactic| (
  apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) rfl
  intro r
  first
  | rfl
  | refine ⟨_, rfl, ?_⟩
    intro f hf
    cases f <;> first | rfl | exact hf.elim | exact (hf rfl).elim))

theorem project {text row input output action} {r : RamState} {k : KernelState}
    (incoming : SameFlags input r k) (i : StepInputs)
    (same : (row : LinkedRule text).ramEffect r = row.effect (attemptState k i.bits))
    (flags : FlagResult.checked action (row.ramEffect r)) (use : FlagResult.supplies action input output) :
    ProjectedEffects output r k (row.ramEffect r) (row.effect (attemptState k i.bits)) := by
  rw [← same]
  refine ⟨rfl, rfl, ?_⟩
  intro f hf
  cases action with
  | keep =>
    change (row.ramEffect r).flags = none at flags
    refine ⟨(StatusFlags.ofRFLAGS k.RFLAGS).get f, ?_, ?_⟩
    · simpa only [Effect.flag, flags] using congrArg some (incoming f (use f hf))
    · simp only [Effect.flag, flags]
  | write defined =>
    obtain ⟨out, value, determined⟩ := flags
    obtain ⟨v, actual⟩ := Option.isSome_iff_exists.mp (determined f (use f hf))
    exact ⟨v, by simpa only [Effect.flag, value] using actual, by simpa only [Effect.flag, value] using actual⟩

theorem reached {h e ret state initial f g n m j r p k input output pc next action} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    (reg : Registered (keyBodyTable w key) pc next action) (ip : k.RIP = pc)
    (ready : KeyReady input r p k) (use : action.supplies input output) (i : StepInputs) : ∃ t q u,
      KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
        (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
        r p k i t q u ∧ KeyReady output t q u ∧ t.RIP = next ∧ ∃ row, (keyBodyTable w key).lookup pc.toNat = some row ∧
          (row.ramEffect r).Holds r t ∧ (row.ramEffect p).Holds p q ∧ (row.effect (attemptState k i.bits)).Holds k u := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, found, rules, rg, kg, fallthrough, bare, kernel, flags, full, free, length⟩ := reg.row
  have effectEq {a : RamState} (cpu : Ascon.AtCPU v.watch a k) : row.ramEffect a = row.effect (attemptState k i.bits) := by
    have gpr : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    exact (bare a).trans ((congrArg row.ramEffect (by simp only [registers, gpr])).trans (kernel _).symm)
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free length ready.ram ready.shadow ready.kernel i (rg ▸ cur.fullCPU.rip.trans ip)
    (rg ▸ cur.smallCPU.rip.trans ip) (kg ▸ ip)
    (project ready.flags i (effectEq cur.fullCPU) (flags r) use)
    (project ready.shadowFlags i (effectEq cur.smallCPU) (flags p) use)
    (fun wr mem => (full r wr mem).1) (fun wr mem a hit => ((full r wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩, left.ramHeld.rip.trans (fallthrough r),
    row,found,left.ramHeld,right.ramHeld,left.kernelHeld⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect
