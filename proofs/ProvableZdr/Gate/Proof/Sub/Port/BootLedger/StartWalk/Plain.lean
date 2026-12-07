import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.StartWalk.Common

/-! # Boot ledger walk: plain steps of `gate_main`

A `gate_main` instruction whose row and successor rows carry no register facts (`mainLevel`):
its census step keeps the call chain and lands on PCs whose level asks no more than the source's.
One kernel check over the census entries of `gate_main` (`plainOK`) covers all of them. -/

set_option linter.deprecated false

namespace ProvableZdr.Gate.Proof.Boot.W1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census

theorem bootRow_entry {h : List Edge} {s mode ctx} (c : callers h = []) :
    bootRow h s mode ctx = entryRow h s ctx := by
  unfold bootRow; rw [c]

theorem bootRow_main {h : List Edge} {s mode ctx} (c : callers h = [0x40000a]) :
    bootRow h s mode ctx = mainRow h s ctx := by
  unfold bootRow; rw [c]; rfl

def levelLe (n : BitVec 64) (l : Nat) : Bool :=
  match mainLevel n.toNat with
  | some l' => decide (l' ≤ l)
  | none => false

def seKeeps : StackEffect → Bool
  | .keep => true
  | .add _ => true
  | _ => false

def npOK (l : Nat) : NextPC → Bool
  | .fall n => levelLe n l
  | .branch t (some f) => levelLe t l && levelLe f l
  | .branch t none => levelLe t l
  | _ => false

def plainOK (e : BitVec 64 × StepKind) : Bool :=
  match mainLevel e.1.toNat, e.2 with
  | some l, .ord se np => seKeeps se && npOK l np
  | _, _ => false

def plainPCs : List Nat := (F400980P0.entries.filter plainOK).map (·.1.toNat)

/-- A target at a plain level. -/
theorem target_plain {h : List Edge} {u : KernelState} {l : Nat} {n : BitVec 64}
    (sel : Control.selected u) (c : callers h = [0x40000a]) (rip : u.RIP = n)
    (le : levelLe n l = true) (x : Level l h u) : Pid1Positions (bootRow h u) u := by
  unfold levelLe at le
  cases hm : mainLevel n.toNat with
  | none => rw [hm] at le; cases le
  | some l' =>
    rw [hm] at le
    refine Pid1Positions.of_selected sel ?_
    rw [bootRow_main c]
    exact mainRow_of_level (l := l') (by rw [capture_rip, rip]; exact hm)
      (x.mono (of_decide_eq_true le))

theorem plain_step {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (c : callers h = [0x40000a]) (p : s.RIP.toNat ∈ plainPCs)
    (row : mainRow h s (ThreadContext.capture s)) :
    Pid1Positions (bootRow (h ++ [⟨s, .run i, u, es⟩]) u) u := by
  obtain ⟨⟨pc, k⟩, mem, ep⟩ := List.mem_map.mp p
  have memE := (List.mem_filter.mp mem).1
  have ok : plainOK (pc, k) = true := (List.mem_filter.mp mem).2
  have atPC : s.RIP = pc := BitVec.toNat_inj.mp ep.symm
  have spec := F400980P0.step_region (pc, k) memE inv active atPC step
  have mv := moves inv mi active step
  unfold plainOK at ok
  simp only at ok
  cases hl : mainLevel pc.toNat with
  | none => rw [hl] at ok; cases ok
  | some l =>
  rw [hl] at ok
  have src : Level l h s := level_of_mainRow (by rw [capture_rip, atPC]; exact hl) row
  have tgt : Level l (h ++ [⟨s, .run i, u, es⟩]) u := src.move mv
  cases k with
  | sys => cases ok
  | ord se np =>
  obtain ⟨rr, seH, npH⟩ := spec
  have sel := selected_of_runRow rr active
  simp only [Bool.and_eq_true] at ok
  obtain ⟨okS, okN⟩ := ok
  have keep : stackChange ⟨s, .run i, u, es⟩ = .keep := by
    cases se with
    | keep => exact seH.2
    | add d => exact seH.2
    | _ => cases okS
  have c' : callers (h ++ [⟨s, .run i, u, es⟩]) = [0x40000a] := (callers_keep keep).trans c
  cases np with
  | fall n => exact target_plain sel c' npH.1 okN tgt
  | branch t f =>
    obtain ⟨_, _, _, _, dest⟩ := npH
    cases f with
    | none =>
      rcases dest with d | ⟨_, d, _⟩
      · exact target_plain sel c' d okN tgt
      · cases d
    | some f =>
      simp only [npOK, Bool.and_eq_true] at okN
      rcases dest with d | ⟨f', d, rip, _⟩
      · exact target_plain sel c' d okN.1 tgt
      · cases d; exact target_plain sel c' rip okN.2 tgt
  | _ => cases okN

end ProvableZdr.Gate.Proof.Boot.W1
