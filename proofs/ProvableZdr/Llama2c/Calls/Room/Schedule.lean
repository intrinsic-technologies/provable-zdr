import ProvableZdr.Mallocng.Budget.Release
import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Calls.Room

open Spec.Llama2c Mallocng Budget Llama2c.RunState

/-- Targets distinguish frees even though every free passes the same empty request. -/
inductive FreeTarget where
  | checkpointFile | tokenizerFile | scratch | prompt | sampler
  | piece (i : Nat) | table | scores | index
  | weight (a : MapWeights.Allocation) | field (f : RunState.Field)

/-- Heap calls outside the amortized piece loop. -/
inductive Site where
  | checkpointFile | weight (a : MapWeights.Allocation) | field (f : RunState.Field)
  | table | scores | tokenizerFile | sampler | prompt | index | scratch
  | free (target : FreeTarget)

def Site.request : Site → Option Nat
  | .checkpointFile | .tokenizerFile => some Musl.Stdio.allocationBytes
  | .weight a => some a.bytes
  | .field f => some f.bytes
  | .table | .sampler => some (8 * releaseConfig.vocabSize)
  | .scores => some (4 * releaseConfig.vocabSize)
  | .prompt => some (1152 * 4)
  | .index => some (16 * releaseConfig.vocabSize)
  | .scratch => some (2 * maxPiece + 3)
  | .free _ => none

def Site.pages (s : Site) := s.request.elim 0 need
def cost (sites : List Site) := (sites.map Site.pages).sum

theorem cost_cons (s : Site) (ss : List Site) : cost (s :: ss) = s.pages + cost ss := rfl
theorem cost_append (s t : List Site) : cost (s ++ t) = cost s + cost t := by
  simp [cost]

def beforePieces : List Site :=
  [.checkpointFile, .free .checkpointFile] ++ MapWeights.Allocation.all.map .weight ++
    RunState.Field.all.map .field ++ [.table, .scores, .tokenizerFile]

def closeAndChat : List Site := [.free .tokenizerFile, .sampler, .prompt]

/-- Heap calls during one or more encodes. The first encode also builds the sorted index. -/
def temporaries : Nat → List Site
  | 0 => []
  | k + 1 => .scratch :: .free .scratch :: temporaries k

def encodes (k : Nat) : List Site := (if k = 0 then [] else [.index]) ++ temporaries k

def teardownTargets : List FreeTarget :=
  [.prompt, .sampler] ++ (List.range releaseConfig.vocabSize).map .piece ++ [.table, .scores, .index] ++
    MapWeights.Allocation.all.map .weight ++ RunState.Field.all.map .field

def afterPieces (k : Nat) : List Site := closeAndChat ++ encodes k ++ teardownTargets.map .free

/-- Moving the tokenizer FILE behind its two tables is the only reordering in the
fixed census. The projection drops fclose, and excludes amortized pieces and scratch. -/
theorem fixedSchedule :
    ((beforePieces ++ closeAndChat ++ [Site.index]).filterMap Site.request).Perm DataBudget.fixed := by
  decide +kernel

/-- The suffix reserve includes the lazy index and one temporary per release position. -/
def afterAllowance := cost closeAndChat + Site.index.pages + 24 * nSteps

theorem allowance_split :
    releaseAllowance = cost beforePieces + (pieceAllowance 32000 + afterAllowance) := by
  decide +kernel

theorem freeCost (targets : List FreeTarget) : cost (targets.map Site.free) = 0 := by
  induction targets with
  | nil => rfl
  | cons a xs ih => simpa only [List.map_cons, cost_cons, show (Site.free a).pages = 0 from rfl,
      Nat.zero_add] using ih

theorem temporaryCost (k : Nat) : cost (temporaries k) = 24 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [temporaries, cost_cons, show Site.scratch.pages = 24 from rfl,
      show (Site.free .scratch).pages = 0 from rfl, Nat.zero_add, ih]
    omega

theorem afterFits {k : Nat} (turns : k ≤ nSteps) : cost (afterPieces k) ≤ afterAllowance := by
  simp only [afterPieces, encodes, cost_append, freeCost, Nat.add_zero, temporaryCost, afterAllowance]
  split
  · subst k
    change _ + (0 + 24 * 0) ≤ _
    omega
  · change _ + (Site.index.pages + 24 * k) ≤ _
    omega

end ProvableZdr.Llama2c.Calls.Room
