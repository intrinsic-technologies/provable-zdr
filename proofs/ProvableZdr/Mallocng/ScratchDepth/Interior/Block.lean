import ProvableZdr.Mallocng.ScratchDepth.Interior.Instruction

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs

/-- The physical states at the ends of an instruction, using its actual SSA
    register maps and the evaluation of that instruction's operations. -/
def Delta {n m} (src dst : RegMap) (ops : Ops (OpOn KernelData) n m) (d e : Nat) : Prop :=
  ∀ {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData} {s t : KernelState},
    At src v s → At dst w t → ops.eval (dialect cm) v k = some (w,u) →
    rsp t = rsp s + BitVec.ofNat 64 d - BitVec.ofNat 64 e

theorem Delta.kept {n m src dst d i} {ops : Ops (OpOn KernelData) n m}
    (before : (4,i) ∈ src) (after : (4,i) ∈ dst) : Delta src dst ops d d := by
  intro _ _ _ _ _ _ _ left right ran
  simpa only [BitVec.add_sub_cancel] using same_slot left right before after ops ran

theorem Delta.updated {n m src dst d e i j} {ops : Ops (OpOn KernelData) n m}
    (before : (4,i) ∈ src) (after : (4,j) ∈ dst)
    (update : ∀ {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData},
      ops.eval (dialect cm) v k = some (w,u) → ∀ (hi : i < n) (hj : j < m),
        w[j].get 64 = v[i].get 64 + BitVec.ofNat 64 d - BitVec.ofNat 64 e) : Delta src dst ops d e := by
  intro cm v w k u s t left right ran
  obtain ⟨hi,eq₀⟩ := left 4 i before
  obtain ⟨hj,eq₁⟩ := right 4 j after
  have h := update ran hi hj
  rw [eq₀, eq₁] at h
  exact h

/-- One depth for each pre-instruction boundary, including the terminal
    instruction. The terminal's transfer belongs to the CFG edge. -/
inductive Depths : {n : Nat} → InstrsOn KernelData Target Target.sig n → List Nat → Prop where
  | last {n map pc bytes count} {body : Body KernelData n} (d : Nat) :
      Depths (.last map pc bytes count body) [d]
  | cons {n m map pc bytes} {ops : Ops (OpOn KernelData) n m} {tail : InstrsOn KernelData Target Target.sig m}
      {d e ds} (step : Delta map tail.map ops d e) (steps : Depths tail (e :: ds)) :
      Depths (.cons map pc bytes ops tail) (d :: e :: ds)

theorem Depths.length {n} {is : InstrsOn KernelData Target Target.sig n} {ds}
    (h : Depths is ds) : ds.length = is.counts.length := by
  induction h with
  | last => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Index the table by the same instruction index as the image's ThreadAt
    certificate, retaining the SSA scope of the residual operations. -/
theorem Depths.drop {n} {is : InstrsOn KernelData Target Target.sig n} {ds}
    (h : Depths is ds) (i : Nat) (live : i < ds.length) :
    Depths (is.drop i).2 (ds.drop i) := by
  induction h generalizing i with
  | last d =>
    cases i with
    | zero => exact .last d
    | succ i => simp at live
  | cons delta tail ih =>
    cases i with
    | zero => exact .cons delta tail
    | succ i => exact ih i (by simpa using live)

theorem AtDepth.instruction {n m src dst d e} {ops : Ops (OpOn KernelData) n m}
    (effect : Delta src dst ops d e) {cm v w k u s t entry}
    (running : AtDepth entry d s) (fits : e ≤ entry.toNat)
    (left : At src v s) (right : At dst w t) (ran : ops.eval (dialect cm) v k = some (w,u)) :
    AtDepth entry e t := by
  refine ⟨?_,fits⟩
  rw [effect left right ran,running.address,BitVec.sub_add_cancel]

/-- One successful instruction's SSA evaluation suffices to identify the
    physical successor and its depth, even if a later guard fails. -/
theorem AtDepth.runInstruction {n m src d e} {ops : Ops (OpOn KernelData) n m}
    {tail : InstrsOn KernelData Target Target.sig m} {cm blockCode pc bytes v w k u s t entry input}
    (depth : Delta src tail.map ops d e)
    (native : InstrStepOn engineMachine cm blockCode src pc bytes ops tail.map tail.address)
    (ready : InstrStart engineMachine cm blockCode src pc (bytes ++ tail.code) v k s)
    (ran : ops.eval (dialect cm) v k = some (w,u))
    (go : Engine.step Machine.Profile.platform s (.run input) = .next t [])
    (anchor : AtDepth entry d s) (room : e ≤ entry.toNat) :
    InstrStart engineMachine cm blockCode tail.map tail.address tail.code w u t ∧ AtDepth entry e t := by
  obtain ⟨actual,step,_,_,afterStep⟩ := native.run tail.code v k s ready w u ran input
  rw [go] at step
  cases step
  exact ⟨afterStep,anchor.instruction depth room ready.related afterStep.related ran⟩

/-- A prefix of processor run decisions from the block's actual entry. -/
inductive Runs : KernelState → List StepInputs → KernelState → Prop where
  | nil (s) : Runs s [] s
  | cons {s t u input inputs} (next : Engine.step Machine.Profile.platform s (.run input) = .next t [])
      (rest : Runs t inputs u) : Runs s (input :: inputs) u

/-- Replay a physical prefix of a block whose remaining body can finish
    without a failed guard. The prefix stops before the terminal transfer.
    For an individual successful instruction, use `AtDepth.runInstruction`. -/
theorem Depths.prefix {n} {is : InstrsOn KernelData Target Target.sig n} {ds}
    (table : Depths is ds) {cm blockCode reach} (lock : BlockLockstep engineMachine cm reach blockCode is)
    {v : Values Value n} {k : KernelData} {s t entry inputs}
    (ready : InstrStart engineMachine cm blockCode is.map is.address is.code v k s)
    (body : is.block.eval (dialect cm) v k ≠ .stuck)
    (anchor : AtDepth entry (ds.headD 0) s) (room : ∀ d ∈ ds, d ≤ entry.toNat)
    (run : Runs s inputs t) (len : inputs.length < ds.length) :
    AtDepth entry ds[inputs.length] t := by
  induction table generalizing inputs s t k with
  | last d =>
    cases run with
    | nil => exact anchor
    | cons => simp at len
  | @cons n m map pc bytes ops tail d e ds delta more ih =>
    cases run with
    | nil => exact anchor
    | @cons _ mid _ input inputs go path =>
      cases lock with
      | cons native _ tailLock =>
        change (ops.append tail.block).eval _ _ _ ≠ .stuck at body
        rw [Block.eval_append] at body
        cases ran : ops.eval (dialect cm) v k with
        | none => simp only [ran] at body; contradiction
        | some pair =>
          obtain ⟨w,u⟩ := pair
          simp only [ran] at body
          obtain ⟨atNext,nextDepth⟩ := AtDepth.runInstruction delta native ready ran go anchor (room e (by simp))
          exact ih tailLock atNext body nextDepth (fun a ha => room a (List.mem_cons_of_mem _ ha))
            path (by simpa using len)

end ProvableZdr.Mallocng.ScratchDepth.Interior
