import ProvableZdr.Mallocng.ScratchDepth.Interior.Instruction
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry
import X86Proofs.Lift.Generated.Footprints.Jmp

/-! Dead-RSP neutral block rules (`StepPreservesRsp`, `LastPreservesRsp`,
    `NeutralInstrs`, `DeadRspNeutral`) and live-to-dead jump rules (`DeadJumpOk`).

    A block in which the lifted IR marks RSP dead (`(4,4) ∉ is.map`), e.g.
    return-staging blocks that only write a return register or `errno` before
    jumping to an epilogue, still preserves physical `rsp` on every instruction.
    Stating `StepPreservesRsp` / `LastPreservesRsp` directly against `Engine.step`
    and `engineMachine.RunsEffect` lets `AtDepth base d s` survive across such
    blocks without requiring `(4,4) ∈ map`.
-/

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-! ## Core predicates -/

/-- A non-terminal instruction that physically preserves `rsp`, regardless of
    whether RSP is tracked in the SSA register maps. -/
def StepPreservesRsp {n m : Nat} (cm : CodeMap) (map : RegMap) (pc : BitVec 64)
    (bytes : List UInt8) (ops : Ops (OpOn KernelData) n m) : Prop :=
  ∀ {blockCode rest v w k u s s' input},
    InstrStart engineMachine cm blockCode map pc (bytes ++ rest) v k s →
    ops.eval (dialect cm) v k = some (w, u) →
    Engine.step Machine.Profile.platform s (.run input) = .next s' [] →
    rsp s' = rsp s

/-- A terminal instruction that physically preserves `rsp` whenever its IR body
    is not stuck. Used both by `DeadRspNeutral` blocks and by live-RSP `jcc`
    blocks that can jump into a dead-RSP block (`DeadRspNeutral` or
    `EpilogueFp`). -/
def LastPreservesRsp {n : Nat} (cm : CodeMap) (map : RegMap) (pc : BitVec 64)
    (bytes : List UInt8) (body : Body KernelData n) : Prop :=
  ∀ {blockCode v k s s' input},
    InstrStart engineMachine cm blockCode map pc bytes v k s →
    body.eval (dialect cm) v k ≠ .stuck →
    Engine.step Machine.Profile.platform s (.run input) = .next s' [] →
    rsp s' = rsp s

/-- Every instruction in a dead-RSP neutral block preserves physical `rsp`, and
    its terminal only branches locally to targets at the same depth `d`
    (never making calls, syscalls, returns, or indirect transfers). -/
inductive NeutralInstrs (depthAt : Sym → Nat → Nat) (fn : Sym) (cm : CodeMap) (d : Nat) :
    {n : Nat} → InstrsOn KernelData Target Target.sig n → Prop where
  | last {n map addr bytes count} {body : Body KernelData n}
      (keep : LastPreservesRsp cm map addr bytes body)
      (localOnly : ∀ (v : Values Value n) (k : KernelData),
        match body.eval (dialect cm) v k with
        | .jump ⟨.local b', _, _⟩ => depthAt fn b' = d
        | .stuck => True
        | _ => False) :
      NeutralInstrs depthAt fn cm d (.last map addr bytes count body)
  | cons {n m map addr bytes} {ops : Ops (OpOn KernelData) n m}
      {tail : InstrsOn KernelData Target Target.sig m}
      (keep : StepPreservesRsp cm map addr bytes ops)
      (rest : NeutralInstrs depthAt fn cm d tail) :
      NeutralInstrs depthAt fn cm d (.cons map addr bytes ops tail)

/-- Block-level certificate for a dead-RSP neutral block at static depth
    `depthAt fn b ≤ maxDepth`. -/
structure DeadRspNeutral (maxDepth : Nat) (depthAt : Sym → Nat → Nat) (fn : Sym) (b : Nat)
    (cm : CodeMap) (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop where
  within : depthAt fn b ≤ maxDepth
  neutral : NeutralInstrs depthAt fn cm (depthAt fn b) is

/-- Whenever a live-RSP block's terminal instruction jumps locally to a
    dead-RSP target (`isDeadTarget b'`), the physical successor's `rsp` agrees
    with the branch's SSA RSP argument `args[4]`, matching `StartLive.rsp`
    without requiring `(4,4)` to be live at `b'`. -/
def DeadJumpOk (isDeadTarget : Nat → Prop) (cm : CodeMap) :
    {n : Nat} → InstrsOn KernelData Target Target.sig n → Prop
  | _, .cons _ _ _ _ tail => DeadJumpOk isDeadTarget cm tail
  | _, .last map addr bytes _ body =>
    ∀ {b' : Nat} {args : Values Value Reg.count} {m' : KernelData}
      {blockCode : CodeMap} {v : Values Value _} {k : KernelData}
      {s s' : KernelState} {input : StepInputs},
      InstrStart engineMachine cm blockCode map addr bytes v k s →
      body.eval (dialect cm) v k = .jump ⟨.local b', args, m'⟩ →
      isDeadTarget b' →
      Engine.step Machine.Profile.platform s (.run input) = .next s' [] →
      rsp s' = (args[4]'(by exact (by decide : 4 < Reg.count))).get 64

/-! ## Structural lemmas -/

theorem NeutralInstrs.drop {depthAt fn cm d n} {is : InstrsOn KernelData Target Target.sig n}
    (h : NeutralInstrs depthAt fn cm d is) (i : Nat) :
    NeutralInstrs depthAt fn cm d (is.drop i).2 := by
  induction h generalizing i with
  | last keep loc => cases i <;> exact .last keep loc
  | cons keep rest ih =>
    cases i with
    | zero => exact .cons keep rest
    | succ i => exact ih i

theorem DeadJumpOk.drop {isDeadTarget cm n}
    {is : InstrsOn KernelData Target Target.sig n}
    (h : DeadJumpOk isDeadTarget cm is) (i : Nat) :
    DeadJumpOk isDeadTarget cm (is.drop i).2 := by
  induction is generalizing i with
  | last => cases i <;> exact h
  | cons _ _ _ _ _ ih =>
    cases i with
    | zero => exact h
    | succ i => exact ih h i

theorem DeadJumpOk.vacuous {isDeadTarget cm n}
    {is : InstrsOn KernelData Target Target.sig n}
    (none_dead : ∀ b', ¬ isDeadTarget b') :
    DeadJumpOk isDeadTarget cm is := by
  induction is with
  | last =>
    intro b' _ _ _ _ _ _ _ _ _ _ hdead _
    exact (none_dead b' hdead).elim
  | cons _ _ _ _ _ ih => exact ih

/-- A `jcc` block (`.letOp (.pure _) _ (.terminate (.condBr ...))`) that
    physically preserves `rsp` and forwards live RSP slot `i` into `args[4]` on
    both arms satisfies `DeadJumpOk` for any `isDeadTarget`. -/
theorem DeadJumpOk.of_condBr_keepRsp {isDeadTarget : Nat → Prop} {cm : CodeMap}
    {n arity count i b1 b2 : Nat} {map : RegMap} {addr : BitVec 64} {bytes : List UInt8}
    {op : Vector Value arity → Value} {opArgs : Vector (Fin n) arity} {c : Fin (n + 1)}
    {a1 a2 : Vector (Fin (n + 1)) Reg.count}
    (keep : LastPreservesRsp cm map addr bytes
      (.letOp (.pure op) opArgs (.terminate (.condBr c ⟨.local b1, a1⟩ ⟨.local b2, a2⟩))))
    (h4 : (4, i) ∈ map)
    (ha1 : (a1[4]'(by exact (by decide : 4 < Reg.count))).val = i)
    (ha2 : (a2[4]'(by exact (by decide : 4 < Reg.count))).val = i) :
    DeadJumpOk isDeadTarget cm
      (.last map addr bytes count
        (.letOp (.pure op) opArgs (.terminate (.condBr c ⟨.local b1, a1⟩ ⟨.local b2, a2⟩)))) := by
  intro b' args m' blockCode v k s s' input start heval _ go
  have hrsp : rsp s' = rsp s := keep start (by rw [heval]; intro h; cases h) go
  obtain ⟨hi, eqRsp⟩ := start.related 4 i h4
  have hs : v[i].get 64 = rsp s := by rw [eqRsp]; rfl
  simp only [Block.eval, dialect, OpOn.eval, Terminator.eval] at heval
  by_cases hcond : (Vector.push v (op (v.select opArgs)))[c].truth = true
  · simp only [hcond, ↓reduceIte, Edge.eval] at heval
    cases heval
    rw [hrsp, ← hs]
    simp only [Values.select, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
      Vector.getElem_toList, Fin.getElem_fin, ha1, Vector.getElem_push_lt hi]
  · simp only [hcond, Edge.eval] at heval
    cases heval
    rw [hrsp, ← hs]
    simp only [Values.select, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
      Vector.getElem_toList, Fin.getElem_fin, ha2, Vector.getElem_push_lt hi]

/-! ## Physical RSP preservation from `engineMachine.RunsEffect` -/

/-- Any effect whose component footprint excludes `.reg 4` (RSP) preserves
    physical `rsp` between `clearRep s` and `clearRep u`. -/
theorem effectHolds_preserves_rsp {s u : KernelState} {e : Effect}
    (h : e.Holds (clearRep s) (clearRep u)) (hno : Component.reg 4 ∉ e.components) :
    rsp u = rsp s :=
  h.agrees.read (n := 64) hno

/-- Derive `rsp s' = rsp s` from `engineMachine.RunsEffect` whenever
    `Component.reg 4 ∉ (e s).components`. -/
theorem runsEffect_preserves_rsp {cm blockCode : CodeMap} {pc : BitVec 64} {bytes rest : List UInt8}
    {L : List Reg} {pre : KernelState → Prop} {e : KernelState → Effect}
    {n : Nat} {map : RegMap} {v : Values Value n} {k : KernelData} {s s' : KernelState}
    {input : StepInputs}
    (runs : engineMachine.RunsEffect cm blockCode pc bytes L pre e)
    (start : InstrStart engineMachine cm blockCode map pc (bytes ++ rest) v k s)
    (hpre1 : pre s) (hpre2 : pre (stateOf pc (entriesOf L s) s.external))
    (hok : WriteGuard.WritesOk cm (e s).components s.external)
    (hno : Component.reg 4 ∉ (e s).components)
    (go : Engine.step Machine.Profile.platform s (.run input) = .next s' []) :
    rsp s' = rsp s := by
  have hbytes : ∀ x ∈ codeRange pc bytes, x ∈ blockCode := fun x hx =>
    start.bytesIn x (by rw [codeRange_append]; exact List.mem_append_left _ hx)
  obtain ⟨u, hstep, _, _, _, _, hholds, _⟩ :=
    runs s start.rip start.ready start.codeIn hbytes start.blockIn hpre1 hpre2 hok input
  rw [go] at hstep
  cases hstep
  exact effectHolds_preserves_rsp hholds hno

/-- Pure-register / control-flow instruction (`L = []`, `pre` implied by `s.RIP = pc`,
    no memory writes, `.reg 4 ∉ (e s).components`): preserves physical `rsp` on
    every step, both as `.cons` and as `.last`. -/
theorem stepPreservesRsp_of_pure {cm : CodeMap} {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {e : KernelState → Effect}
    {n m : Nat} {map : RegMap} {ops : Ops (OpOn KernelData) n m}
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes [] pre e)
    (hpre : ∀ s, s.RIP = pc → pre s)
    (hok : ∀ s, WriteGuard.WritesOk cm (e s).components s.external)
    (hno : ∀ s, Component.reg 4 ∉ (e s).components) :
    StepPreservesRsp cm map pc bytes ops := by
  intro blockCode rest v w k u s s' input start _ go
  exact runsEffect_preserves_rsp (runs blockCode) start
    (hpre s start.rip) (hpre _ rfl) (hok s) (hno s) go

theorem lastPreservesRsp_of_pure {cm : CodeMap} {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {e : KernelState → Effect}
    {n : Nat} {map : RegMap} {body : Body KernelData n}
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes [] pre e)
    (hpre : ∀ s, s.RIP = pc → pre s)
    (hok : ∀ s, WriteGuard.WritesOk cm (e s).components s.external)
    (hno : ∀ s, Component.reg 4 ∉ (e s).components) :
    LastPreservesRsp cm map pc bytes body := by
  intro blockCode v k s s' input start _ go
  have start' : InstrStart engineMachine cm blockCode map pc (bytes ++ []) v k s := by
    simpa only [List.append_nil] using start
  exact runsEffect_preserves_rsp (runs blockCode) start'
    (hpre s start.rip) (hpre _ rfl) (hok s) (hno s) go

/-- Memory-accessing `.exec` instruction as the first op of `.cons`:
    extracts `pre` and `WritesOk` directly from `ops.eval = some _`. -/
theorem stepPreservesRsp_of_exec {cm : CodeMap} {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {e : KernelState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {n m : Nat} {map : RegMap}
    {args : Vector (Fin n) (Reg.operands R F).length}
    {next : Ops (OpOn KernelData) (n + 1) m}
    (facts : InstrFacts pc pre e R F cs)
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes (Reg.operands R F) pre e)
    (hargs : operandsOk map (Reg.operands R F) args = true)
    (hno : Component.reg 4 ∉ cs) :
    StepPreservesRsp cm map pc bytes (.letOp (.exec pc pre e (Reg.operands R F)) args next) := by
  intro blockCode rest v w k u s s' input start ran go
  cases hex : (OpOn.exec pc pre e (Reg.operands R F)).eval cm (v.select args) k with
  | none => simp [Ops.eval, hex] at ran
  | some vm =>
    rw [start.store] at hex
    have he := facts.effect_clearRep s
    obtain ⟨-, hok, -, -⟩ := exec_holds (ρ' := []) facts hargs (fun _ _ h => absurd h List.not_mem_nil)
      (t := clearRep s) start.rip start.related.to_clearRep (fun _ h => absurd h List.not_mem_nil) hex
    rw [he] at hok
    have hpre2 := exec_pre_stateOf hargs start.related hex
    have hpre1 := facts.pre s start.rip hpre2
    have hno' : Component.reg 4 ∉ (e s).components := by
      rw [facts.components s (.reg 4) rfl]
      exact hno
    exact runsEffect_preserves_rsp (runs blockCode) start hpre1 hpre2 hok hno' go

/-- Memory-accessing `.exec` instruction as the first op of `.last`:
    extracts `pre` and `WritesOk` directly from `body.eval ≠ .stuck`. -/
theorem lastPreservesRsp_of_exec {cm : CodeMap} {pc : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {e : KernelState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} {n : Nat} {map : RegMap}
    {args : Vector (Fin n) (Reg.operands R F).length}
    {tail : Body KernelData (n + 1)}
    (facts : InstrFacts pc pre e R F cs)
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes (Reg.operands R F) pre e)
    (hargs : operandsOk map (Reg.operands R F) args = true)
    (hno : Component.reg 4 ∉ cs) :
    LastPreservesRsp cm map pc bytes (.letOp (.exec pc pre e (Reg.operands R F)) args tail) := by
  intro blockCode v k s s' input start nonStuck go
  cases hex : (OpOn.exec pc pre e (Reg.operands R F)).eval cm (v.select args) k with
  | none => exact (nonStuck (by simp [Block.eval, hex])).elim
  | some vm =>
    rw [start.store] at hex
    have he := facts.effect_clearRep s
    obtain ⟨-, hok, -, -⟩ := exec_holds (ρ' := []) facts hargs (fun _ _ h => absurd h List.not_mem_nil)
      (t := clearRep s) start.rip start.related.to_clearRep (fun _ h => absurd h List.not_mem_nil) hex
    rw [he] at hok
    have hpre2 := exec_pre_stateOf hargs start.related hex
    have hpre1 := facts.pre s start.rip hpre2
    have hno' : Component.reg 4 ∉ (e s).components := by
      rw [facts.components s (.reg 4) rfl]
      exact hno
    have start' : InstrStart engineMachine cm blockCode map pc (bytes ++ []) v k s := by
      simpa only [List.append_nil] using start
    exact runsEffect_preserves_rsp (runs blockCode) start' hpre1 hpre2 hok hno' go

/-- Any pure `EngineSpec` with `R = []`, `F = []`, `pre s ↔ s.RIP = pc`, no
    memory writes, and `.reg 4 ∉ cs` preserves `rsp` on `.cons` and `.last`. -/
theorem stepPreservesRsp_of_pureFacts {cm : CodeMap} {pc : BitVec 64} {bytes : List UInt8}
    {e : KernelState → Effect} {cs : List Component} {n m : Nat} {map : RegMap}
    {ops : Ops (OpOn KernelData) n m}
    (facts : InstrFacts pc (fun s => s.RIP = pc) e [] [] cs)
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes [] (fun s => s.RIP = pc) e)
    (hnomem : ∀ s c, c ∈ (e s).components → ∀ x, ¬ c.Covers x)
    (hno : Component.reg 4 ∉ cs) :
    StepPreservesRsp cm map pc bytes ops := by
  refine stepPreservesRsp_of_pure runs (fun _ h => h)
    (fun s => WriteGuard.writesOk_of_noMem cm _ s.external (hnomem s)) ?_
  intro s
  rw [facts.components s (.reg 4) rfl]
  exact hno

theorem lastPreservesRsp_of_pureFacts {cm : CodeMap} {pc : BitVec 64} {bytes : List UInt8}
    {e : KernelState → Effect} {cs : List Component} {n : Nat} {map : RegMap}
    {body : Body KernelData n}
    (facts : InstrFacts pc (fun s => s.RIP = pc) e [] [] cs)
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes [] (fun s => s.RIP = pc) e)
    (hnomem : ∀ s c, c ∈ (e s).components → ∀ x, ¬ c.Covers x)
    (hno : Component.reg 4 ∉ cs) :
    LastPreservesRsp cm map pc bytes body := by
  refine lastPreservesRsp_of_pure runs (fun _ h => h)
    (fun s => WriteGuard.writesOk_of_noMem cm _ s.external (hnomem s)) ?_
  intro s
  rw [facts.components s (.reg 4) rfl]
  exact hno

/-! ## Concrete branch lemmas (`jcc`, `jmp`) -/

/-- Conditional jump `jcc` (`len = 2` for rel8, `len = 6` for rel32) preserves physical `rsp`. -/
theorem jcc_lastPreservesRsp {cm : CodeMap} {pc : BitVec 64} {len : Nat}
    {cc : BitVec 4} {off : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {n : Nat} {map : RegMap} {body : Body KernelData n}
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes []
      pre (jccEffect pc len cc off))
    (hpre : ∀ s, s.RIP = pc → pre s) :
    LastPreservesRsp cm map pc bytes body := by
  refine lastPreservesRsp_of_pure (e := jccEffect pc len cc off) runs hpre ?_ ?_
  · intro s
    apply WriteGuard.writesOk_of_noMem
    intro c hc x
    simp only [jccEffect, branchEffect_components, List.mem_singleton] at hc
    subst hc
    exact fun h => nomatch h
  · intro s
    simp [jccEffect, branchEffect_components]

/-- Direct jump `jmp` (`len = 2` for rel8, `len = 5` for rel32) preserves physical `rsp`. -/
theorem jmp_lastPreservesRsp {cm : CodeMap} {pc : BitVec 64} {len : Nat}
    {off : BitVec 64} {bytes : List UInt8}
    {pre : KernelState → Prop} {n : Nat} {map : RegMap} {body : Body KernelData n}
    (runs : ∀ blockCode, engineMachine.RunsEffect cm blockCode pc bytes []
      pre (fun _ => jmpEffect pc len off))
    (hpre : ∀ s, s.RIP = pc → pre s) :
    LastPreservesRsp cm map pc bytes body := by
  refine lastPreservesRsp_of_pure (e := fun _ => jmpEffect pc len off) runs hpre ?_ ?_
  · intro s
    apply WriteGuard.writesOk_of_noMem
    intro c hc x
    simp only [jmpEffect, Effect.components, List.map_nil, List.nil_append, List.mem_singleton] at hc
    subst hc
    exact fun h => nomatch h
  · intro s
    simp [jmpEffect, Effect.components]

/-! ## Decidable syntactic filter for `DeadJumpOk` on blocks with no dead-RSP targets -/

def termNoLocalIn (bad : Nat → Bool) {n : Nat} :
    Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.local k, _⟩ => !bad k
  | .br _ => true
  | .condBr _ e₁ e₂ =>
      (match e₁.target with | .local k => !bad k | _ => true) &&
      (match e₂.target with | .local k => !bad k | _ => true)
  | .switchBr _ cases =>
      cases.all fun p => match p.2.target with | .local k => !bad k | _ => true
  | .call _ _ => true
  | .switchCall _ _ _ => true
  | .ret _ _ => true

def bodyNoLocalIn (bad : Nat → Bool) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp op _ next => if isCutOp op then true else bodyNoLocalIn bad next
  | _, .terminate tr => termNoLocalIn bad tr

def instrsNoLocalIn (bad : Nat → Bool) : {n : Nat} → InstrsOn KernelData Target Target.sig n → Bool
  | _, .cons _ _ _ _ tail => instrsNoLocalIn bad tail
  | _, .last _ _ _ _ body => bodyNoLocalIn bad body

theorem bodyNoLocalIn_sound {bad : Nat → Bool} {n : Nat} {body : Body KernelData n}
    (h : bodyNoLocalIn bad body = true) {cm : CodeMap} {v : Values Value n} {k : KernelData}
    {b' : Nat} {args : Values Value Reg.count} {m' : KernelData}
    (heval : body.eval (dialect cm) v k = .jump ⟨.local b', args, m'⟩) :
    bad b' = false := by
  induction body generalizing k with
  | letOp op _ next ih =>
    cases op with
    | cut p => simp [Block.eval, dialect, OpOn.eval] at heval
    | const _ | pure _ | out _ _ _ _ | exec _ _ _ _ | expect _ =>
      simp only [bodyNoLocalIn, isCutOp, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Block.eval] at heval
      split at heval
      · exact ih h heval
      · cases heval
  | terminate tr =>
    cases tr with
    | br e =>
      obtain ⟨lbl, _⟩ := e
      cases lbl with
      | «local» b0 =>
        simp only [Block.eval, Terminator.eval, Edge.eval] at heval
        cases heval
        simpa [bodyNoLocalIn, termNoLocalIn] using h
      | _ => simp [Block.eval, Terminator.eval, Edge.eval] at heval
    | condBr _ e₁ e₂ =>
      simp only [bodyNoLocalIn, termNoLocalIn] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · obtain ⟨l₁, _⟩ := e₁
        cases l₁ with
        | «local» b0 =>
          simp only [Edge.eval] at heval; cases heval
          simpa using h1
        | _ => simp [Edge.eval] at heval
      · obtain ⟨l₂, _⟩ := e₂
        cases l₂ with
        | «local» b0 =>
          simp only [Edge.eval] at heval; cases heval
          simpa using h2
        | _ => simp [Edge.eval] at heval
    | switchBr _ cases =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval
      · rename_i edge hl
        have hmem := List.all_eq_true.mp h _ (mem_of_lookup_edge hl)
        obtain ⟨lbl, _⟩ := edge
        cases lbl with
        | «local» b0 =>
          simp only [Edge.eval] at heval; cases heval
          simpa using hmem
        | _ => simp [Edge.eval] at heval
      · cases heval
    | call _ _ => simp [Block.eval, Terminator.eval] at heval
    | switchCall _ _ _ =>
      simp only [Block.eval, Terminator.eval] at heval
      split at heval <;> cases heval
    | ret _ _ => simp [Block.eval, Terminator.eval] at heval

theorem DeadJumpOk.of_noLocalIn {bad : Nat → Bool} {cm n}
    {is : InstrsOn KernelData Target Target.sig n}
    (h : instrsNoLocalIn bad is = true) :
    DeadJumpOk (fun b' => bad b' = true) cm is := by
  induction is with
  | cons _ _ _ _ _ ih => exact ih h
  | last map addr bytes count body =>
    intro b' args m' blockCode v k s s' input _ heval hbad _
    have hfalse := bodyNoLocalIn_sound h heval
    rw [hbad] at hfalse
    cases hfalse

/-- Any block whose terminal is a pure `ret` (never jumping locally) satisfies
    `DeadJumpOk` for every `isDeadTarget`. -/
theorem DeadJumpOk.of_noLocal {isDeadTarget : Nat → Prop} {cm n}
    {is : InstrsOn KernelData Target Target.sig n}
    (h : instrsNoLocalIn (fun _ => true) is = true) :
    DeadJumpOk isDeadTarget cm is := by
  induction is with
  | cons _ _ _ _ _ ih => exact ih h
  | last map addr bytes count body =>
    intro b' args m' blockCode v k s s' input _ heval _ _
    exact nomatch bodyNoLocalIn_sound h heval

end ProvableZdr.Mallocng.ScratchDepth.Interior
