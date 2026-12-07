import ProvableZdr.Mallocng.ScratchDepth.Interior.Block
import ProvableZdr.Mallocng.ScratchDepth.Interior.Transfer
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadRspNeutral

/-! Frame-pointer epilogue block rule (`EpilogueFpStep`, `EpilogueFpBlock`).

    For a function whose epilogue restores RSP from RBP (`lea -fpDelta(%rbp), %rsp`,
    such as `printf_core` block `b567` with `lea -0x28(%rbp), %rsp`), RSP is dead
    at entry (`index = 0`) and becomes live again immediately after instruction 0.
    Given the caller-supplied invariant `rbp s = base - fpOff` at `index = 0`,
    `EpilogueFpStep.run` establishes `AtDepth base (fpOff + fpDelta) s'` at
    `index = 1`, transitioning directly into an ordinary live-RSP `Active` state
    for the rest of the epilogue (pops + `ret`).
-/

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Physical RBP register extracted from `KernelState`, matching `Interior.rsp`. -/
abbrev rbp (s : KernelState) : BitVec 64 :=
  (LinuxUser.Machine.ThreadContext.capture s).get .rbp

/-- Instruction 0 of a frame-pointer epilogue (`lea -fpDelta(%rbp), %rsp`):
    reads RBP from `bpSlot` in `src` and writes `rbp - fpDelta` to `spSlot`
    as RSP in `dst`. -/
def EpilogueFpStep {n m : Nat} (src dst : RegMap) (ops : Ops (OpOn KernelData) n m)
    (fpDelta : Nat) : Prop :=
  ∃ bpSlot spSlot,
    (5, bpSlot) ∈ src ∧
    (4, spSlot) ∈ dst ∧
    ∀ {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData},
      ops.eval (dialect cm) v k = some (w, u) →
      ∀ (hbp : bpSlot < n) (hsp : spSlot < m),
        w[spSlot].get 64 = v[bpSlot].get 64 - BitVec.ofNat 64 fpDelta

/-- Execute instruction 0 of a frame-pointer epilogue: given the caller-supplied
    invariant `rbp s = base - fpOff`, physical `rsp s'` lands at depth
    `fpOff + fpDelta` below `base`. -/
theorem EpilogueFpStep.run {n m map pc bytes fpOff fpDelta}
    {ops : Ops (OpOn KernelData) n m} {tail : InstrsOn KernelData Target Target.sig m}
    {cm blockCode v w k u s s' base input}
    (ep : EpilogueFpStep map tail.map ops fpDelta)
    (rbpEq : rbp s = base - BitVec.ofNat 64 fpOff)
    (native : InstrStepOn engineMachine cm blockCode map pc bytes ops tail.map tail.address)
    (ready : InstrStart engineMachine cm blockCode map pc (bytes ++ tail.code) v k s)
    (ran : ops.eval (dialect cm) v k = some (w, u))
    (go : Engine.step Machine.Profile.platform s (.run input) = .next s' [])
    (room : fpOff + fpDelta ≤ base.toNat) :
    InstrStart engineMachine cm blockCode tail.map tail.address tail.code w u s' ∧
    AtDepth base (fpOff + fpDelta) s' := by
  obtain ⟨bpSlot, spSlot, bpLive, spLive, update⟩ := ep
  obtain ⟨actual, hstep, _, _, afterStep⟩ := native.run tail.code v k s ready w u ran input
  rw [go] at hstep
  cases hstep
  obtain ⟨hbp, eqBp⟩ := ready.related 5 bpSlot bpLive
  obtain ⟨hsp, eqSp⟩ := afterStep.related 4 spSlot spLive
  have hupd := update ran hbp hsp
  have hbpVal : v[bpSlot].get 64 = rbp s := by
    rw [eqBp]; rfl
  have hspVal : w[spSlot].get 64 = rsp s' := by
    rw [eqSp]; rfl
  refine ⟨afterStep, ?_, room⟩
  rw [← hspVal, hupd, hbpVal, rbpEq, BitVec.ofNat_add, BitVec.sub_sub]

/-- Block-level certificate for a frame-pointer epilogue block:
    at `index = 0`, RSP is dead in `map` while `depthAt fn b ≤ maxDepth` bounds
    the incoming RSP; instruction 0 restores `rsp := rbp - fpDelta`, and the
    tail (`index ≥ 1`) satisfies standard live-RSP `Depths`, `within`,
    `Terminal`, and `DeadJumpOk` starting at `fpOff + fpDelta`. -/
inductive EpilogueFpBlock (maxDepth : Nat) (depthAt : Sym → Nat → Nat) (member : Sym → Prop)
    (isDeadTarget : Nat → Prop) (fn : Sym) (b : Nat) (cm : CodeMap) (fpOff fpDelta : Nat) :
    InstrsOn KernelData Target Target.sig Reg.count → Prop where
  | mk {m map pc bytes} {ops : Ops (OpOn KernelData) Reg.count m}
      {tail : InstrsOn KernelData Target Target.sig m} {ds : List Nat}
      (entryWithin : depthAt fn b ≤ maxDepth)
      (restore : EpilogueFpStep map tail.map ops fpDelta)
      (tailDepths : Depths tail ds)
      (tailBegin : ds.headD 0 = fpOff + fpDelta)
      (tailWithin : ∀ d ∈ ds, d ≤ maxDepth)
      (tailTerminal : Terminal depthAt member fn cm (ds.getLastD 0) tail)
      (tailDeadJump : DeadJumpOk isDeadTarget cm tail) :
      EpilogueFpBlock maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta
        (.cons map pc bytes ops tail)

theorem EpilogueFpBlock.entry_le_max {maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta is}
    (h : EpilogueFpBlock maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta is) :
    depthAt fn b ≤ maxDepth := by
  cases h with
  | mk entryWithin _ _ _ _ _ _ => exact entryWithin

theorem EpilogueFpBlock.mono {max₁ max₂ : Nat} {depthAt₁ depthAt₂ : Sym → Nat → Nat}
    {m₁ m₂ : Sym → Prop} {isDeadTarget : Nat → Prop} {fn : Sym} {b : Nat} {cm : CodeMap}
    {fpOff fpDelta : Nat} {is : InstrsOn KernelData Target Target.sig Reg.count}
    (hmax : max₁ ≤ max₂) (hd : ∀ k, depthAt₁ fn k = depthAt₂ fn k) (hm : ∀ g, m₁ g → m₂ g)
    (h : EpilogueFpBlock max₁ depthAt₁ m₁ isDeadTarget fn b cm fpOff fpDelta is) :
    EpilogueFpBlock max₂ depthAt₂ m₂ isDeadTarget fn b cm fpOff fpDelta is := by
  cases h with
  | mk entryWithin restore tailDepths tailBegin tailWithin tailTerminal tailDeadJump =>
    exact .mk (hd b ▸ Nat.le_trans entryWithin hmax) restore tailDepths tailBegin
      (fun d hd' => Nat.le_trans (tailWithin d hd') hmax)
      (Terminal.mono hd hm tailTerminal) tailDeadJump

end ProvableZdr.Mallocng.ScratchDepth.Interior
