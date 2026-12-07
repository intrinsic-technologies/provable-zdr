import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers

/-! A measured crypto CALL site as data, and the generic descriptor-word lemma.

A `CallSite` packages a protected dispatcher block ending at a CALL, its instruction list (also
as `Nat`, for cheap kernel checks), the `(pc, offset, width)` of its fixed-RSP stores, and one
frame: every instruction of the block keeps every dispatcher-local window its store (if any)
does not reach. `CallSite.word` turns one 64-bit store of the block into the eight bytes at the
CALL, given what that store writes. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure CallSite where
  path : InstructionPath
  pcs : List (BitVec 64)
  nats : List Nat
  pcNats : pcs.map BitVec.toNat = nats
  steps : path.steps = pcs.length
  measured : (List.range pcs.length).map path.pc = pcs
  call : BitVec 64
  last : path.pc pcs.length = call
  away : ∀ j < path.steps, path.pc (j+1) ≠ 0x400000
  specs : List (Nat × Nat × Nat)
  keeps : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP ∈ pcs → ∀ {lo len : Nat},
    (∀ spec ∈ specs, spec.1 = s.RIP.toNat → spec.2.1 + spec.2.2 ≤ lo ∨ lo + len ≤ spec.2.1) →
    KernelTables s u ∧ ∀ j < len,
      Control.gateByte u (0x4479d0 + lo + j) = Control.gateByte s (0x4479d0 + lo + j)

theorem CallSite.word_on (site : CallSite) {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = site.call) (incoming : ¬ ExceptionalIncoming h site.path)
    {A : List (BitVec 64)} {q : BitVec 64} {k : Nat} (measured : site.pcs = A ++ q :: site.pcs.drop k)
    (outside : ¬ ChildWindow q.toNat) (off : Nat) (value : KernelState → BitVec 64)
    (later : ∀ n ∈ site.nats.drop k, ∀ spec ∈ site.specs, spec.1 = n →
      spec.2.1 + spec.2.2 ≤ off ∨ off + 8 ≤ spec.2.1)
    (bss : 0x408000 ≤ 0x4479d0 + off ∧ 0x4479d0 + off + 8 ≤ 0x554728)
    (writes : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = q →
      Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0 + off)) 64 = value s) :
    ∃ front x back, h = front ++ x :: back ∧ parentInstruction x = some q ∧
      ∀ j < 8, Control.gateByte s (0x4479d0 + off + j) = some (storedByte (value x.before) j) := by
  let f : KernelState → Nat → Option UInt8 := fun t j => if j < 8 then Control.gateByte t (0x4479d0 + off + j) else none
  obtain ⟨front,x,back,i,hist,hist',split,ran,_,mx,selx,ip,step,mx',carry⟩ :=
    block_after_on inv active incoming site.away (Nat.le_of_eq site.steps.symm) (by rw [pc, site.last])
      (site.measured.trans measured) outside f
      (fun m sel run here => by
        have inBlock := List.mem_of_mem_drop here
        have natSite := List.mem_map_of_mem (f := BitVec.toNat) here
        rw [List.map_drop, site.pcNats] at natSite
        obtain ⟨tables,kept⟩ := site.keeps m sel run inBlock (lo := off) (len := 8)
          (fun spec member eq => later _ natSite spec member eq)
        exact ⟨tables, funext fun j => by
          simp only [f]; split
          · exact kept j (by assumption)
          · rfl⟩)
      (fun same => funext fun j => by simp only [f, byte_view same])
  obtain ⟨tables,word⟩ := writes mx selx ip step
  obtain ⟨selx',kept⟩ := carry tables
  refine ⟨front,x,back,split,ran,fun j hj => ?_⟩
  have atEnd := congrFun kept j
  simp only [f, hj, ↓reduceIte] at atEnd
  rw [atEnd]
  exact stored_word_bytes mx' selx' (0x4479d0 + off) (value x.before) word bss.1 bss.2 j hj

theorem CallSite.register_on (site : CallSite) {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (incoming : ¬ ExceptionalIncoming h site.path)
    {k : Nat} (bound : k ≤ site.pcs.length) (pos : s.RIP = site.path.pc k)
    {A B : List (BitVec 64)} {q : BitVec 64} (measured : site.pcs.take k = A ++ q :: B)
    (outside : ¬ ChildWindow q.toNat) (r : Syntax.Reg)
    (keep : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP ∈ B → KernelTables s u ∧ u.regValue r = s.regValue r)
    {value : KernelState → BitVec 64}
    (sets : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = q →
      Engine.step P s (.run i) = .next u es → KernelTables s u ∧ u.regValue r = value s) :
    ∃ front x back, h = front ++ x :: back ∧ parentInstruction x = some q ∧
      s.regValue r = value x.before := by
  have prefixMeasured : (List.range k).map site.path.pc = A ++ q :: B := by
    rw [← measured, ← site.measured, ← List.map_take, List.take_range, Nat.min_eq_left bound]
  obtain ⟨front,x,back,i,hist,hist',split,ran,_,mx,selx,ip,step,_,carry⟩ :=
    block_after_on inv active incoming site.away (by rw [site.steps]; exact bound) pos prefixMeasured outside
      (fun t => t.regValue r) keep (fun same => register_view same _)
  obtain ⟨tables,set⟩ := sets mx selx ip step
  exact ⟨front,x,back,split,ran,(carry tables).2.trans set⟩

end ProvableZdr.Gate.Proof.Receive
