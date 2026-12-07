import ProvableZdr.Gate.Proof.Crypto.Hkdf.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.RawReach

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows

open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude Hkdf.Proofs.Common.ExtractCaller
attribute [local instance] bodyBindings

private def spillSource : Nat → BitVec 5
  | 0 => 9 | 1 => 2 | 2 => 6 | _ => 7

private def spillEffect {σ} [PhysicalMemory σ] (site : _root_.Crypto.StoreOrigin) : X86.State σ → X86Proofs.Effect :=
  movM64R64Effect site.pc (spillSource site.tick) (.sib 4 none 0 (.d8 (site.displacement.setWidth 8)))

private theorem checkedSpill {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills) :
    (HkdfBody.table.lookup site.pc.toNat).map (fun row => (row.ramEffect, row.effect)) =
      some (spillEffect (σ := Ram) site, spillEffect (σ := KernelData) site) := by
  simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

private theorem spillComponents {σ} [PhysicalMemory σ] (s : X86.State σ) {site : _root_.Crypto.StoreOrigin}
    (member : site ∈ Spill.standardSpills) :
    ((spillEffect site s).writes.map Write.component) =
      [.mem (s.regValue site.base + site.displacement) site.width] := by
  simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp [spillEffect, movM64R64Effect, storeEffect, storeAddrAt, AddrMode.addr, AddrMode.reg64,
      Operand.read_reg64, Disp.value, State.regValue, Write.component_mem] <;> rfl

/-- At a reached extract spill, the full RAM, restricted RAM and Linux decoders
all name the same eight-byte slot relative to the wrapper's entry RSP. -/
theorem extractSpillComponents {r p k a b watch inside f g n m small entry}
    {args : ExtractArgs} (machine : MachineReady r) (valid : extractOp.valid r args)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills)
    (reach : KeyReach HkdfBody.table inside (returnBoundary r) watch r small entry (7 + site.tick) a p k)
    (cur : KeyCursor b watch f g n m a p k) (i : StepInputs) :
    ∃ row, HkdfBody.table.lookup k.RIP.toNat = some row ∧
      let cells := [Component.mem (stackPtr r - 520 + site.displacement) site.width]
      (row.ramEffect a).writes.map Write.component = cells ∧
      (row.ramEffect p).writes.map Write.component = cells ∧
      (HkdfBody.table.evaluatedWrites k i).map Write.component = cells := by
  obtain ⟨pc, base⟩ := (extractSpillPrefix machine valid member).atState reach.rawAdvances.1
  have ip : k.RIP = site.pc := cur.fullCPU.rip.symm.trans pc
  have regK : k.regValue site.base = stackPtr r - 520 :=
    (congrArg (fun regs => regs[site.base.fin.val]) cur.fullCPU.regs.symm).trans base
  have regP : p.regValue site.base = stackPtr r - 520 :=
    (congrArg (fun regs => regs[site.base.fin.val]) cur.smallCPU.regs).trans regK
  have link := checkedSpill member
  cases found : HkdfBody.table.lookup site.pc.toNat with
  | none => simp [found] at link
  | some row =>
    simp only [found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at link
    have atK : HkdfBody.table.lookup k.RIP.toNat = some row := ip ▸ found
    refine ⟨row, atK, ?_, ?_, ?_⟩
    · rw [link.1, spillComponents a member, base]
    · rw [link.1, spillComponents p member, regP]
    · simp only [BodyTable.evaluatedWrites, BodyTable.writes_of_lookup atK, Option.getD_some,
        link.2, spillComponents (attemptState k i.bits) member]
      change [_] = [Component.mem (stackPtr r - 520 + site.displacement) site.width]
      rw [show (attemptState k i.bits).regValue site.base = stackPtr r - 520 from regK]

/-- Every byte in the evaluated spill is below the return slot and inside the
1792-byte extract stack budget. -/
theorem extractSpillEntryBound {r p k a watch inside f g n m small} {e : Spec.Gate.Edge}
    {args : ExtractArgs} (v : EntryView e.after r)
    (machine : MachineReady r) (valid : extractOp.valid r args)
    {site : _root_.Crypto.StoreOrigin} (member : site ∈ Spill.standardSpills)
    (reach : KeyReach HkdfBody.table inside (returnBoundary r) watch r small e.after (7 + site.tick) a p k)
    (cur : KeyCursor (returnBoundary r) watch f g n m a p k) (i : StepInputs) :
    ∀ wr ∈ HkdfBody.table.evaluatedWrites k i, ∀ addr, wr.component.Covers addr →
      Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
        (stackPtr e.after).toNat addr.toNat := by
  obtain ⟨_, _, _, _, components⟩ := extractSpillComponents machine valid member reach cur i
  intro wr written addr covered
  have comp : wr.component ∈ (HkdfBody.table.evaluatedWrites k i).map Write.component :=
    List.mem_map.mpr ⟨wr, written, rfl⟩
  rw [components, List.mem_singleton] at comp
  rw [comp] at covered
  obtain ⟨j, hj, rfl⟩ := covered
  obtain ⟨_, pre⟩ := valid
  have room := Hkdf.Proofs.Common.CallFrame.stack_bounds pre.stack
  change 1792 ≤ (stackPtr r).toNat ∧ (stackPtr r).toNat + 8 < 2^32 at room
  have widths : site.displacement.toNat + site.width ≤ 520 := by
    simp only [Spill.standardSpills, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  have sp : stackPtr r = stackPtr e.after := v.registers .rsp
  apply Or.inr ∘ Or.inl
  change (stackPtr e.after).toNat - 1792 ≤ _ ∧ _ < (stackPtr e.after).toNat
  rw [← sp]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.reduceToNat]
  omega

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
