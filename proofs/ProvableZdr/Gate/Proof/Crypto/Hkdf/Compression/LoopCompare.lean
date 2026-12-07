import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.ReadRows
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
attribute [local instance] bodyBindings

private def endPointer : ScalarLoad := ⟨0x2000bd96,8,.sib 4 none 0 (.d32 200),64,6⟩

private def compareEffect {σ} [PhysicalMemory σ] (s : X86.State σ) : X86Proofs.Effect :=
  { rip := 0x2000bd9e, flags := some (.ofStatusFlags
      (cmpSpec s.GPR[gprIndex 6] (memLoad s.external (endPointer.addr s) 64))) }

private theorem ordinary {text} {row : LinkedRule text} (tag : ScalarStore.ordinaryTag row = true) :
    BodyTable.OrdinaryRules row := by
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

private theorem compareRow (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm)
    (image : (operation w).2.image = .hkdf) :
    ∃ row, (keyBodyTable w key).lookup 0x2000bd96 = some row ∧
      row.ramGuard = DataLoadPre endPointer.pc endPointer.addr 8 ∧
      row.guard = ForAllInputs (DataLoadPre endPointer.pc endPointer.addr 8) ∧
      row.ramEffect = compareEffect ∧ row.effect = compareEffect ∧
      BodyTable.OrdinaryRules row ∧ refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15 := by
  cases w <;> try contradiction
  all_goals
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,?_,rfl,by decide⟩
    exact ordinary rfl

/-- Compare the loop pointer to its exact stack word, restoring the flags used
by JNE after the compression body. -/
theorem loopCompare {w h e ret state initial f g n m tick r p k args live}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick r p k) (ip : k.RIP = 0x2000bd96) (rd : KeyReady live r p k)
    (read : MemReadable r (stackPtr r+200) 8) (watch : ∀ j < 8, v.watch (stackPtr r+200+BitVec.ofNat 64 j))
    (i : StepInputs) : ∃ t q u,
    KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady GuardOp.live t q u ∧ t.RIP = 0x2000bd9e := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rg,kg,raw,kern,rules,safe,len⟩ := compareRow w key image
  obtain ⟨rp,sp,kp,shadow⟩ := operandGuards key v fp src here endPointer ip read watch i
  have project {a} (cpu : Ascon.AtCPU v.watch a k)
      (watched : ∀ j < 8, v.watch (endPointer.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    have addr : endPointer.addr (attemptState k i.bits) = endPointer.addr a := endPointer.addr_eq cpu.regs.symm
    have same : compareEffect a = compareEffect (attemptState k i.bits) := by
      simp only [compareEffect,addr,regs,cpu.bytes.load (endPointer.addr a) 64 watched]
    rw [← same]
    refine ⟨rfl,rfl,?_⟩
    intro f _
    cases f <;> exact ⟨_,rfl,rfl⟩
  have empty : (row.ramEffect r).writes = [] := raw ▸ rfl
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow key v dep ep call machine valid fp src (ip ▸ found)
    rules safe len rd.ram rd.shadow rd.kernel i (rg ▸ rp) (rg ▸ sp) (kg ▸ kp)
    (project cur.fullCPU watch) (project cur.smallCPU shadow)
    (fun wr mem => (List.not_mem_nil (empty ▸ mem)).elim)
    (fun wr mem => (List.not_mem_nil (empty ▸ mem)).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    big.ramHeld.rip.trans (by rw [raw]; rfl)⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
