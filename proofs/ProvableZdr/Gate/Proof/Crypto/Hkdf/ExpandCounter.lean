import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Counter
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandBlockCount
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCounterPrepare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCounterShort
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCounterFinish

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem fillArgs : RegisterEffect.Sequence HkdfBody.table 6 0x2000f8ce GuardOp.live 0x2000f8e7 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f8d3) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x2000f8d6) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f8da) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x2000f8e1) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f8e4) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem counterHashArgs : RegisterEffect.Sequence HkdfBody.table 4 0x2000f8f2 GuardOp.live 0x2000f90a GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f8f7) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f8ff) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f907) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem incrementRow : (BlockCount.filled.rowAt 0x2000f8ea).Registered HkdfBody.table :=
  HkdfBody.registeredScalarStores008 (x := BlockCount.filled.rowAt 0x2000f8ea)
    (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 29) (by decide))

private theorem byteCall : RegisterCall.Registered 0x2000f8e7 0x2000f8ea 12 := StackRow.register rfl rfl rfl
private theorem copyCall : RegisterCall.Registered 0x2000f958 0x2000f95a 3 := StackRow.register rfl rfl rfl
private theorem hashCall : StackPush.Registered HkdfBody.table 0x2000f90a 0x200095c0 (.imm 0x2000f90f) :=
  StackPush.register rfl rfl rfl

/-- Both counter paths land at the same context clone. A 63-byte tail first consumes the new byte
in a full SHA block and returns with an empty buffer. -/
theorem counterReplay {e : Edge} {h ret state initial args entry} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (sp : stackPtr entry = stackPtr initial-384) :
    Counter.Replay (fun t => ∃ tick, Covered v tick t) entry (returnBoundary initial) := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have base : Counter.base entry = stackPtr initial-920 := by rw [Counter.base,sp,BitVec.sub_sub]; rfl
  have regs {s t j pc next fuel} (covered : Covered v j s) (ip : s.RIP = pc)
      (run : Advances (returnBoundary initial) fuel s t)
      (seq : RegisterEffect.Sequence HkdfBody.table fuel pc GuardOp.live next GuardOp.live) : Covered v (j+fuel) t :=
    ⟨covered.1.trans run,(seq.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (covered.atPC ip)).paired⟩
  constructor
  · rintro s u t ⟨j,atS⟩ ip four spS spU ipU nine
    exact ⟨_,counterPrepare v facts atS ip (spS.trans base) four (spU.trans base) ipU nine⟩
  · rintro s t tail ⟨j,atS⟩ ip spS bound ax four
    exact ⟨_,counterShort v facts atS ip (spS.trans base) bound ax four⟩
  · rintro s u t ⟨j,atS⟩ ip six spU ipU target read write copied
    exact copyStack v facts (regs atS ip six fillArgs) ipU (spU.trans base) byteCall target
      (readOff := 840) (writeOff := 585) (by rw [read,base]; bv_omega) (by rw [write,base]; bv_omega)
      (by decide) (by decide) (by decide) (by decide) copied
  · rintro s t ⟨j,atS⟩ ip spS one
    have doneStep := BlockCount.stepAt .filled 0x2000f8ea incrementRow v facts src
      (atS.atFrame ip (spS.trans base)) (fun _ => by intro impossible; cases impossible)
    exact ⟨_,atS.1.trans one,doneStep.paired⟩
  · rintro s u words bytes ⟨j,atS⟩ ip four spU ipU write read
    exact hashStack v facts (regs atS ip four counterHashArgs) ipU (spU.trans base) hashCall
      (readOff := 648) (writeOff := 584) (by rw [read,base]; bv_omega) (by rw [write,base]; bv_omega)
      (by decide) (by decide) (by decide) (by decide)
  · rintro s t ⟨j,atS⟩ ip two
    have clear : RegisterEffect.Registered HkdfBody.table 0x2000f90f 0x2000f911 (.write GuardOp.live) := by check_register_row
    have zero := (atS.atPC ip).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src clear (after := GuardOp.live) (fun _ h => h)
    have jump : GuardOp.Registered HkdfBody.table 0x2000f911 (.branch .jump 2 0x21) :=
      GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
    have join := zero.guard (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (next := 0x2000f934) jump (fun _ => rfl)
    exact ⟨_,atS.1.trans two,join.paired⟩
  · rintro s t ⟨j,atS⟩ ip spS seven
    exact ⟨_,counterFinish v facts atS ip (spS.trans base) seven⟩
  · rintro s t ⟨j,atS⟩ ip spS target read write copied
    exact copyStack v facts atS ip (spS.trans base) copyCall target (readOff := 648) (writeOff := 840)
      (by rw [read,base]; bv_omega) (by rw [write,base]; bv_omega)
      (by decide) (by decide) (by decide) (by decide) copied

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
