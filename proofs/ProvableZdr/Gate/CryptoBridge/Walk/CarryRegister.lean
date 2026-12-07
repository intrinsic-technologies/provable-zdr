import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

private abbrev inside (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Evaluate a register instruction whose only input status bit is CF. This
covers both release encodings of SETB and either source form of ADC. -/
theorem carryStep {w : Wrapper} {args : (operation w).1} {h e ret state initial f g n m tick pc next before after}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc before)
    (effect : Bool → RamState → Effect) (action : FlagResult)
    (row : StackRow.Matched (keyBodyTable w key) pc (fun r => r.RIP = pc) (fun k => k.RIP = pc)
      (fun r => effect (StatusFlags.ofRFLAGS r.RFLAGS).CF (registers r))
      (fun k => effect (StatusFlags.ofRFLAGS k.RFLAGS).CF (registers k)))
    (reads : before .CF) (supplies : action.supplies before after)
    (rip : ∀ bit s, (effect bit s).rip = next) (flags : ∀ bit s, action.checked (effect bit s))
    (full : ∀ bit s, (effect bit s).writes.all fullRegister = true) :
    AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) next after := by
  obtain ⟨row, found, rules, rg, kg, re, ke, free, len⟩ := row.row
  apply base.advance src
  intro r p k here i
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have ready := base.paired.2 here
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have same {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (live : SameFlags before a k) :
      row.ramEffect a = row.effect (attemptState k i.bits) := by
    have cf : (StatusFlags.ofRFLAGS a.RFLAGS).CF = (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS).CF :=
      live .CF reads
    have regs : registers a = registers (attemptState k i.bits) := by
      simp only [registers, show a.GPR = (attemptState k i.bits).GPR from cpu.regs]
    rw [re, ke]
    exact congr (congrArg effect cf) regs
  have determined (a : RamState) : action.checked (row.ramEffect a) := by rw [re]; exact flags _ _
  have ws := writesOfRegisters (e := row.ramEffect r) (by rw [re]; exact full _ _)
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free len ready.ram ready.shadow ready.kernel i (rg ▸ base.rip here) (rg ▸ cur.smallCPU.rip.trans ip) (kg ▸ ip)
    (project ready.flags i (same cur.fullCPU ready.flags) (determined r) supplies)
    (project ready.shadowFlags i (same cur.smallCPU ready.shadowFlags) (determined p) supplies)
    (fun wr hw => (ws wr hw).1) (fun wr hw addr ha => ((ws wr hw).2 addr ha).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (by rw [re]; exact rip _ _)⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
