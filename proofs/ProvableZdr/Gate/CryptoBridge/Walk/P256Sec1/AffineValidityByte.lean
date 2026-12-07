import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev validityByte : ScalarLoad := ⟨0x110bf0,4,.sib 4 none 0 (.d8 12),8,0⟩

private abbrev validityRow {text} (tbl : BodyTable text) : Prop :=
  StackRow.Matched tbl 0x110bf0 (DataLoadPre 0x110bf0 validityByte.addr 1)
    (ForAllInputs (DataLoadPre 0x110bf0 validityByte.addr 1))
    (andR8M8Effect 0x110bf0 4 0 (.sib 4 none 0 (.d8 12)))
    (andR8M8Effect 0x110bf0 4 0 (.sib 4 none 0 (.d8 12)))

/-- Combine AL with the canonical-Y byte saved at entry RSP minus 748. -/
theorem affineValidityByte {h e ret state initial f g n m first j s live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (pre : CalleePre s (returnBoundary initial) 0x1100d0 65 80 3360)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (start : StackAt (w := w) (key := key) v s j 0x110bf0 live 760) :
    BodyAt w key v (j+1) 0x110bf4 (fun _ => False) := by
  have checked : validityRow table := StackRow.register rfl rfl rfl
  obtain ⟨row,found,ordinary,rg,kg,re,ke,free,len⟩ := (forWrapper image validityRow checked).row
  apply start.atPC.advance src
  intro r p k here i
  have ip := start.atPC.rip here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := start.atPC.paired.2 here
  have pc : k.RIP = 0x110bf0 := cur.fullCPU.rip.symm.trans ip
  have addr : validityByte.addr r = stackPtr s - 748 :=
    ScalarFrame.scalar_stack_address (offset := 12) (start.position here) (by decide) (by decide)
  have data : MemReadable r (validityByte.addr r) 1 ∧ ∀ n < 1, v.watch (validityByte.addr r+BitVec.ofNat 64 n) := by
    rw [addr]
    exact calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here entered past pre.stack inside
      (by decide : 748 ≤ 3360) (by decide)
  obtain ⟨readable,watched⟩ := data
  have addrP := validityByte.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have addrK : validityByte.addr (attemptState k i.bits) = validityByte.addr r := validityByte.addr_eq cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp readable
  have lo : (validityByte.addr r).toNat + 1 ≤ 2^47 := Nat.le_trans readable.low (by decide)
  have access := AesGcm.read_of_watch cur.fullCPU.bytes _ _ lo watched
  have kernel : row.guard (attemptState k i.bits) := by
    rw [kg]
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    exact ⟨pc,addrK ▸ lo,addrK ▸ access⟩
  have project {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (flags : SameFlags live a k)
      (watch : ∀ j < 1, v.watch (validityByte.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects (fun _ => False) a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    apply RegisterEffect.project (action := .write (fun _ => False)) flags i
    · rw [re,ke]
      have mem := cpu.bytes.load (validityByte.addr a) 8 watch
      have addr : validityByte.addr (attemptState k i.bits) = validityByte.addr a := validityByte.addr_eq cpu.regs.symm
      let result (s : RamState) := ((Operand.reg 0 : Operand 8).read s) &&& memLoad s.external (validityByte.addr s) 8
      let mk (old : BitVec 64) (value : BitVec 8) : Effect :=
        { rip := 0x110bf4, writes := [⟨(Operand.reg 0 : Operand 64),mergeGPR 8 value old⟩], flags := some (andFlags value) }
      have g64 := ScalarStore.source_eq (bits := 64) (.reg 0) (s := attemptState k i.bits) cpu.regs
      have g8 := ScalarStore.source_eq (bits := 8) (.reg 0) (s := attemptState k i.bits) cpu.regs
      change mk ((Operand.reg 0 : Operand 64).read a) (result a) =
        mk ((Operand.reg 0 : Operand 64).read (attemptState k i.bits))
          (((Operand.reg 0 : Operand 8).read (attemptState k i.bits)) &&& memLoad k.external (validityByte.addr (attemptState k i.bits)) 8)
      change (Operand.reg 0 : Operand 64).read a = (Operand.reg 0 : Operand 64).read (attemptState k i.bits) at g64
      change (Operand.reg 0 : Operand 8).read a = (Operand.reg 0 : Operand 8).read (attemptState k i.bits) at g8
      simp only [result,addr,g8,g64,mem]
    · rw [re]
      exact ⟨_,rfl,fun _ h => h.elim⟩
    · exact fun _ h => h.elim
  have full := RegisterEffect.writesOfRegisters (e := row.ramEffect r) (by rw [re]; rfl)
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src
    (by rw [pc]; exact found) ordinary free len rd.ram rd.shadow rd.kernel i
    (rg ▸ ⟨ip,readable.low,readable.mem⟩)
    (rg ▸ ⟨cur.smallCPU.rip.trans pc,addrP ▸ sub.low,addrP ▸ sub.mem⟩) kernel
    (project cur.fullCPU rd.flags watched) (project cur.smallCPU rd.shadowFlags (addrP ▸ watched))
    (fun wr present => (full wr present).1) (fun wr present a hit => ((full wr present).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (by rw [re]; rfl)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
