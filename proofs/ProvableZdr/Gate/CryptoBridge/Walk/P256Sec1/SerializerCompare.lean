import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev compressionWord : ScalarLoad := ⟨0x11100b,5,.sib 4 none 0 (.d8 12),32,0⟩

private abbrev compressionRow {text} (tbl : BodyTable text) : Prop :=
  StackRow.Matched tbl 0x11100b (DataLoadPre 0x11100b compressionWord.addr 4)
    (ForAllInputs (DataLoadPre 0x11100b compressionWord.addr 4))
    (cmpMImm8Effect 0x11100b 5 32 (.sib 4 none 0 (.d8 12)) 0)
    (cmpMImm8Effect 0x11100b 5 32 (.sib 4 none 0 (.d8 12)) 0)

/-- Compare the saved compression argument against zero on both RAM views. -/
theorem serializerCompare {h e ret state initial f g n m first j s live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (pre : CalleePre s (returnBoundary initial) 0x110d70 72 65 328)
    (inside : ∀ a, (Stack.region s 328).Contains a → outerFrame w e a)
    (start : StackAt (w := w) (key := key) v s j 0x11100b live 312) :
    BodyAt w key v (j+1) 0x111010 GuardOp.live := by
  have checked : compressionRow table := StackRow.register rfl rfl rfl
  obtain ⟨row,found,ordinary,rg,kg,re,ke,free,len⟩ := (forWrapper image compressionRow checked).row
  apply start.atPC.advance src
  intro r p k here i
  have ip := start.atPC.rip here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := start.atPC.paired.2 here
  have pc : k.RIP = 0x11100b := cur.fullCPU.rip.symm.trans ip
  have addr : compressionWord.addr r = stackPtr s - 300 :=
    ScalarFrame.scalar_stack_address (offset := 12) (start.position here) (by decide) (by decide)
  have data : MemReadable r (compressionWord.addr r) 4 ∧ ∀ n < 4, v.watch (compressionWord.addr r+BitVec.ofNat 64 n) := by
    rw [addr]
    exact calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here entered past pre.stack inside
      (by decide : 300 ≤ 328) (by decide)
  obtain ⟨readable,watched⟩ := data
  have addrP := compressionWord.addr_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have addrK : compressionWord.addr (attemptState k i.bits) = compressionWord.addr r := compressionWord.addr_eq cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp readable
  have lo : (compressionWord.addr r).toNat + 4 ≤ 2^47 := Nat.le_trans readable.low (by decide)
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
      (watch : ∀ j < 4, v.watch (compressionWord.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    apply RegisterEffect.project (action := .write (fun _ => True)) flags i
    · rw [re,ke]
      have mem := cpu.bytes.load (compressionWord.addr a) 32 watch
      have addr : compressionWord.addr (attemptState k i.bits) = compressionWord.addr a := compressionWord.addr_eq cpu.regs.symm
      unfold X86Proofs.cmpMImm8Effect
      change ({ rip := _, flags := some (.ofStatusFlags (cmpSpec (memLoad a.external (compressionWord.addr a) 32) 0)) } : Effect) =
        { rip := _, flags := some (.ofStatusFlags (cmpSpec (memLoad k.external (compressionWord.addr (attemptState k i.bits)) 32) 0)) }
      rw [addr,mem]
    · rw [re]
      exact ⟨_,rfl,fun f _ => by cases f <;> rfl⟩
    · exact fun _ _ => trivial
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src
    (by rw [pc]; exact found) ordinary free len rd.ram rd.shadow rd.kernel i
    (rg ▸ ⟨ip,readable.low,readable.mem⟩)
    (rg ▸ ⟨cur.smallCPU.rip.trans pc,addrP ▸ sub.low,addrP ▸ sub.mem⟩) kernel
    (project cur.fullCPU rd.flags watched) (project cur.smallCPU rd.shadowFlags (addrP ▸ watched))
    (by rw [re]; simp [X86Proofs.cmpMImm8Effect]) (by rw [re]; simp [X86Proofs.cmpMImm8Effect])
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (by rw [re]; rfl)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
