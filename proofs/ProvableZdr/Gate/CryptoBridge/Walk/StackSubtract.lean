import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyRestores

namespace ProvableZdr.Gate.CryptoBridge.StackSubtract
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude
attribute [local instance] bodyBindings

private abbrev mode := AddrMode.sib 4 none 0 .none
private abbrev address {σ} [PhysicalMemory σ] (pc : BitVec 64) (s : X86.State σ) := mode.addr s (pc+4)
private theorem address_eq {σ} [PhysicalMemory σ] (pc : BitVec 64) (s : X86.State σ) : address pc s = stackPtr s := by
  exact BitVec.add_zero _

abbrev Registered {text} (table : BodyTable text) (pc : BitVec 64) (dst : BitVec 5) :=
  StackRow.Matched table pc (DataLoadPre pc (address pc) 8) (ForAllInputs (DataLoadPre pc (address pc) 8))
    (subR64M64Effect pc dst mode) (subR64M64Effect pc dst mode)

private def wordEffect (pc : BitVec 64) (dst : BitVec 5) (a b : BitVec 64) : Effect :=
  { rip := pc+4, writes := [⟨(Operand.reg dst : Operand 64),a-b⟩], flags := some (.ofStatusFlags (subSpec a b).2) }

private theorem evaluated {σ} [PhysicalMemory σ] (pc : BitVec 64) (dst : BitVec 5) (s : X86.State σ) :
    subR64M64Effect pc dst mode s =
      wordEffect pc dst ((Operand.reg dst : Operand 64).read s) (memLoad s.external (stackPtr s) 64) := by
  change wordEffect pc dst _ (memLoad s.external (address pc s) 64) = _
  rw [address_eq]

/-- SUB r64,[RSP] reads the same watched word on each machine and writes
the destination register and the subtraction flags. -/
theorem atDepth {w h e ret state initial f g n m tick live depth pc dst} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live pc depth)
    (registered : Registered (keyBodyTable w key) pc dst) (other : dst ≠ 4) (fits : depth ≤ w.stackBudget) :
    StackPush.Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) live (pc+4) depth := by
  obtain ⟨row,lookup,rules,rg,kg,re,ke,free,len⟩ := registered.row
  apply RegisterEffect.AtPC.withStack src base _ ⟨row,lookup,?_⟩
  · have atStart : RegisterEffect.AtPC (keyBodyTable w key) _ _ _ _ _ _ tick pc live :=
      ⟨base.paired,fun here => (base.position here).1⟩
    apply atStart.advance src
    intro r p k here i
    obtain ⟨rip,sp⟩ := base.position here
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have rd := base.paired.2 here
    have pos : k.RIP = pc := cur.fullCPU.rip.symm.trans rip
    obtain ⟨read,watch⟩ := HkdfRows.keyStackWord key v dep ep call valid fp src here sp fits
    obtain ⟨sub,low,access,bigWord,subWord⟩ := StackRow.readWord fp here cur.fullCPU cur.smallCPU read watch
    have kernelSP : stackPtr k = stackPtr r := congrArg (fun regs => regs[gprIndex 4]) cur.fullCPU.regs.symm
    have shadowSP : stackPtr p = stackPtr r := congrArg (fun regs => regs[gprIndex 4]) (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
    have process : row.guard (attemptState k i.bits) := by
      rw [kg]
      intro tid pf
      letI := Platform.Profile.bindings tid
      letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
      letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
      letI := memoryModel tid pf
      letI := dataModel tid pf
      have slot : address pc (attemptState k i.bits) = stackPtr r := (address_eq pc _).trans kernelSP
      exact ⟨pos,slot ▸ low,slot ▸ access⟩
    have agree {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (stack : stackPtr a = stackPtr r)
        (word : memLoad a.external (stackPtr r) 64 = memLoad k.external (stackPtr r) 64) :
        row.ramEffect a = row.effect (attemptState k i.bits) := by
      rw [re,ke,evaluated,evaluated,stack,word]
      have reg : (Operand.reg dst : Operand 64).read a = (Operand.reg dst : Operand 64).read (attemptState k i.bits) := by
        change a.GPR[gprIndex dst] = k.GPR[gprIndex dst]
        rw [cpu.regs]
        rfl
      rw [reg, show stackPtr (attemptState k i.bits) = stackPtr r from kernelSP]
    have flags (a : RamState) : RegisterEffect.FlagResult.checked (.write (fun _ => True)) (row.ramEffect a) := by
      rw [re,evaluated]
      refine ⟨_,rfl,?_⟩
      intro flag _
      cases flag <;> rfl
    have full (a : RamState) : (row.ramEffect a).writes.all RegisterEffect.fullRegister = true := by rw [re,evaluated]; rfl
    obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v dep ep call machine valid fp src
      (pos ▸ lookup) rules free len rd.ram rd.shadow rd.kernel i
      (rg ▸ ⟨rip,address_eq pc r ▸ read.low,address_eq pc r ▸ read.mem⟩)
      (rg ▸ ⟨cur.smallCPU.rip.trans pos,((address_eq pc p).trans shadowSP) ▸ sub.low,
        ((address_eq pc p).trans shadowSP) ▸ sub.mem⟩) process
      (RegisterEffect.project rd.flags i (agree cur.fullCPU rfl bigWord) (flags r) (fun _ _ => trivial))
      (RegisterEffect.project rd.shadowFlags i (agree cur.smallCPU shadowSP subWord) (flags p) (fun _ _ => trivial))
      (fun wr mem => (RegisterEffect.writesOfRegisters (full r) wr mem).1)
      (fun wr mem a hit => ((RegisterEffect.writesOfRegisters (full r) wr mem).2 a hit).elim)
    exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
      left.ramHeld.rip.trans (by rw [re,evaluated]; rfl)⟩
  · intro s
    rw [ke,subR64M64Effect_components]
    simp
    exact Ne.symm other

end ProvableZdr.Gate.CryptoBridge.StackSubtract
