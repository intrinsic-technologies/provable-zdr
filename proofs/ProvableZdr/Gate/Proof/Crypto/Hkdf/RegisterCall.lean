import ProvableZdr.Gate.CryptoBridge.Walk.IndirectCall
import ProvableZdr.Gate.Proof.Crypto.Hkdf.InvocationRows

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.RegisterCall
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev target {σ} [PhysicalMemory σ] (reg : BitVec 5) (s : X86.State σ) :=
  (Operand.reg reg : Operand 64).read s

abbrev Registered (pc back : BitVec 64) (reg : BitVec 5) := StackRow.Matched HkdfBody.table pc
  (DataCallPre pc (target reg)) (ForAllInputs (DataCallPre pc (target reg)))
  (callEffect (target reg) back) (callEffect (target reg) back)

private theorem resolved {σ} [PhysicalMemory σ] {reg back dest} {s : X86.State σ} (eq : target reg s = dest) :
    callEffect (target reg) back s = StackPush.effect dest (.imm back) s := by
  simp only [callEffect,StackPush.effect,pushEffect,eq]
  rfl

/-- The reached target is the same on full RAM, restricted RAM and PID 1. The call pushes its measured continuation. -/
theorem reached {h e ret state initial f g n m tick r p k live pc back reg dest} {args : ExpandArgs}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k)
    (row : Registered pc back reg) (ip : k.RIP = pc) (ready : KeyReady live r p k)
    (toReg : (Operand.reg reg : Operand 64).read r = dest) (low : dest.toNat < 2^32)
    (write : DataWritable r (pushAddr r) 8) (slot : ∀ a, (Component.mem (pushAddr r) 8).Covers a → callFrame .expand e a.toNat)
    (i : StepInputs) : ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch (callFrame .expand e) r p k i t q u ∧
      KeyReady live t q u ∧ (StackPush.effect dest (.imm back) r).Holds r t ∧
      (StackPush.effect dest (.imm back) p).Holds p q ∧ (StackPush.effect dest (.imm back) (attemptState k i.bits)).Holds k u := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rules,rg,kg,re,ke,free,len⟩ := row.row
  have small := ((here.rawPermissions facts.footprint (pushAddr r) 8).2).mp write
  have addr : pushAddr p = pushAddr r := StackPush.push_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have all := StackPush.actualWrites (target := dest) (value := .imm back) r slot
  have resident := (here.space src) ▸ keyResidentAtEntry .expand v facts.reached facts.endpoint facts.call facts.footprint
  have push := StackPush.writeGuard ip write resident all i (StackPush.push_eq cur.fullCPU.regs.symm)
  have subTarget : target reg p = dest := (ScalarStore.source_eq (bits := 64) (.reg reg)
    (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)).trans toReg
  have procTarget : target reg (attemptState k i.bits) = dest := (ScalarStore.source_eq (bits := 64) (.reg reg)
    (r := attemptState k i.bits) cur.fullCPU.regs.symm).trans toReg
  have guard : ForAllInputs (DataCallPre pc (target reg)) (attemptState k i.bits) := by
    intro time pf
    letI := Platform.Profile.bindings time
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel time pf
    letI := dataModel time pf
    exact ⟨push time pf,procTarget ▸ Nat.lt_trans low (by decide : 2^32 < 2^47)⟩
  have fullEq := (congrFun re r).trans (resolved toReg)
  have smallEq := (congrFun re p).trans (resolved subTarget)
  have linuxEq := (congrFun ke (attemptState k i.bits)).trans (resolved procTarget)
  have fullTarget : target reg r = dest := toReg
  have raw : DataCallPre pc (target reg) r := ⟨⟨cur.fullCPU.rip.trans ip,write⟩,fullTarget ▸ low⟩
  have sub : DataCallPre pc (target reg) p := ⟨⟨cur.smallCPU.rip.trans ip,addr ▸ small⟩,subTarget ▸ low⟩
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (ip ▸ found) rules free len ready.ram ready.shadow ready.kernel i
    (rg ▸ raw) (rg ▸ sub) (kg ▸ guard)
    (fullEq ▸ linuxEq ▸ StackPush.projected cur.fullCPU ready.flags i)
    (smallEq ▸ linuxEq ▸ StackPush.projected cur.smallCPU ready.shadowFlags i)
    (fullEq ▸ fun wr hw => (all wr hw).1) (fullEq ▸ fun wr hw => (all wr hw).2)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    fullEq ▸ left.ramHeld,smallEq ▸ right.ramHeld,linuxEq ▸ left.kernelHeld⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.RegisterCall
