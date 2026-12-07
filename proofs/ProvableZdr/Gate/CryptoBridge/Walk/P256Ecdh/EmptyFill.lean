import P256.Proofs.EcdhWrapper.Peer.Pad.EmptyFill
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.MemoryCalls
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeatStep
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

private def fillOp (word : Bool) : AesGcm.RepeatOp := if word then .stosq else .stosb

private def emptyFillRow (pc : BitVec 64) (word : Bool) : Prop :=
  ∃ row, table.lookup pc.toNat = some row ∧ row.bytes = (fillOp word).bytes ∧
    refusalFree row.bytes = true ∧ row.effect = repStosStepEffect (if word then 64 else 8) pc (fillOp word).bytes.length

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (dep : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v dep ep call machine valid fp src in
private theorem emptyFillPhase {tick releasePC s live} (word : Bool) (reg : emptyFillRow releasePC word)
    (base : EcdhAt v tick releasePC live) (path : Advances (returnBoundary initial) tick initial s)
    (count : rcx.read s = 0) : EcdhAt v (tick+1) (releasePC+BitVec.ofNat 64 (fillOp word).bytes.length) live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  apply base.advance src
  intro r p k here i
  have zero : rcx.read r = 0 :=
    (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick (fun u => rcx.read u=0)
      from ⟨s,path,count⟩).atState here.rawAdvances.1
  have ready := base.paired.2 here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ip : k.RIP = releasePC := cur.fullCPU.rip.symm.trans (base.rip here)
  obtain ⟨large,small,text,_⟩ := here.images key v dep ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid .ecdh key fp machine valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall dep ep call).user; exact ⟨x,h⟩)
  obtain ⟨row,registered,enc,free,eff⟩ := reg
  have found : table.lookup k.RIP.toNat = some row := ip ▸ registered
  have atPC : row.pc = k.RIP := BitVec.toNat_inj.mp (BodyTable.at_pc found).1
  obtain ⟨_,bytes,raw,kernel⟩ := keyRowFetch key large text cur.fullCPU.rip found
  obtain ⟨_,_,shadow,_⟩ := keyRowFetch key small text cur.smallCPU.rip found
  have fetched : CodeIn (codeRange k.RIP row.bytes) k := atPC ▸ kernel
  have len : 0 < row.bytes.length ∧ row.bytes.length ≤ 15 := by rw [enc]; cases word <;> decide
  have accept := refusal_of_codeAt k row.bytes free (fun j hj => (fetched _ (mem_codeRange _ _ j hj)).2)
    (fetched.below len.1 (by omega))
  rw [atPC,ip,enc] at raw shadow kernel
  have current : rcx.read k = 0 := (show rcx.read r = rcx.read k from congrArg (fun g => g[gprIndex 1]) cur.fullCPU.regs).symm.trans zero
  have other : rcx.read p = 0 := (show rcx.read p = rcx.read k from congrArg (fun g => g[gprIndex 1]) cur.smallCPU.regs).trans current
  let op := fillOp word
  obtain ⟨t,u,bare,ordinary,obs,flags,rr,kr,rep,krep,empty,held⟩ :=
    op.zero_step_effect releasePC raw ready.ram.midRep ⟨cur.fullCPU.rip.trans ip,zero⟩ ref sel cur.fullCPU
      ready.flags i ready.kernel.readyMidRepAt.of_inputs kernel accept (EcdhFrame e)
  obtain ⟨q,u',restricted,ordinary',smallCPU,smallFlags,qr,_,qrep,_,_,_⟩ :=
    op.zero_step_effect releasePC shadow ready.shadow.midRep ⟨cur.smallCPU.rip.trans ip,other⟩ ref sel cur.smallCPU
      ready.shadowFlags i ready.kernel.readyMidRepAt.of_inputs kernel accept (EcdhFrame e)
  cases (Step.Result.next.inj (ordinary.step.symm.trans ordinary'.step)).1
  have evaluated : table.evaluatedWrites k i = (row.effect (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites,BodyTable.writes_of_lookup found,Option.getD_some]
  have noMem : ∀ x ∈ table.evaluatedWrites k i, x.component.isMem = false := by
    rw [evaluated,eff]
    have z : rcx.read (attemptState k i.bits) = 0 := current
    cases word <;> simp [repStosStepEffect,z,Write.component,Operand.component,Component.isMem]
  have exactR := (op.zero_rules (σ := Ram) releasePC).2 r ready.ram.midRep raw ⟨cur.fullCPU.rip.trans ip,zero⟩ t bare
  have exactQ := (op.zero_rules (σ := Ram) releasePC).2 p ready.shadow.midRep shadow ⟨cur.smallCPU.rip.trans ip,other⟩ q restricted
  have noR : t.external = r.external := exactR
  have noQ : q.external = p.external := exactQ
  have rd := kr.ready krep
  refine ⟨t,q,u,⟨bare,restricted,ordinary,obs,smallCPU,fun _ _ => rd,⟨row,found,bytes,fetched,.inr ?_⟩,
    noR.trans (applyWrites_external_of_noMem _ r noMem).symm,noQ.trans (applyWrites_external_of_noMem _ p noMem).symm,
    FootprintFrame.of_noMem _ noMem empty.exactMem,
    Crypto.readyCore_of_readyAt ready.kernel⟩,⟨rr.ready rep,qr.ready qrep,rd,flags,smallFlags⟩,?_⟩
  · rw [eff]
    exact repStosStepEffect_holds_zero current held rfl rfl
  · exact obs.rip.trans held.rip

include v dep ep call machine valid fp src in
/-- Pair the 21 hardware steps of the zero-length memset used for uncompressed peers. -/
theorem ecdh_empty_fill {tick s live} (base : EcdhAt v tick 0x11c810 live)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x11c810 0 0 0)
    (zero : (s.regValue .rsi).setWidth 32 = 0) (len : s.regValue .rdx = 0)
    (sp : stackPtr s = stackPtr initial-512) (retPC : (returnBoundary s).rip = 0x106a29) :
    ∃ t, Advances (returnBoundary initial) 21 s t ∧ CalleeResult s t (returnBoundary initial) 0 0 ∧
      t.external = s.external ∧ EcdhAt v (tick+21) 0x106a29 (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨schedule,t,raw,result,memory⟩ := P256.Proofs.EcdhWrapper.Peer.Pad.empty_fill pre zero len
  have a0 := base
  have a1 : EcdhAt v (tick+1) 0x11c813 live := a0.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a2 : EcdhAt v (tick+2) 0x11c816 live := a1.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a3 : EcdhAt v (tick+3) 0x11c81a live := a2.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a4 : EcdhAt v (tick+4) 0x11c824 live := a3.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a5 : EcdhAt v (tick+5) 0x11c828 copyDeadFlags := a4.step key v dep ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a6 : EcdhAt v (tick+6) 0x11c82a copyDeadFlags := a5.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a7 : EcdhAt v (tick+7) 0x11c82c copyDeadFlags := a6.step key v dep ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a8 : EcdhAt v (tick+8) 0x11c82f copyDeadFlags := a7.step key v dep ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a9 : EcdhAt v (tick+9) 0x11c832 GuardOp.live := a8.step key v dep ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have a10 : EcdhAt v (tick+10) 0x11c836 GuardOp.live := a9.guard key v dep ep call machine valid fp src
    (op := .cmov64 2 1 8) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  have a11 : EcdhAt v (tick+11) 0x11c839 copyDeadFlags := a10.step key v dep ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a12 : EcdhAt v (tick+12) 0x11c83c copyDeadFlags := a11.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have a13 : EcdhAt v (tick+13) 0x11c840 copyDeadFlags := a12.step key v dep ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  have a14 : EcdhAt v (tick+14) 0x11c844 copyDeadFlags := a13.step key v dep ep call machine valid fp src
    (action := .write copyDeadFlags) (by check_register_row) (fun _ h => h)
  obtain ⟨s14,to14,_,count14⟩ := schedule.head
  have a15 : EcdhAt v (tick+15) 0x11c846 copyDeadFlags := emptyFillPhase v dep ep call machine valid fp src
    false ⟨_,rfl,rfl,rfl,rfl⟩ a14 (path.trans to14) count14
  have a16 : EcdhAt v (tick+16) 0x11c849 copyDeadFlags := a15.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨s16,to16,_,count16⟩ := schedule.words
  have a17 : EcdhAt v (tick+17) 0x11c84c copyDeadFlags := emptyFillPhase v dep ep call machine valid fp src
    true ⟨_,rfl,rfl,rfl,rfl⟩ a16 (path.trans to16) count16
  have a18 : EcdhAt v (tick+18) 0x11c84f copyDeadFlags := a17.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨s18,to18,_,count18⟩ := schedule.tail
  have a19 : EcdhAt v (tick+19) 0x11c851 copyDeadFlags := emptyFillPhase v dep ep call machine valid fp src
    false ⟨_,rfl,rfl,rfl,rfl⟩ a18 (path.trans to18) count18
  have a20 : EcdhAt v (tick+20) 0x11c854 copyDeadFlags := a19.step key v dep ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨top,toRet,ip,stack,word⟩ := schedule.ret
  have atRet := path.trans toRet
  have located := ecdh_locate v a20 atRet ip (depth := 512) (stack.trans sp)
  have restored : stackPtr t = stackPtr initial-504 := by
    have rsp : stackPtr t = stackPtr s+8 := result.rsp
    rw [rsp,sp]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have endPC := HkdfRows.nestedReturn (depth := 504) key v dep ep call machine valid fp src located
    (by decide) ⟨_,rfl,rfl⟩ (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans atRet)
      rw [word,retPC]; decide) (path.trans raw) (result.rip.trans retPC) restored
  exact ⟨t,raw,result,memory,endPC.paired,fun here => (endPC.position here).1⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
