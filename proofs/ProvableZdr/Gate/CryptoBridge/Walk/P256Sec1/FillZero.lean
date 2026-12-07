import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.CopyStores
import ProvableZdr.Gate.CryptoBridge.Walk.LowOperands
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatAccess

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Prelude X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate

attribute [local instance] bodyBindings

inductive FillWidth where
  | byte
  | word

def FillWidth.op : FillWidth → AesGcm.RepeatOp
  | .byte => .stosb
  | .word => .stosq

def FillWidth.bits : FillWidth → Nat
  | .byte => 8
  | .word => 64

private structure FillZeroRow {text} (table : BodyTable text) (site : FillWidth) (releasePC : BitVec 64) : Prop where
  row : ∃ row, table.lookup releasePC.toNat = some row ∧ row.bytes = site.op.bytes ∧
    refusalFree row.bytes = true ∧
    row.effect = repStosStepEffect site.bits releasePC site.op.bytes.length

private theorem zeroHeld (site : FillWidth) {releasePC : BitVec 64} {k u : KernelState} (i : StepInputs)
    (zero : rcx.read (attemptState k i.bits) = 0)
    (held : (repZeroEffect releasePC site.op.bytes.length (attemptState k i.bits)).Holds
      (clearRep k) (clearRep u)) :
    (repStosStepEffect site.bits releasePC site.op.bytes.length (attemptState k i.bits)).Holds (clearRep k) (clearRep u) := by
  cases site <;> exact repStosStepEffect_holds_zero zero held rfl rfl

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The zero-count STOSB or STOSQ row advances once and writes no bytes. -/
private theorem zeroFillStep {w h e ret state initial f g n m tick r p k live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k)
    (site : FillWidth) {releasePC : BitVec 64} (reg : FillZeroRow (keyBodyTable w key) site releasePC) (ip : k.RIP = releasePC)
    (zero : rcx.read r = 0) (ready : KeyReady live r p k) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
      KeyReady live t q u ∧ t.RIP = releasePC + BitVec.ofNat 64 site.op.bytes.length := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨large,small,text,_⟩ := here.images key v dep ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall dep ep call).user; exact ⟨x,h⟩)
  obtain ⟨row,registered,enc,free,eff⟩ := reg.row
  have found : (keyBodyTable w key).lookup k.RIP.toNat = some row := ip ▸ registered
  have atPC : row.pc = k.RIP := BitVec.toNat_inj.mp (BodyTable.at_pc found).1
  obtain ⟨_,bytes,raw,kernel⟩ := keyRowFetch key large text cur.fullCPU.rip found
  obtain ⟨_,_,shadow,_⟩ := keyRowFetch key small text cur.smallCPU.rip found
  have fetched : CodeIn (codeRange k.RIP row.bytes) k := atPC ▸ kernel
  have len : 0 < row.bytes.length ∧ row.bytes.length ≤ 15 := by rw [enc]; cases site <;> decide
  have accept := refusal_of_codeAt k row.bytes free (fun j hj => (fetched _ (mem_codeRange _ _ j hj)).2)
    (fetched.below len.1 (by omega))
  rw [atPC,ip,enc] at raw shadow kernel
  have current : rcx.read k = 0 := (show rcx.read r = rcx.read k from congrArg (fun g => g[gprIndex 1]) cur.fullCPU.regs).symm.trans zero
  have other : rcx.read p = 0 := (show rcx.read p = rcx.read k from congrArg (fun g => g[gprIndex 1]) cur.smallCPU.regs).trans current
  let op := site.op
  obtain ⟨t,u,bare,ordinary,obs,flags,rr,kr,rep,krep,empty,held⟩ :=
    op.zero_step_effect releasePC raw ready.ram.midRep ⟨cur.fullCPU.rip.trans ip,zero⟩ ref sel cur.fullCPU
      ready.flags i ready.kernel.readyMidRepAt.of_inputs kernel accept (frame w e)
  obtain ⟨q,u',restricted,ordinary',smallCPU,smallFlags,qr,_,qrep,_,_,_⟩ :=
    op.zero_step_effect releasePC shadow ready.shadow.midRep ⟨cur.smallCPU.rip.trans ip,other⟩ ref sel cur.smallCPU
      ready.shadowFlags i ready.kernel.readyMidRepAt.of_inputs kernel accept (frame w e)
  cases (Step.Result.next.inj (ordinary.step.symm.trans ordinary'.step)).1
  have evaluated : (keyBodyTable w key).evaluatedWrites k i = (row.effect (attemptState k i.bits)).writes := by
    simp only [BodyTable.evaluatedWrites,BodyTable.writes_of_lookup found,Option.getD_some]
  have noMem : ∀ x ∈ (keyBodyTable w key).evaluatedWrites k i, x.component.isMem = false := by
    rw [evaluated,eff]
    have z : rcx.read (attemptState k i.bits) = 0 := current
    cases site <;> simp [repStosStepEffect,z,Write.component,Operand.component,Component.isMem]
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
    exact zeroHeld site i current held
  · exact obs.rip.trans held.rip



/-- Pair a zero-count memset STOS at any of its three concrete entry PCs. -/
theorem fillZero {h e ret state initial input f g n m j pc live s}
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : sec1Op.valid initial input)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : FillWidth) (atRow : (site = .byte ∧ (pc = 0x11c844 ∨ pc = 0x11c84f)) ∨ (site = .word ∧ pc = 0x11c849))
    (base : Sec1At v j pc live) (path : Advances (returnBoundary initial) j initial s) (zero : rcx.read s = 0) :
    Sec1At v (j+1) (pc + BitVec.ofNat 64 site.op.bytes.length) live := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have row : FillZeroRow table site pc := by
    rcases atRow with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
  apply base.advance src
  intro r p k here i
  cases Option.some.inj (here.rawAdvances.1.symm.trans path)
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  exact zeroFillStep key v dep ep call machine valid fp src here site row
    (cur.fullCPU.rip.symm.trans (base.rip here)) zero (base.paired.2 here) i

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
