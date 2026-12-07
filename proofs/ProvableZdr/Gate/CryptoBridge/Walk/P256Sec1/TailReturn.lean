import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.TailCopy
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.TailPrepare
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Restore
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import P256.Proofs.Sec1.Wrapper.Success.Tail.Store

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

private abbrev headerStore : ScalarStore := ⟨0x1018d3,3,.base 3 .none,64,.move (.reg 15)⟩

include v rc ep call machine valid fp src in
private theorem writeHeader {tick s x y} (base : Sec1At v tick 0x1018d3)
    (path : Advances (returnBoundary initial) tick initial s)
    (model : P256.Spec.Points.decodePublicKey input = some (.affine x y))
    (output : s.regValue .rbx = initial.regValue .rcx) : Sec1At v (tick+1) 0x1018d6 := by
  apply base.advance src
  intro r p k here i
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  subst r
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have addr : headerStore.addr s = initial.regValue .rcx := (BitVec.add_zero _).trans output
  have reg : headerStore.Registered table := ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl rfl
  have mem := (Success.Tail.output_writable valid.choose_spec model (fun a => (here.backed a).1)).add 0 (len := 8) (by decide)
  have data : DataWritable s (headerStore.addr s) 8 := by
    rw [addr]
    simpa only [BitVec.add_zero] using (show DataWritable s (initial.regValue .rcx + BitVec.ofNat 64 0) 8 from
      ⟨mem.low,mem.mem,mem.tables⟩)
  have ready := base.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming headerStore.op GuardOp.live) s p k :=
    ⟨ready.ram,ready.shadow,ready.kernel, fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
  obtain ⟨t,q,u,owned,next,held,_,_⟩ := ScalarStore.atDestination (w := .sec1) (by decide) v rc ep call machine valid fp src here reg
    (cur.fullCPU.rip.symm.trans (base.rip here)) rd (by trivial) (by trivial) (by intro; simp [ScalarStore.Live]) data
    (fun a hit => Sec1.outputInside v valid model (off := 0) (len := 8) (by decide) (by
      rw [addr] at hit
      simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using hit)) i
  exact ⟨t,q,u,owned,next,held.rip⟩

include v rc ep call machine valid fp src in
/-- The accepted encoded point supplies the 65-byte payload. The gate copies
it to output+8, writes the length word, clears EAX and returns. -/
theorem sec1_tail_return {tick s live x y} (base : Sec1At v tick 0x101870 live)
    (path : Advances (returnBoundary initial) tick initial s) (st : ReturnState initial s)
    (model : P256.Spec.Points.decodePublicKey input = some (.affine x y))
    (ip : s.RIP = 0x101870) (output : s.regValue .rbx = initial.regValue .rcx)
    (capacity : s.regValue .r14 = initial.regValue .r8)
    (bytes : (MemoryRegion.mk (stackPtr initial - 232).toNat 65).HasBytes s.external
      (P256.Spec.Points.encode (.affine x y))) : ∃ fuel, Sec1Returned v fuel := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨a,toA,atA,stA,ipA,dst,si,count,len,frameA⟩ := sec1_tail_prepare v rc ep call machine valid fp src
    base path st model ip output capacity bytes
  obtain ⟨j,b,toB,atB,stB,ipB,frameB⟩ := sec1_tail_copy v rc ep call machine valid fp src atA toA stA model ipA si dst count
  have outB : b.regValue .rbx = initial.regValue .rcx :=
    ((frameA.trans frameB).read (n := 64) (r := 3) (by simp [Success.Tail.copyChanges])).trans output
  have lenB : b.regValue .r15 = 65 := (frameB.read (n := 64) (r := 15) (by simp [Success.Tail.copyChanges])).trans len
  have next := writeHeader v rc ep call machine valid fp src atB toB model outB
  have xor : Sec1At v (j+2) 0x1018d8 := next.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  obtain ⟨c,two,rd,ld,pc,_,_,frame⟩ := Success.Tail.store valid.choose_spec model
    (readyToStep stB.machine stB.bindingsSupported) stB.loaded stB.allocated
    (outer_boundary valid.choose_spec machine.2 machine.1) ipB outB lenB
  have stC := Success.Tail.state_after_write valid.choose_spec model stB rd ld
    ((frame.read (n := 64) (r := 4) (by simp)).trans stB.rsp)
    (frame.mono (by simp [Success.Tail.tailChanges]))
  exact ⟨_,sec1_restore v rc ep call machine valid fp src xor (toB.trans two) stC pc⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
