import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeMemcpy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Program.Copy
attribute [local instance] bodyBindings

private theorem memcpyStartRows (live : StatusFlag → Prop) :
    RegisterEffect.Sequence table 5 0x11c930 live 0x11c940 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x11c933) (after := live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c936) (after := live) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c939) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c93d) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

section
variable {h e ret state initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
private theorem ecdh_memcpy_phase {bytes reserve copied iterations tick entry phase live}
    (site : CopySite) (base : EcdhAt v tick site.pc live)
    (path : Advances (returnBoundary initial) tick initial phase)
    (pre : CalleePre entry (returnBoundary initial) 0x11c930 bytes bytes reserve)
    (st : CopyState entry phase copied) (ip : phase.RIP = site.pc)
    (counter : rcx.read phase = BitVec.ofNat 64 iterations) (bound : copied+site.width*iterations ≤ bytes)
    (watched : ∀ j < bytes, v.watch (entry.regValue .rsi + BitVec.ofNat 64 j))
    (inside : ∀ j < bytes, EcdhFrame e (entry.regValue .rdi + BitVec.ofNat 64 j).toNat) :
    EcdhAt v (tick+max iterations 1) (site.pc + BitVec.ofNat 64 site.length) live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have row : CopyRepeat.CopyRepeatRow table site site.pc := by cases site <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
  have next : InProgram (site.pc + BitVec.ofNat 64 site.length) := by
    cases site with
    | headBytes => exact inProgram_of_textOffset 0x1c949 (by decide)
    | words => exact inProgram_of_textOffset 0x1c956 (by decide)
    | tailBytes => exact inProgram_of_textOffset 0x1c95e (by decide)
  apply CopyRepeat.copyPhasePrefix key v rc ep call machine valid fp src site row base path ip counter
    (site.loopOfState pre st ip counter bound) (boundary_ne_program pre.outerBoundary site.inProgram)
    (boundary_ne_program pre.outerBoundary next)
  · intro j hj
    change v.watch (phase.regValue .rsi + BitVec.ofNat 64 j)
    rw [st.rsi,BitVec.add_assoc,← BitVec.ofNat_add]
    exact watched (copied+j) (by omega)
  · intro j hj
    change EcdhFrame e (phase.regValue .rdi + BitVec.ofNat 64 j).toNat
    rw [st.rdi,BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside (copied+j) (by omega)

include v rc ep call machine valid fp src in
/-- The measured memcpy serving both the external peer buffer and the internal
digit table, including empty REP phases and the nested RET. -/
theorem ecdh_memcpy {bytes reserve depth tick s live}
    (base : EcdhAt v tick 0x11c930 live) (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x11c930 bytes bytes reserve)
    (length : s.regValue .rdx = BitVec.ofNat 64 bytes) (small : bytes < 2^32)
    (stack : stackPtr s = stackPtr initial-BitVec.ofNat 64 (depth+8)) (room : depth+8 ≤ 4104)
    (watched : ∀ j < bytes, v.watch (s.regValue .rsi + BitVec.ofNat 64 j))
    (inside : ∀ j < bytes, EcdhFrame e (s.regValue .rdi + BitVec.ofNat 64 j).toNat) :
    ∃ count t, Advances (returnBoundary initial) count s t ∧ CalleeResult s t (returnBoundary initial) bytes reserve ∧
      (∀ i < bytes, t.external[s.regValue .rdi + BitVec.ofNat 64 i]? = s.external[s.regValue .rsi + BitVec.ofNat 64 i]?) ∧
      AgreesExcept (copyComponents s bytes ++ [.reg 4,.rip]) s t ∧
      EcdhAt v (tick+count) (returnBoundary s).rip (fun _ => False) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  let head := memcpyHead s bytes
  let words := (bytes-head)/8
  let tail := (bytes-head)%8
  obtain ⟨final,schedule,run,result,values,ag⟩ := memcpy_with_schedule pre length small
  have startRows := RegisterEffect.Sequence.run key v rc ep call machine valid fp src (memcpyStartRows live) base
  have cmov : EcdhAt v (tick+6) 0x11c944 := startRows.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 8 2) (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl) (fun _ => rfl)
  have first : EcdhAt v (tick+7) 0x11c947 := cmov.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨a,toA,sa,ipA,cntA,limA⟩ := schedule.headAt
  have headEnd := ecdh_memcpy_phase v rc ep call machine valid fp src .headBytes first (path.trans toA) pre
    sa ipA cntA limA watched inside
  have bulk : EcdhAt v (tick+CopySchedule.wordTick head) 0x11c953 copyDeadFlags := by
    have next : EcdhAt v (((tick+7)+max head 1)+3) 0x11c953 copyDeadFlags :=
      RegisterEffect.Sequence.run key v rc ep call machine valid fp src copyWordRows headEnd
    simpa only [CopySchedule.wordTick,Nat.add_assoc] using next
  obtain ⟨b,toB,sb,ipB,cntB,limB⟩ := schedule.wordsAt
  have bulkEnd := ecdh_memcpy_phase v rc ep call machine valid fp src .words bulk (path.trans toB) pre
    sb ipB cntB limB watched inside
  have last : EcdhAt v (tick+CopySchedule.tailTick head words) 0x11c95c GuardOp.live := by
    have next : EcdhAt v (((tick+CopySchedule.wordTick head)+max words 1)+2) 0x11c95c GuardOp.live :=
      RegisterEffect.Sequence.run key v rc ep call machine valid fp src copyTailRows bulkEnd
    simpa only [CopySchedule.tailTick,Nat.add_assoc] using next
  obtain ⟨c,toC,sc,ipC,cntC,limC⟩ := schedule.tailAt
  have endPC : EcdhAt v (tick+CopySchedule.retTick head words tail) 0x11c95e GuardOp.live := by
    have next : EcdhAt v ((tick+CopySchedule.tailTick head words)+max tail 1) 0x11c95e GuardOp.live :=
      ecdh_memcpy_phase v rc ep call machine valid fp src .tailBytes last (path.trans toC) pre sc ipC cntC limC watched inside
    simpa only [CopySchedule.retTick,Nat.add_assoc] using next
  obtain ⟨top,toRet,st,ip⟩ := schedule.retAt
  have atRet := path.trans toRet
  have located := ecdh_locate v endPC atRet ip (st.stackPtr_eq.trans stack)
  have finalRun : Advances (returnBoundary initial) ((tick+CopySchedule.retTick head words tail)+1) initial final := by
    simpa only [Nat.add_assoc] using path.trans run
  have restored : stackPtr final = stackPtr initial-BitVec.ofNat 64 depth := by
    have rsp : stackPtr final = stackPtr s+8 := result.rsp
    rw [rsp,stack,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have done := HkdfRows.nestedReturn key v rc ep call machine valid fp src located room ⟨_,rfl,rfl⟩ (fun here => by
    cases Option.some.inj (here.rawAdvances.1.symm.trans atRet)
    rw [st.stackTop_eq pre (Nat.le_refl _)]
    exact inProgram_low pre.returnInProgram) finalRun result.rip restored
  refine ⟨_,final,run,result,values,ag,?_⟩
  have atFinal : EcdhAt v ((tick+CopySchedule.retTick head words tail)+1) (returnBoundary s).rip GuardOp.live :=
    ⟨done.paired,fun here => (done.position here).1⟩
  simpa only [Nat.add_assoc] using nestedEntry atFinal

end
end ProvableZdr.Gate.CryptoBridge.P256Body
