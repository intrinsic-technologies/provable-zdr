import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.CryptoBridge.Walk.CopyPhases
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeCopyRows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program P256.Proofs.Program.Copy
attribute [local instance] bodyBindings

private theorem copyHeadRows :
    RegisterEffect.Sequence table 5 0x11c930 copyDeadFlags 0x11c940 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x11c933) (after := copyDeadFlags) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c936) (after := copyDeadFlags) (action := .keep)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c939) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (target := 0x11c93d) (after := copyDeadFlags) (action := .write copyDeadFlags)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

private theorem nextInProgram (site : CopySite) :
    P256.Spec.Program.Routines.InProgram (site.pc + BitVec.ofNat 64 site.length) := by
  cases site with
  | headBytes => exact inProgram_of_textOffset 0x1c949 (by decide)
  | words => exact inProgram_of_textOffset 0x1c956 (by decide)
  | tailBytes => exact inProgram_of_textOffset 0x1c95e (by decide)

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (image : (operation w).2.image = .p256) (key : (operation w).2.image ≠ .aesGcm)
  (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
  (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include image key v rc ep call machine valid fp src in
private theorem phase {tick used size reserve count live c s} (site : CopySite)
    (pre : CalleePre c (returnBoundary initial) 0x11c930 size size reserve)
    (base : BodyAt w key v tick site.pc live) (path : Advances (returnBoundary initial) tick initial s)
    (st : CopyState c s used) (ip : s.RIP = site.pc) (counter : rcx.read s = BitVec.ofNat 64 count)
    (bound : used + site.width*count ≤ size)
    (read : ∀ j < size, v.watch (c.regValue .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < size, outerFrame w e (c.regValue .rdi + BitVec.ofNat 64 j).toNat) :
    BodyAt w key v (tick+max count 1) (site.pc+BitVec.ofNat 64 site.length) live := by
  have row : CopyRepeat.CopyRepeatRow table site site.pc := by cases site <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
  apply CopyRepeat.copyPhasePrefix key v rc ep call machine valid fp src site
    (forWrapper image (fun tbl => CopyRepeat.CopyRepeatRow tbl site site.pc) row) base
    path ip counter (site.loopOfState pre st ip counter bound)
    (boundary_ne_program pre.outerBoundary site.inProgram) (boundary_ne_program pre.outerBoundary (nextInProgram site))
  · intro j hj
    change v.watch (s.regValue .rsi + BitVec.ofNat 64 j)
    rw [st.rsi,BitVec.add_assoc,← BitVec.ofNat_add]
    exact read _ (by omega)
  · intro j hj
    change outerFrame w e (s.regValue .rdi + BitVec.ofNat 64 j).toNat
    rw [st.rdi,BitVec.add_assoc,← BitVec.ofNat_add]
    exact write _ (by omega)

include image key v rc ep call machine valid fp src in
private theorem memcpyPrefix {tick size reserve live s} (base : BodyAt w key v tick 0x11c930 live)
    (path : Advances (returnBoundary initial) tick initial s) (pre : CalleePre s (returnBoundary initial) 0x11c930 size size reserve)
    (read : ∀ j < size, v.watch (s.regValue .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < size, outerFrame w e (s.regValue .rdi + BitVec.ofNat 64 j).toNat)
    (head words tail : Nat) (schedule : CopySchedule s (returnBoundary initial) size head words tail) :
    let finish := CopySchedule.retTick head words tail
    ∃ z, Advances (returnBoundary initial) finish s z ∧ CopyState s z size ∧ z.RIP = 0x11c95e ∧
      BodyAt w key v (tick+finish) 0x11c95e GuardOp.live := by
  intro finish
  have first := RegisterEffect.Sequence.run key v rc ep call machine valid fp src
    (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 5 0x11c930 copyDeadFlags 0x11c940 GuardOp.live) copyHeadRows) (nestedEntry base)
  have selected : BodyAt w key v (tick+6) 0x11c944 GuardOp.live := first.guard key v rc ep call machine valid fp src
    (op := .cmov64 2 8 2) (forWrapper image (fun tbl => (GuardOp.cmov64 2 8 2).Registered tbl 0x11c940)
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have p7 : BodyAt w key v (tick+7) 0x11c947 GuardOp.live := selected.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl 0x11c944 0x11c947 .keep) (by check_register_row)) (fun _ hf => hf)
  obtain ⟨a,toA,stA,ipA,rcxA,boundA⟩ := schedule.headAt
  have headDone := phase image key v rc ep call machine valid fp src .headBytes pre p7 (path.trans toA) stA ipA rcxA boundA read write
  have wordStart : BodyAt w key v (tick+CopySchedule.wordTick head) 0x11c953 copyDeadFlags := by
    rw [show tick+CopySchedule.wordTick head = tick+7+max head 1+3 by unfold CopySchedule.wordTick; omega]
    exact RegisterEffect.Sequence.run key v rc ep call machine valid fp src
      (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 3 0x11c949 GuardOp.live 0x11c953 copyDeadFlags) copyWordRows) headDone
  obtain ⟨b,toB,stB,ipB,rcxB,boundB⟩ := schedule.wordsAt
  have wordDone := phase image key v rc ep call machine valid fp src .words pre wordStart (path.trans toB) stB ipB rcxB boundB read write
  have tailStart : BodyAt w key v (tick+CopySchedule.tailTick head words) 0x11c95c GuardOp.live := by
    rw [show tick+CopySchedule.tailTick head words = tick+CopySchedule.wordTick head+max words 1+2 by unfold CopySchedule.tailTick; omega]
    exact RegisterEffect.Sequence.run key v rc ep call machine valid fp src
      (forWrapper image (fun tbl => RegisterEffect.Sequence tbl 2 0x11c956 copyDeadFlags 0x11c95c GuardOp.live) copyTailRows) wordDone
  obtain ⟨d,toD,stD,ipD,rcxD,boundD⟩ := schedule.tailAt
  have tailDone := phase image key v rc ep call machine valid fp src .tailBytes pre tailStart (path.trans toD) stD ipD rcxD boundD read write
  obtain ⟨z,toZ,stZ,ipZ⟩ := schedule.retAt
  have atRet : BodyAt w key v (tick+finish) 0x11c95e GuardOp.live := by
    rw [show tick+finish = tick+CopySchedule.tailTick head words+max tail 1 by unfold finish CopySchedule.retTick; omega]
    exact tailDone
  exact ⟨z,toZ,stZ,ipZ,atRet⟩

include image key v rc ep call machine valid fp src in
/-- The shared memcpy schedule applies to the serializer's output even when a
different P-256 wrapper made the outer call. Its nested stack contains the RET word. -/
theorem memcpyWithin {tick size reserve live s}
    (base : BodyAt w key v tick 0x11c930 live) (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x11c930 size size reserve)
    (count : s.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (read : ∀ j < size, v.watch (s.regValue .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < size, outerFrame w e (s.regValue .rdi + BitVec.ofNat 64 j).toNat)
    (stack : ∀ a, (Stack.region s reserve).Contains a → outerFrame w e a) :
    let head := memcpyHead s size
    let fuel := CopySchedule.retTick head ((size-head)/8) ((size-head)%8) + 1
    ∃ t, Advances (returnBoundary initial) fuel s t ∧ CalleeResult s t (returnBoundary initial) size reserve ∧
      BodyAt w key v (tick+fuel) (returnBoundary s).rip GuardOp.live ∧
      (∀ j < size, t.external[s.regValue .rdi + BitVec.ofNat 64 j]? = s.external[s.regValue .rsi + BitVec.ofNat 64 j]?) ∧
      AgreesExcept (P256.Proofs.Program.Copy.copyComponents s size ++ [.reg 4,.rip]) s t := by
  intro head fuel
  obtain ⟨t,schedule,ran,result,bytes,frame⟩ := memcpy_with_schedule pre count low
  obtain ⟨z,toZ,stZ,_,atRet⟩ := memcpyPrefix image key v rc ep call machine valid fp src base path pre read write _ _ _ schedule
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src path (Nat.le_add_right _ _)
    pre.stack stack atRet (target := (returnBoundary s).rip) (depth := 0)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x11c95e = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toZ))
      exact ⟨by simpa using stZ.stackPtr_eq,stZ.stackTop_eq pre (Nat.le_refl _)⟩)
    (Nat.zero_le _) (inProgram_low pre.returnInProgram)
  exact ⟨t,ran,result,by simpa only [fuel,head,Nat.add_assoc] using returned,bytes,frame⟩

end

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Pair memcpy through its own RET for any source, length and destination
alignment in the SEC1 invocation. A zero-count REP still consumes one tick. -/
theorem memcpy {tick size reserve depth live s}
    (base : Sec1At v tick 0x11c930 live) (path : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) 0x11c930 size size reserve)
    (count : s.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 (depth+8)) (fits : depth+8 ≤ Wrapper.sec1.stackBudget)
    (read : ∀ j < size, v.watch (s.regValue .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < size, inside e (s.regValue .rdi + BitVec.ofNat 64 j).toNat) :
    let head := memcpyHead s size
    let fuel := CopySchedule.retTick head ((size-head)/8) ((size-head)%8) + 1
    ∃ t, Advances (returnBoundary initial) fuel s t ∧ CalleeResult s t (returnBoundary initial) size reserve ∧
      Sec1At v (tick+fuel) (returnBoundary s).rip ∧
      (∀ j < size, t.external[s.regValue .rdi + BitVec.ofNat 64 j]? = s.external[s.regValue .rsi + BitVec.ofNat 64 j]?) ∧
      AgreesExcept (P256.Proofs.Program.Copy.copyComponents s size ++ [.reg 4, .rip]) s t := by
  intro head fuel
  let words := (size-head)/8
  let tail := (size-head)%8
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨t,schedule,ran,result,bytes,frame⟩ := memcpy_with_schedule pre count low
  let finish := CopySchedule.retTick head words tail
  obtain ⟨z,toZ,stZ,ipZ,atRet⟩ := memcpyPrefix (w := .sec1) rfl key v rc ep call machine valid fp src
    base path pre read write head words tail schedule
  have rawRet : Advances (returnBoundary initial) (tick+finish) initial z := path.trans toZ
  have located : StackPush.Located table (inside e) _ _ _ _ _ (tick+finish) GuardOp.live 0x11c95e (depth+8) :=
    ⟨atRet.paired, fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans rawRet)
      exact ⟨ipZ,stZ.stackPtr_eq.trans sp⟩⟩
  have after : Advances (returnBoundary initial) (tick+finish+1) initial t := by
    simpa only [Nat.add_assoc] using path.trans ran
  have returned := HkdfRows.nestedReturn key v rc ep call machine valid fp src located fits ⟨_,rfl,rfl⟩
    (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans rawRet)
      rw [stZ.stackTop_eq pre (Nat.le_refl _)]
      exact inProgram_low pre.returnInProgram) after result.rip (by
      change stackPtr t = stackPtr initial - BitVec.ofNat 64 depth
      rw [show stackPtr t = stackPtr s + 8 from result.rsp,sp,BitVec.ofNat_add,← BitVec.sub_sub]
      exact BitVec.sub_add_cancel _ _)
  refine ⟨t,ran,result,?_,bytes,frame⟩
  change Sec1At v (tick+(finish+1)) _
  rw [← Nat.add_assoc]
  exact ⟨returned.paired,fun here => (returned.position here).1⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
