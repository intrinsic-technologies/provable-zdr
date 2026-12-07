import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Dispatch
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandDescriptorHead
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Common Hkdf.Spec.Program Common.Machine NewExpand NewExpand.Expand.Info Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem watchedLoad {e : Edge} {h ret state initial args f g n m tick s} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered HkdfBody.table) (elapsed : Advances (returnBoundary initial) tick initial s)
    (atRow : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick x.pc GuardOp.live)
    (read : MemReadable s (x.addr s) (x.bits/8)) (watch : ∀ j < x.bits/8, v.watch (x.addr s + BitVec.ofNat 64 j)) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc+BitVec.ofNat 64 x.length) GuardOp.live := by
  apply atRow.advance src
  intro r p k here i
  cases Option.some.inj (here.rawAdvances.1.symm.trans elapsed)
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := atRow.paired.2 here
  obtain ⟨t,q,u,owned,rt,rq,ru,flags,shadow,held⟩ := ScalarLoad.reached (w := .expand) (by decide) v facts.reached
    facts.endpoint facts.call facts.machine facts.valid facts.footprint src here row (cur.fullCPU.rip.symm.trans (atRow.rip here))
    read watch ready.flags ready.shadowFlags ready.ram ready.shadow ready.kernel i
  exact ⟨t,q,u,owned,⟨rt,rq,ru,flags,shadow⟩,held.rip⟩

private theorem sizeRows : RegisterEffect.Sequence HkdfBody.table 4 0x2000f732 GuardOp.live 0x2000f740 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f737) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x2000f73a) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f73d) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

private abbrev pointerLoad : ScalarLoad := ⟨0x2000f721,4,.base 13 (.d8 0),64,3⟩
private theorem pointerLoadRow : pointerLoad.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev descriptorLength : ScalarLoad := ⟨0x2000f725,4,.base 13 (.d8 8),64,5⟩
private theorem descriptorLengthRow : descriptorLength.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev bufferedLength : ScalarLoad := ⟨0x2000f729,9,.sib 4 none 0 (.d32 335),8,14⟩
private theorem bufferedLengthRow : bufferedLength.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

/-- Read both words of an observed descriptor and the byte counting buffered SHA input.
All three physical address equations refer to the selected input state of their respective row. -/
theorem decodeDescriptor {e : Edge} {h ret state initial args tick s} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (base : Covered v tick s) (ip : s.RIP = 0x2000f721)
    (stack : stackPtr s = stackPtr initial-920) (read : MemReadable s (s.regValue .r13) 8)
    (watch : ∀ j < 16, v.watch (s.regValue .r13+BitVec.ofNat 64 j))
    (obs : DescriptorOperands (returnBoundary initial) s) :
    PairedPrefix HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+8) GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  obtain ⟨a,b,one,regA,readA,two,spB⟩ := obs
  have ea : pointerLoad.addr s = s.regValue .r13 := by change s.regValue .r13+0 = _; simp
  have first := watchedLoad v facts src pointerLoad pointerLoadRow base.1
    (base.atPC ip) (by rw [ea]; exact read) (fun j hj => by rw [ea]; exact watch j (by change j < 8 at hj; omega))
  have addr : descriptorLength.addr a = s.regValue .r13 + 8 := by change a.regValue .r13 + 8 = _; rw [regA]
  have second := watchedLoad v facts src descriptorLength descriptorLengthRow
    (base.1.trans one) first readA (fun j hj => by
      rw [addr,BitVec.add_assoc,show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add]
      exact watch (8+j) (by change j < 8 at hj; omega))
  have stackAddr : bufferedLength.addr b = stackPtr initial-585 := by
    change stackPtr b+335 = _
    rw [show stackPtr b = stackPtr s from spB,stack]
    bv_omega
  have third := RegisterEffect.AtPC.stackLoad (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src bufferedLength second bufferedLengthRow
    (offset := 585) ⟨b,(base.1.trans one).trans two,stackAddr⟩ (by decide) (by decide)
  have sizes := sizeRows.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint src third
  exact branchPrefix v facts src sizes (GuardOp.register (op := .branch (.conditional 2) 2 0xffffffffffffffae)
    rfl ⟨by decide,by decide⟩ rfl rfl)

/-- The selected raw decode supplies the next physical prefix on either buffer-length branch. -/
theorem selectDescriptor {e : Edge} {h ret state initial args tick s c key info previous ptr address length}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (pre : SlicePre c (returnBoundary initial) key info ptr address length)
    (pos : 0 < length) (limit : length ≤ 8160) (saved : NewExpand.Expand.SavedFrame c s (returnBoundary initial) length)
    (pc : s.RIP = 0x2000f721) (cursor : s.regValue .r13 = address)
    (active : HmacAt s (stackPtr s + 272) key previous) (stack : stackPtr s = stackPtr initial-920)
    (watch : ∀ j < 16, v.watch (address+BitVec.ofNat 64 j)) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ (∃ tick', Covered v tick' t) ∧
      NewExpand.Expand.SavedFrame c t (returnBoundary initial) length ∧
      t.RIP = updatePc (previous.size % 64) info.size ∧
      t.regValue .rbx = ptr ∧ t.regValue .rbp = BitVec.ofNat 64 info.size ∧
      t.regValue .r14 = BitVec.ofNat 64 (previous.size % 64) ∧
      t.regValue .rdx = BitVec.ofNat 64 (64 - (previous.size % 64)) ∧
      t.regValue .r15 = BitVec.ofNat 64 info.size - BitVec.ofNat 64 (64 - (previous.size % 64)) ∧
      AgreesExcept decodeComponents s t := by
  obtain ⟨n,t,steps,sv,ip,ptrT,lenT,index,room,left,frame,operands,u,eight,route⟩ :=
    selectUpdateObserved pre pos limit saved pc cursor active
  obtain ⟨read,_,_,_⟩ := descriptorWords pre pos limit saved cursor
  have decoded : Covered v (tick+8) u :=
    ⟨base.1.trans eight,decodeDescriptor v facts base pc stack read (by rw [cursor]; exact watch) operands⟩
  refine ⟨n,t,steps,?_,sv,ip,ptrT,lenT,index,room,left,frame⟩
  rcases route with ⟨_,rfl⟩ | ⟨_,target,extra⟩
  · exact ⟨_,decoded⟩
  · obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
    obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint execution
    have test : RegisterEffect.Registered HkdfBody.table 0x2000f742 0x2000f745 (.write GuardOp.live) := by check_register_row
    have tested := (decoded.atPC target).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src test (after := GuardOp.live) (fun _ h => h)
    exact ⟨tick+10,decoded.1.trans extra,branchPrefix v facts src tested
      (GuardOp.register (op := .branch (.conditional 4) 6 0xaa) rfl ⟨by decide,by decide⟩ rfl rfl)⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
