import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008
import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Compression.Filled
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandHashArguments
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCopyObserved

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Common Hkdf.Spec.Program Common.Machine Common.CallFrame Common.SHA256 NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem fillArgs : RegisterEffect.Sequence HkdfBody.table 4 0x2000f74b GuardOp.live 0x2000f75d GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f74f) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f753) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x2000f75a) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem countArgs : RegisterEffect.Sequence HkdfBody.table 3 0x2000f78a GuardOp.live 0x2000f794 sizeFlag := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f78d) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f790) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write sizeFlag) (by check_register_row) (fun _ h => h) .stop

/-- Complete a partially filled 64-byte SHA block by copying from the descriptor, hash it and
branch on the number of full blocks left. Each call returns to its measured continuation. -/
theorem fillSlice {e : Edge} {h ret state initial args tick c s key info previous ptr address length}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : Covered v tick s)
    (stack : stackPtr s = stackPtr initial-920) (pre : SlicePre c (returnBoundary initial) key info ptr address length)
    (pos : 0 < length) (limit : length ≤ 8160) (saved : SavedFrame c s (returnBoundary initial) length)
    (pc : s.RIP = 0x2000f74b) (input : HmacAt s (stackPtr s + 272) key previous) (source : s.regValue .rbx = ptr)
    (index : s.regValue .r14 = BitVec.ofNat 64 (previous.size%64))
    (roomArg : s.regValue .rdx = BitVec.ofNat 64 (64-previous.size%64))
    (leftArg : s.regValue .r15 = BitVec.ofNat 64 (info.size-(64-previous.size%64)))
    (fits : 64-previous.size%64 ≤ info.size) (copyPtr : s.regValue .r12 = 0x2000dd60)
    (watched : ∀ j < info.size, v.watch (ptr+BitVec.ofNat 64 j)) :
    let room := 64-previous.size%64
    let remaining := info.size-room
    ∃ t, SavedFrame c t (returnBoundary initial) length ∧ (∃ fuel, Advances (returnBoundary initial) fuel s t) ∧
      t.RIP = (if remaining/64 = 0 then 0x2000f7ae else 0x2000f796) ∧
      HmacAt t (stackPtr t+272) key (previous ++ info.extract 0 room) ∧
      t.regValue .rbx = ptr+BitVec.ofNat 64 room ∧ t.regValue .r15 = BitVec.ofNat 64 remaining ∧
      t.regValue .rdx = BitVec.ofNat 64 (remaining/64) ∧
      t.regValue .r12 = s.regValue .r12 ∧ t.regValue .r13 = s.regValue .r13 ∧
      MemoryWriteFrame s t (Info.longRegions s) ∧ ∃ j, CountCovered v j t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  apply Info.fillInfoBlockWith (fun r => ∃ j, Covered v j r) (fun r => ∃ j, CountCovered v j r) _ _ _
    pre pos limit saved pc input source index roomArg leftArg fits copyPtr
  · intro a b four ip sp target srcA dst observed
    have moved := fillArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src (base.atPC pc)
    have entered : Covered v (tick+4) a := ⟨base.1.trans four,moved.paired⟩
    have row : RegisterCall.Registered 0x2000f75d 0x2000f760 12 := StackRow.register rfl rfl rfl
    apply copyObserved v facts entered ip row target (depth := 920) (sp.trans stack) (by decide) observed (by omega)
    · rw [srcA]; intro j hj; exact watched j (by omega)
    · intro addr hit
      let off := 648-previous.size%64
      have split : BitVec.ofNat 64 648 = BitVec.ofNat 64 off + BitVec.ofNat 64 (previous.size%64) := by
        rw [← BitVec.ofNat_add,Nat.sub_add_cancel (show previous.size%64 ≤ 648 by omega)]
      have dest : a.regValue .rdi = stackPtr initial-BitVec.ofNat 64 off := by
        rw [dst,sp,stack,BitVec.ofNat_add]
        bv_omega
      apply stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := off) (bytes := 64-previous.size%64)
        (by change 648-previous.size%64 ≤ 2648; omega) (by dsimp [off]; omega)
      rwa [dest] at hit
  · rintro b u hash block ⟨j,covered⟩ ip sp four pcU spU dst input
    have ready := hashArguments .filled v facts covered.1 covered.2 (by intro _; unfold GuardOp.live; decide) (sp.trans stack) ip four
    intro sha one write shaSP outPtr inPtr conditions
    have push : pushAddr u = stackPtr initial-928 := by rw [pushAddr,spU,stack]; bv_omega
    have dh : sha.regValue .rdi = stackPtr initial-584 := by rw [outPtr,dst,spU,stack]; bv_omega
    have di : sha.regValue .rsi = stackPtr initial-648 := by rw [inPtr,input,spU,stack]; bv_omega
    have row : StackPush.Registered HkdfBody.table 0x2000f77d 0x200095c0 (.imm 0x2000f782) := StackPush.register rfl rfl rfl
    obtain ⟨t,steps,res,joined⟩ := Compression.stackCall (w := .expand) (by decide) rfl v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src ready.1 one write (depth := 920) push (shaSP.trans push)
      (hashOff := 584) dh (inputOff := 648) di (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun x hx page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 x hx (.inr page))
      conditions row (ready.atPC pcU)
    exact ⟨t,res,_,ready.1.trans steps,joined.paired⟩
  · rintro d t ⟨j,covered⟩ ip sp five
    let x : ScalarStore := ⟨0x2000f782,8,.sib 4 none 0 (.d32 335),8,.move (.imm 0)⟩
    have addr : x.addr d = stackPtr initial-585 := by change stackPtr d+335 = _; rw [sp,stack]; bv_omega
    have stored := RegisterEffect.AtPC.stackMoveWritable (w := .expand) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src x (covered.atPC ip)
      (HkdfBody.registeredScalarStores008 (x := x) (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 22) (by decide))) rfl (offset := 585) (by
        intro r p k here; cases Option.some.inj (here.rawAdvances.1.symm.trans covered.1); exact addr)
      (by rw [show x.bits = 8 from rfl, show 8 / 8 = (1 : Nat) by decide]; exact stack_writable1 (offset := 585) wrap.stack (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 (fun _ h => h) (by decide))
      (by decide) (by decide)
    have counted := countArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src stored
    have branch : GuardOp.Registered HkdfBody.table 0x2000f794 (.branch (.conditional 4) 2 0x18) :=
      GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
    exact ⟨j+5,covered.1.trans five,sizeBranch (cc := 4) v facts src (by intro flag h; obtain rfl : flag = .ZF := List.mem_singleton.mp h; trivial) counted branch⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
