import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Mark
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFrameRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandDescriptorHead
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FillPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCalled
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Proofs.Program Hkdf.Spec.Program Common.CallFrame Common Common.Machine Common.SHA256 NewExpand NewExpand.Expand Finalize Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev remainderLoad : ScalarLoad := ⟨0x2000f95a,9,.sib 4 none 0 (.d32 143),8,15⟩
private theorem remainderRow : remainderLoad.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private abbrev blocksLoad : ScalarLoad := ⟨0x2000f963,8,.sib 4 none 0 (.d32 176),64,13⟩
private theorem blocksRow : blocksLoad.Registered HkdfBody.table :=
  ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl

private theorem countRows : RegisterEffect.Sequence HkdfBody.table 2 0x2000f96b GuardOp.live 0x2000f972 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f96e) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .write GuardOp.live) (by check_register_row) (fun _ h => h) .stop

private abbrev markerStore : ScalarStore := ⟨0x2000f972,6,.sib 4 (some 15) 0 (.d8 80),8,.move (.imm 128)⟩
private theorem markerRow : markerStore.Registered HkdfBody.table :=
  HkdfBody.registeredScalarStores008 (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 33) (by decide))

private theorem fillArgs : RegisterEffect.Sequence HkdfBody.table 4 0x2000f978 GuardOp.live 0x2000f985 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f97c) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x2000f980) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (action := .write GuardOp.live) (target := 0x2000f982) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Write the SHA pad marker at the selected tail index, zero-fill the rest of that
block (including an empty fill), and pair the branch that decides whether to compress it. -/
theorem markInner {e : Edge} {h ret state initial args tick entry s regionsN message}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (atS : Covered v tick s) (caller : stackPtr entry = stackPtr initial-384)
    {regions : Vector MemoryRegion regionsN} (stack : Stack.Valid entry 2264)
    (avoid : (Stack.region entry 2264).Avoids (fun a => InProgram a ∨ InPageTables a))
    (stackIn : Stack.region entry 2264 ∈ regions) (avoids : ∀ r ∈ regions, r.Avoids InProgram)
    (outside : ¬ InProgram (returnBoundary initial).rip) (stride : UnitStringStride bodyBindings)
    (running : Running entry (returnBoundary initial) regions s) (sp : stackPtr s = stackPtr entry-536)
    (ip : s.RIP = 0x2000f95a) (stream : StreamAt s (stackPtr s+80) message) :
    ∃ t, InnerPadding.Result entry s t (returnBoundary initial) regions message ∧ ∃ j, Covered v j t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have depth : stackPtr s = stackPtr initial-920 := by rw [sp,caller,BitVec.sub_sub]; rfl
  apply InnerPadding.runWith (fun t => ∃ j, Covered v j t) stack avoid stackIn avoids outside stride running sp ip stream
  intro l m c f t load ipL spL markAddr _ mark ipM spM write one pre spC dst zero len back fill ipF branch
  let rem := message.size % 64
  have small : rem < 64 := Nat.mod_lt _ (by decide)
  have stackSlot (n : Nat) (lim : n ≤ 144) :
      stackPtr s + BitVec.ofNat 64 n = stackPtr initial-BitVec.ofNat 64 (920-n) := by
    rw [depth,show (920 : BitVec 64) = BitVec.ofNat 64 (920-n)+BitVec.ofNat 64 n by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]; rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]
  have a := AtFrame.load v facts src remainderLoad (atS.atFrame ip depth) remainderRow
    (disp := 143) (offset := 777) (fun _ => rfl) rfl (by decide) (by decide)
  have b := AtFrame.load v facts src blocksLoad a blocksRow
    (disp := 176) (offset := 744) (fun _ => rfl) rfl (by decide) (by decide)
  have counted := countRows.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (tick := tick+2) ⟨b.paired,fun here => (b.position here).1⟩
  have atL : Covered v (tick+4) l := ⟨atS.1.trans load,counted.paired⟩
  have marked := RegisterEffect.AtPC.stackMoveWritable (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src markerStore (atL.atPC ipL) markerRow rfl (offset := 920-(80+rem)) (by
      intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans atL.1)
      apply Eq.trans _ (markAddr.trans (stackSlot _ (by omega)))
      change (stackPtr l + (l.regValue .r15 <<< (0 : Nat)) + 80) = InnerPadding.markerAddress l
      simp only [BitVec.shiftLeft_zero,BitVec.add_assoc,InnerPadding.markerAddress,rspOf,Operand.read_reg64]
      rfl)
    (stack_writable1 wrap.stack (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 (fun _ h => h) (by change 920-(80+rem) ≤ 2648; omega))
    (by change 920-(80+rem) ≤ 2648; omega) (by change 1 ≤ _; omega)
  have argsAt := fillArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src marked
  have atM : Covered v (tick+9) m := ⟨atL.1.trans mark,argsAt.paired⟩
  have slot : pushAddr m = stackPtr initial-928 := by change stackPtr m-8 = _; rw [spM,depth,BitVec.sub_sub]; rfl
  obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x2000f985,0xff19ad,0x2000dd10⟩) (by decide)
  obtain ⟨called,_⟩ := memoryCalledAt (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (atM.atPC ipM) reg word atM.1 write (depth := 928) slot
    (fun a hit => stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 928) (bytes := 8) (by decide) (by decide) (slot ▸ hit))
  have returned := memsetPrefix (w := .expand) (by decide) rfl v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src pre (by rw [zero]; rfl) len (by omega) (atM.1.trans one) (depth := 920)
    (by rw [spC,spM,depth,BitVec.sub_sub]; rfl) (by decide) (by
      intro a hit
      change (Component.mem (c.regValue .rdi) _).Covers a at hit
      rw [dst,spM,stackSlot _ (by omega)] at hit
      exact stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 920-(80+(rem+1))) (bytes := 64-(rem+1))
        (by change 920-(80+(rem+1)) ≤ 2648; omega) (by omega) hit) called
  let j := tick+9+1+Common.Memory.memsetSteps c (64-(rem+1))
  have atF : Covered v j f := ⟨(atM.1.trans one).trans fill,returned.paired⟩
  have cmp : RegisterEffect.Registered HkdfBody.table 0x2000f98b 0x2000f98f (.write (fun _ => True)) := by check_register_row
  have tested := (atF.atPC ipF).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src cmp (after := GuardOp.live) (fun _ _ => trivial)
  have jump : GuardOp.Registered HkdfBody.table 0x2000f98f (.branch (.conditional 7) 6 ((0xfffff98b : BitVec 32).signExtend 64)) :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  exact ⟨j+2,atF.1.trans branch,branchPrefix v facts src tested jump⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
