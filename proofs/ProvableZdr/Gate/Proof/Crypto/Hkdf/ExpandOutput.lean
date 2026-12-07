import Hkdf.Proofs.NewExpand.Expand.Positive.Copy
import Hkdf.Proofs.ExpandFromPrk.BodyPre
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandStackCalls
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandDescriptorHead
import ProvableZdr.Gate.Proof.Crypto.Hkdf.RegisteredBlocks
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.Proof.Crypto.Hkdf.StackBlock
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem copyArgs : RegisterEffect.Sequence HkdfBody.table 3 0x2000f53c GuardOp.live 0x2000f545 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f53f) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f542) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem called : RegisterCall.Registered 0x2000f545 0x2000f548 12 := StackRow.register rfl rfl rfl

private theorem savedRows (pc) (member : pc ∈ saveRunRows.map _root_.Crypto.BlockRow.pc) :
    StackBlockRow HkdfBody.table 48 pc := by
  change pc ∈ [0x2000f548, 0x2000f54d, 0x2000f552, 0x2000f55a, 0x2000f55d, 0x2000f561, 0x2000f566, 0x2000f56a, 0x2000f56f, 0x2000f573, 0x2000f575, 0x2000f578] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000f548,5,.sib 4 none 0 (.d8 16),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 16 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000f54d,5,.sib 4 none 0 (.d8 24),64,1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 24 (by decide) (fun _ => rfl)
  · exact .registers (next := 0x2000f55a) (action := .keep) (by check_register_row) (fun _ h => h)
  · obtain ⟨x,value,row,ip,op⟩ := registeredMove (pc := 0x2000f55a) (by decide)
    exact .move x value row ip op
  · obtain ⟨x,value,row,ip,op⟩ := registeredMove (pc := 0x2000f55d) (by decide)
    exact .move x value row ip op
  · exact .load ⟨0x2000f561,5,.sib 4 none 0 (.d8 32),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 32 (by decide) (fun _ => rfl)
  · obtain ⟨x,value,row,ip,op⟩ := registeredMove (pc := 0x2000f566) (by decide)
    exact .move x value row ip op
  · exact .load ⟨0x2000f56a,5,.sib 4 none 0 (.d8 40),64,0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 40 (by decide) (fun _ => rfl)
  · obtain ⟨x,value,row,ip,op⟩ := registeredMove (pc := 0x2000f56f) (by decide)
    exact .move x value row ip op
  · exact .registers (next := 0x2000f575) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .registers (next := 0x2000f578) (action := .keep) (by check_register_row) (fun _ h => h)
  · exact .load ⟨0x2000f578,5,.sib 4 none 0 (.d8 8),64,5⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 8 (by decide) (fun _ => rfl)

private theorem savedStack (pc) (member : pc ∈ saveRunRows.map _root_.Crypto.BlockRow.pc) :
    RegisterEffect.PreservesStack HkdfBody.table pc := by
  change pc ∈ [0x2000f548, 0x2000f54d, 0x2000f552, 0x2000f55a, 0x2000f55d, 0x2000f561, 0x2000f566, 0x2000f56a, 0x2000f56f, 0x2000f573, 0x2000f575, 0x2000f578] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

private theorem outputBound {e : Edge} {h ret state initial args c} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (core : ExpandFromPrk.ReadyBody initial c args.prk)
    (pos : 0 < args.length) (bound : args.length ≤ 32) :
    ∀ a, (Component.mem (c.regValue .rcx) args.length).Covers a → callFrame .expand e a.toNat := by
  obtain ⟨_,valid⟩ := facts.valid
  have low : (initial.regValue .r8).toNat + args.length < 2^32 :=
    (valid.outputInMemoryIfWritten (Nat.le_of_eq facts.observed.2.1.symm) pos (by omega)).1
  have point : e.after.RIP.toNat ≠ 0x20001420 := by
    have ip : e.after.RIP.toNat = 0x20001220 := facts.entry
    omega
  have out : CryptoImage.hkdf.output e.after = ((initial.regValue .r8).toNat,args.length) := by
    simp only [CryptoImage.output,if_neg point,← v.registers,valid.outputLengthArgumentMatchesLength]
  rintro a ⟨j,hj,rfl⟩
  apply Or.inl
  change inRange (CryptoImage.hkdf.output e.after) _
  rw [out,core.output]
  change _ ≤ (initial.regValue .r8+BitVec.ofNat 64 j).toNat ∧
    (initial.regValue .r8+BitVec.ofNat 64 j).toNat < (initial.regValue .r8).toNat+args.length
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
  omega

/-- The one output round copies its digest prefix to the caller, saves all 32 bytes locally and takes the exit branch. -/
noncomputable def outputReplay {e : Edge} {h ret state initial args c} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (core : ExpandFromPrk.ReadyBody initial c args.prk)
    (positive : 0 < args.length) (size : args.length ≤ 32) :
    OutputReplay c (returnBoundary initial) args.length 0 (fun t => ∃ j, Covered v j t) := by
  refine ⟨_,(HkdfRows.NewExpand.Expand.saveRunRows_registered).restrict,?_,?_⟩
  · rintro s u t ⟨j,atS⟩ ip sp three ipU spU target observed
    obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
    obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint execution
    have stack : stackPtr s = stackPtr initial-920 := by rw [sp,core.rsp,BitVec.sub_sub]; rfl
    have setup : Covered v (j+3) u := ⟨atS.1.trans three,(copyArgs.run (w := .expand) (by decide) v
      facts.reached facts.endpoint facts.call facts.machine facts.valid facts.footprint src (atS.atPC ip)).paired⟩
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.min_eq_left size,show BitVec.ofNat 64 0 = 0 from rfl,BitVec.add_zero] at observed
    apply copyObserved v facts setup ipU called target (depth := 920) (spU.trans stack) (by decide) observed (by omega)
    · have read : stackPtr s+16 = stackPtr initial-904 := by rw [stack]; bv_omega
      rw [read]
      exact stackWatch v facts src (off := 904) (by decide) (by omega)
    · simpa using (outputBound v facts core positive size)
  · rintro s u t ⟨j,atS⟩ ip sp twelve ipU two trace
    obtain ⟨_,wrap⟩ := facts.valid
    obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
    obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint execution
    have stack : stackPtr s = stackPtr initial-920 := by rw [sp,core.rsp,BitVec.sub_sub]; rfl
    have atU : Covered v (j+12) u := by
      refine ⟨atS.1.trans twelve,?_⟩
      apply stackBlockPrefix (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
        facts.valid facts.footprint src saveRunRows savedRows savedStack atS.1 _ (depth := 920) stack (by decide) (by decide) atS.2
      apply trace.mono
      rintro a ⟨w,mem,hit⟩
      have m : w.component ∈ (saveEffect s).components := by
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,mem,rfl⟩))
      obtain ⟨i,hi,eq⟩ := saves_in_digest m hit
      apply stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := 464) (bytes := 32) (by decide) (by decide)
      refine ⟨i,hi,?_⟩
      change a = stackPtr initial-464+BitVec.ofNat 64 i
      change a = stackPtr s+456+BitVec.ofNat 64 i at eq
      rw [eq,stack]; bv_omega
    have test := (atU.atPC ipU).step (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src (next := 0x2000f580) (action := .write GuardOp.live) (after := GuardOp.live)
      (by check_register_row) (fun _ h => h)
    have branch : GuardOp.Registered HkdfBody.table 0x2000f580 (.branch (.conditional 4) 6 ((0xfffffd0a : BitVec 32).signExtend 64)) :=
      GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
    exact ⟨j+14,atU.1.trans two,branchPrefix v facts src test branch⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
