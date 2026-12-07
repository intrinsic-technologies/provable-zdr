import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Info.Exit
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandDescriptorHead

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Advance one descriptor by sixteen bytes. Both paths branch on the table end.
The compressed path takes a fourth instruction when it exits the loop. -/
theorem nextDescriptor {e : Edge} {h ret state initial args tick c s key length}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (covered : Covered v tick s)
    (stack : stackPtr s = stackPtr initial-920) (pre : BodyPre c (returnBoundary initial) key length)
    (pos : 0 < length) (limit : length ≤ 8160) (saved : SavedFrame c s (returnBoundary initial) length)
    (short : Bool) (pc : s.RIP = if short then 0x2000f70f else 0x2000f7de) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ Covered v (tick+fuel) t ∧
      SavedFrame c t (returnBoundary initial) length ∧
      t.RIP = (if s.regValue .r13 + 16 = slot s 440 then 0x2000f8a0 else 0x2000f721) ∧
      t.regValue .r13 = s.regValue .r13 + 16 ∧ AgreesExcept [.reg 13,.flags,.rip] s t ∧ t.external = s.external := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  obtain ⟨fuel,t,run,sv,ip,cursor,kept,mem,count⟩ := Info.advanceDescriptorObserved pre pos limit saved short pc
  refine ⟨fuel,t,run,⟨covered.1.trans run,?_⟩,sv,ip,cursor,kept,mem⟩
  let site : DescriptorCompare := if short then .shortCursor else .compressedCursor
  let atAdd : BitVec 64 := if short then 0x2000f70f else 0x2000f7de
  let loc (j : Nat) (addr : BitVec 64) := StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after j GuardOp.live addr 920
  have start : loc tick atAdd := by
    refine ⟨covered.2,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans covered.1)
    exact ⟨pc,stack⟩
  have row : RegisterEffect.Registered HkdfBody.table atAdd site.pc (.write (fun _ => True)) := by
    cases short <;> check_register_row
  have add := (covered.atPC (show s.RIP = atAdd from pc)).step (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src row (after := GuardOp.live) (fun _ _ => trivial)
  have keep : RegisterEffect.PreservesStack HkdfBody.table atAdd := by
    cases short <;> exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have cmp := site.atDepth v facts src (RegisterEffect.AtPC.withStack src start add keep)
  let code : GuardOp := if short then .branch (.conditional 4) 6 0x17f else .branch (.conditional 5) 6 0xffffffffffffff31
  have branch : GuardOp.Registered HkdfBody.table (site.pc+BitVec.ofNat 64 site.length) code := by
    cases short <;> exact GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have three := branchPrefix v facts src (tick := tick+2) ⟨cmp.paired,fun h => (cmp.position h).1⟩ branch
  rcases count with rfl | ⟨_,rfl,u,threeSteps,ipU⟩
  · exact three
  · have atJump : Covered v (tick+3) u := ⟨covered.1.trans threeSteps,three⟩
    have jump : GuardOp.Registered HkdfBody.table 0x2000f7f0 (.branch .jump 5 0xab) :=
      GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
    exact branchPrefix v facts src (atJump.atPC ipU) jump

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
