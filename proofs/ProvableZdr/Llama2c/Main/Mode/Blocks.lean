import ProvableZdr.Llama2c.Main.Flags
import ProvableZdr.Llama2c.Img.Evals4

namespace ProvableZdr.Llama2c.Main.Mode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

inductive Test where | generate | chat

namespace Test

def literal : Test → BitVec 64 | .generate => 0x4130ed | .chat => 0x413104
def bytes : Test → List UInt8 | .generate => "generate".toUTF8.toList | .chat => "chat".toUTF8.toList
def matched : Test → Nat | .generate => 0 | .chat => 4
def difference : Test → BitVec 32 | .generate => 0xfffffffc | .chat => 0
def label : Test → Nat | .generate => 21 | .chat => 23
def result : Test → Nat | .generate => 22 | .chat => 24
def next : Test → Nat | .generate => 23 | .chat => 25
def pc : Test → BitVec 64 | .generate => 0x401252 | .chat => 0x401269
def probabilities (test : Test) (v : Regs) := match test with | .generate => word v 0 | .chat => word v 13
noncomputable def body : Test → Body KernelData | .generate => b21 Img.place_main | .chat => b23 Img.place_main
noncomputable def resultBody : Test → Body KernelData | .generate => b22 Img.place_main | .chat => b24 Img.place_main
noncomputable def nextBody : Test → Body KernelData | .generate => b23 Img.place_main | .chat => b25 Img.place_main

end Test

/-- All addresses and terminators of the two comparison strings in the frozen ELF. -/
theorem stringsLinked (test : Test) {i : Nat} (h : i < (test.bytes ++ [0]).length) :
    BitVec.ofNat 8 (elfBytes.readLE (test.literal.toNat-0x400000+i) 1) = (test.bytes++[0])[i].toBitVec := by
  revert i
  cases test <;> decide +kernel

theorem returnsLinked : Img.place_main.pc code 100 = Test.generate.pc ∧ Img.place_main.pc code 105 = Test.chat.pc := by
  constructor <;> decide +kernel

/-- R13 holds main's saved sampler allocation. The first comparison copies
it from RAX, and the second retains it. -/
structure Saved (v w : Regs) (probabilities : BitVec 64) : Prop where
  bx : word w 3 = word v 3
  bp : word w 5 = word v 5
  r12 : word w 12 = word v 12
  r13 : word w 13 = probabilities
  r14 : word w 14 = word v 14
  r15 : word w 15 = word v 15
  ctrl : savedControls w = savedControls v

theorem Saved.afterCall {v a w p} (h : Saved v a p) (kept : CalleeSavedKept a w) : Saved v w p :=
  ⟨kept.1.trans h.bx,kept.2.1.trans h.bp,kept.2.2.1.trans h.r12,kept.2.2.2.1.trans h.r13,
   kept.2.2.2.2.1.trans h.r14,kept.2.2.2.2.2.1.trans h.r15,kept.2.2.2.2.2.2.trans h.ctrl⟩

theorem call (test : Test) (v : Regs) (m : KernelData) (mode : BitVec 64)
    (read : Readable m (Value.get 64 v[4]+8) 8) (pointer : memLoad m (Value.get 64 v[4]+8) 64 = mode)
    (write : Writable Img.image.code m (Value.get 64 v[4]-8) 8) :
    ∃ a, (block test.label test.body v m).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "strcmp" a (memStore m (word v 4-8) test.pc)
        [.call "main" test.result (some ⟨64,test.pc⟩)]) ∧
      word a 7 = mode ∧ word a 6 = test.literal ∧ word a 4 = word v 4-8 ∧ Saved v a (test.probabilities v) := by
  cases test <;> unfold block Test.label Test.body Test.result Test.literal Test.probabilities
  all_goals
    rw [Thread.blockStep_enter lookup]
    first | rw [b21_eval] | rw [b23_eval]
    dsimp only
    rw [ite_eq_left read,ite_eq_left write,pointer,Thread.transfer_call_fn]
    first | rw [returnsLinked.1] | rw [returnsLinked.2]
    refine ⟨?_,?move,?_,?_,?_,?_⟩
    case move => rfl
    all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resultBlock (test : Test) (v : Regs) (m : KernelData) (eax : word v 0 = test.difference.setWidth 64) :
    ∃ w, StepsLe Img.image 2 (block test.result test.resultBody v m) (block test.next test.nextBody w m) ∧ Keep v w := by
  change Value.get 64 v[0] = _ at eax
  obtain ⟨w,step,keep⟩ : ∃ w, (block test.result test.resultBody v m).blockStep Img.image =
      .next (block test.next test.nextBody w m) ∧ Keep v w := by
    cases test <;> unfold block Test.result Test.resultBody Test.next Test.nextBody
    all_goals
      rw [Thread.blockStep_enter lookup]
      first | rw [b22_eval] | rw [b24_eval]
      rw [eax]
      rw [ite_eq_right (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?move,?_⟩
      case move => rfl
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by cases test <;> decide : max 1 (counts test.result).length ≤ 2),keep⟩

end ProvableZdr.Llama2c.Main.Mode
