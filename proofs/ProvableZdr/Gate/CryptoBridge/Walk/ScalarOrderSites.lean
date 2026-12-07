import ProvableZdr.Gate.CryptoBridge.Walk.StackRegisterBlock
import ProvableZdr.Gate.CryptoBridge.Walk.StackSubtract
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

abbrev orderBorrowStore (pc : BitVec 64) (reg : BitVec 5) : ScalarStore :=
  ⟨pc,4,.sib 4 none 0 .none,64,.move (.reg reg)⟩

abbrev orderBorrowLoad (pc : BitVec 64) (bits : Nat) (reg : BitVec 5) : ScalarLoad :=
  ⟨pc,4,.sib 4 none 0 .none,bits,reg⟩

/-- Both scalar wrappers contain this 159-byte comparison. Each field checks
the decoded row at the appropriate release address, including its evaluated writes. -/
structure ScalarOrderSites {text} (body : BodyTable text) (pc : BitVec 64) : Prop where
  low : RegisterEffect.DeadBlock body 6 pc (pc + 0x1a)
  saveLow : (orderBorrowStore (pc + 0x1a) 1).Registered body ∧ RegisterEffect.PreservesStack body (pc + 0x1a)
  clear : RegisterEffect.DeadBlock body 3 (pc + 0x1e) (pc + 0x25)
  subtractSecond : StackSubtract.Registered body (pc + 0x25) 2
  second : RegisterEffect.DeadBlock body 8 (pc + 0x29) (pc + 0x4a)
  saveSecond : (orderBorrowStore (pc + 0x4a) 2).Registered body ∧ RegisterEffect.PreservesStack body (pc + 0x4a)
  loadSecond : (orderBorrowLoad (pc + 0x4e) 64 2).Registered body
  third : RegisterEffect.DeadBlock body 7 (pc + 0x52) (pc + 0x69)
  saveThird : (orderBorrowStore (pc + 0x69) 6).Registered body ∧ RegisterEffect.PreservesStack body (pc + 0x69)
  subtractHigh : StackSubtract.Registered body (pc + 0x6d) 1
  high : RegisterEffect.DeadBlock body 8 (pc + 0x71) (pc + 0x92)
  saveHigh : (orderBorrowStore (pc + 0x92) 6).Registered body ∧ RegisterEffect.PreservesStack body (pc + 0x92)
  loadHigh : (orderBorrowLoad (pc + 0x96) 8 0).Registered body
  mask : RegisterEffect.Registered body (pc + 0x9a) (pc + 0x9c) (.write GuardOp.live)
  result : RegisterEffect.Registered body (pc + 0x9c) (pc + 0x9f) .keep

set_option hygiene false in
local macro "order_dead_row" : tactic =>
  `(tactic| rcases site with rfl | rfl <;>
    exact RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)

theorem scalarOrderSites {pc : BitVec 64} (site : pc = 0x101b01 ∨ pc = 0x101e54) :
    ScalarOrderSites table pc := by
  constructor
  · apply RegisterEffect.DeadBlock.cons (next := (pc + 0xa)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0xd)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x10)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x13)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x16)) (by order_dead_row)
    exact .last (by order_dead_row)
  · rcases site with rfl | rfl <;> exact ⟨ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl,_,rfl,fun _ => of_decide_eq_true rfl⟩
  · apply RegisterEffect.DeadBlock.cons (next := (pc + 0x21)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x23)) (by order_dead_row)
    exact .last (by order_dead_row)
  · rcases site with rfl | rfl <;> exact StackRow.register rfl rfl rfl
  · apply RegisterEffect.DeadBlock.cons (next := (pc + 0x2d)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x37)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x3a)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x3d)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x40)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x43)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x46)) (by order_dead_row)
    exact .last (by order_dead_row)
  · rcases site with rfl | rfl <;> exact ⟨ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl,_,rfl,fun _ => of_decide_eq_true rfl⟩
  · rcases site with rfl | rfl <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · apply RegisterEffect.DeadBlock.cons (next := (pc + 0x55)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x59)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x5c)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x5f)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x62)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x65)) (by order_dead_row)
    exact .last (by order_dead_row)
  · rcases site with rfl | rfl <;> exact ⟨ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl,_,rfl,fun _ => of_decide_eq_true rfl⟩
  · rcases site with rfl | rfl <;> exact StackRow.register rfl rfl rfl
  · apply RegisterEffect.DeadBlock.cons (next := (pc + 0x75)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x78)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x7b)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x85)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x88)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x8b)) (by order_dead_row)
    apply RegisterEffect.DeadBlock.cons (next := (pc + 0x8e)) (by order_dead_row)
    exact .last (by order_dead_row)
  · rcases site with rfl | rfl <;> exact ⟨ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl,_,rfl,fun _ => of_decide_eq_true rfl⟩
  · rcases site with rfl | rfl <;> exact ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl
  · rcases site with rfl | rfl <;> check_register_row
  · rcases site with rfl | rfl <;> check_register_row

end ProvableZdr.Gate.CryptoBridge.P256Body
