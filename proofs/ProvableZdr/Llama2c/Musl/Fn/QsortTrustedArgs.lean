import ProvableZdr.Llama2c.Musl.Fn.QsortRepairRun

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def trustedOff (right : Bool) := if right then 1360 else 1376
def trustedPC (right : Bool) : BitVec 64 := if right then 0x41090e else 0x4108ca
def trustedResume (right : Bool) := if right then 27 else 25

def trustedArgs (c : Call) (mask off : Nat) : List StackStore :=
  [⟨1448,64,BitVec.ofNat 64 mask⟩,⟨1456,64,0⟩,⟨off+16,64,(header c).sp+64⟩,⟨off+8,64,1⟩]

def trustedStores (c : Call) (mask : Nat) (right : Bool) : List StackStore :=
  trustedArgs c mask (trustedOff right)++[⟨trustedOff right,64,trustedPC right⟩]

def trustedMem (c : Call) (mask : Nat) (right : Bool) (m : KernelData) := StackStore.run c (trustedStores c mask right) m

theorem trustedState {c keys L src m} (s : Stack c) (st : ArrayState c keys L m src) (mask right) :
    ArrayState c keys L (trustedMem c mask right m) src := by
  apply stackArgs s st; cases right <;> simp [trustedStores,trustedArgs,trustedOff,argSlot]

theorem trustedInputs {c m W} (stk : Stack c) (frame : KeptBytes c.mem m W) (loc : Locals c m) (mask off : Nat)
    (lo : 1360≤off) (hi : off≤1376) :
    let mid := StackStore.run c (trustedArgs c mask off) m
    memLoad mid (stackAt c 1408) 64=0x40c08c ∧ memLoad mid (stackAt c 1416) 64=0x401560 ∧
    memLoad mid (stackAt c 1424) 64=stackAt c 1448 := by
  have same (o : Nat) (lb : 1408≤o) (ub : o≤1424) :
      memLoad (StackStore.run c (trustedArgs c mask off) m) (stackAt c o) 64=memLoad m (stackAt c o) 64 := by
    rw [StackStore.load stk frame o 64 (by omega) (by omega) _ (by
      simp [trustedArgs,StackStore.valid,StackStore.compatible] <;> omega)]
    simp [trustedArgs,StackStore.value,show 1448≠o by omega,show 1456≠o by omega,
      show off+16≠o by omega,show off+8≠o by omega]
  dsimp only
  rw [same 1408 (by decide) (by decide),same 1416 (by decide) (by decide),same 1424 (by decide) (by decide)]
  rw [←show (header c).sp+8=stackAt c 1408 from headerAt c 8,←show (header c).sp+16=stackAt c 1416 from headerAt c 16,
    ←show (header c).sp+24=stackAt c 1424 from headerAt c 24,←show (header c).sp+48=stackAt c 1448 from headerAt c 48]
  exact ⟨loc.fixed.comparator.2,loc.fixed.context.2,loc.maskPtr⟩

theorem trustedWords {c m W} (stk : Stack c) (before : KeptBytes c.mem m W) (mask : Nat) (right : Bool) :
    Pushed c (trustedOff right) mask true (trustedPC right) (trustedMem c mask right m) := by
  cases right <;> constructor
  all_goals
    change memLoad (StackStore.run c _ m) _ _=_
    try rw [←StackStore.lowDword]
    first
    | rw [StackStore.load stk before _ _ (by decide) (by decide) _ (by
        simp [trustedStores,trustedArgs,trustedOff,StackStore.valid,StackStore.compatible])]
      rfl
    | apply (StackStore.load stk before _ _ (by decide) (by decide) _ (by
        simp [trustedStores,trustedArgs,trustedOff,StackStore.valid,StackStore.compatible])).trans
      rfl

end ProvableZdr.Llama2c.Qsort
