import ProvableZdr.Gate.Contracts.Wire.Readback

namespace ProvableZdr.Gate.Proof.GateCase
open LinuxUser X86 X86Proofs X86.UserProcess

inductive MainRipStore where
  | at400adb
  | at400ae2
  | at400ae9
  | at400af4
  | at400aff
  | at400b0a
  | at400b15
  | at400b20
  | at400b2a
  | at400b35
  | at400b40
  | at400b4b
  | at400b56
  | at400d56
  | at400d64
  | at400fa2
  | at400ff3
  | at400ff9
  | at401061
  | at401150

def MainRipStore.pc : MainRipStore → BitVec 64
  | .at400adb => 0x400adb
  | .at400ae2 => 0x400ae2
  | .at400ae9 => 0x400ae9
  | .at400af4 => 0x400af4
  | .at400aff => 0x400aff
  | .at400b0a => 0x400b0a
  | .at400b15 => 0x400b15
  | .at400b20 => 0x400b20
  | .at400b2a => 0x400b2a
  | .at400b35 => 0x400b35
  | .at400b40 => 0x400b40
  | .at400b4b => 0x400b4b
  | .at400b56 => 0x400b56
  | .at400d56 => 0x400d56
  | .at400d64 => 0x400d64
  | .at400fa2 => 0x400fa2
  | .at400ff3 => 0x400ff3
  | .at400ff9 => 0x400ff9
  | .at401061 => 0x401061
  | .at401150 => 0x401150

def MainRipStore.address : MainRipStore → BitVec 64
  | .at400adb => 0x44e008
  | .at400ae2 => 0x44e010
  | .at400ae9 => 0x44e018
  | .at400af4 => 0x44e020
  | .at400aff => 0x44e028
  | .at400b0a => 0x44e030
  | .at400b15 => 0x44e038
  | .at400b20 => 0x5510dc
  | .at400b2a => 0x451080
  | .at400b35 => 0x451088
  | .at400b40 => 0x451090
  | .at400b4b => 0x451098
  | .at400b56 => 0x44e001
  | .at400d56 => 0x5510e1
  | .at400d64 => 0x5510e5
  | .at400fa2 => 0x5510d0
  | .at400ff3 => 0x5510dc
  | .at400ff9 => 0x5510e0
  | .at401061 => 0x5510e1
  | .at401150 => 0x5510e1

def MainRipStore.width : MainRipStore → Nat
  | .at400adb => 64
  | .at400ae2 => 64
  | .at400ae9 => 64
  | .at400af4 => 64
  | .at400aff => 64
  | .at400b0a => 64
  | .at400b15 => 64
  | .at400b20 => 32
  | .at400b2a => 64
  | .at400b35 => 64
  | .at400b40 => 64
  | .at400b4b => 64
  | .at400b56 => 8
  | .at400d56 => 32
  | .at400d64 => 32
  | .at400fa2 => 64
  | .at400ff3 => 32
  | .at400ff9 => 8
  | .at401061 => 64
  | .at401150 => 64

noncomputable def MainRipStore.location : MainRipStore → Control.Location
  | .at400adb => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,85,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400ae2 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,86,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400ae9 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,87,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400af4 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,88,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400aff => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,89,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b0a => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,90,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b15 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,91,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b20 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,92,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b2a => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,93,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b35 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,94,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b40 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,95,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b4b => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,96,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400b56 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,30,97,Img.Fn.f_400980.b30 Img.place_f_400980⟩
  | .at400d56 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,76,204,Img.Fn.f_400980.b76 Img.place_f_400980⟩
  | .at400d64 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,76,207,Img.Fn.f_400980.b76 Img.place_f_400980⟩
  | .at400fa2 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,114,334,Img.Fn.f_400980.b114 Img.place_f_400980⟩
  | .at400ff3 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,121,350,Img.Fn.f_400980.b121 Img.place_f_400980⟩
  | .at400ff9 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,121,351,Img.Fn.f_400980.b121 Img.place_f_400980⟩
  | .at401061 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,128,378,Img.Fn.f_400980.b128 Img.place_f_400980⟩
  | .at401150 => ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,139,435,Img.Fn.f_400980.b139 Img.place_f_400980⟩

theorem MainRipStore.located (row : MainRipStore) : Control.locate row.pc = some row.location := by
  cases row <;> kernel_rfl

theorem MainRipStore.word (row : MainRipStore) (s inputs : KernelState) :
    ∃ value : BitVec row.width,
      (applyWrites s (writesAt row.pc inputs row.location.body)).external =
        memStore s.external row.address value := by
  cases row with
  | at400adb => exact ⟨(Operand.reg 14 : Operand 64).read inputs, by kernel_rfl⟩
  | at400ae2 => exact ⟨(Operand.reg 2 : Operand 64).read inputs, by kernel_rfl⟩
  | at400ae9 => exact ⟨(0x407105 : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400af4 => exact ⟨(0xfffe : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400aff => exact ⟨(0xfffe : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b0a => exact ⟨(0x79ff4 : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b15 => exact ⟨(0x7a1e8 : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b20 => exact ⟨0xffffffff, by kernel_rfl⟩
  | at400b2a => exact ⟨(0xffffffff : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b35 => exact ⟨(0xffffffff : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b40 => exact ⟨(0xffffffff : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b4b => exact ⟨(0x0 : BitVec 32).signExtend 64, by kernel_rfl⟩
  | at400b56 => exact ⟨0x1, by kernel_rfl⟩
  | at400d56 => exact ⟨0x8131475a, by kernel_rfl⟩
  | at400d64 => exact ⟨(Operand.reg 1 : Operand 32).read inputs, by kernel_rfl⟩
  | at400fa2 => exact ⟨(Operand.reg 0 : Operand 64).read inputs, by kernel_rfl⟩
  | at400ff3 => exact ⟨(Operand.reg 0 : Operand 32).read inputs, by kernel_rfl⟩
  | at400ff9 => exact ⟨0x2, by kernel_rfl⟩
  | at401061 => exact ⟨(Operand.reg 0 : Operand 64).read inputs, by kernel_rfl⟩
  | at401150 => exact ⟨(Operand.reg 0 : Operand 64).read inputs, by kernel_rfl⟩

end ProvableZdr.Gate.Proof.GateCase
