import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import ProvableZdr.Gate.Contracts.CallSetup.StoreBytes
import ProvableZdr.Gate.CryptoBridge.KernelFrame
import ProvableZdr.Gate.Proof.SegmentLayout
import ProvableZdr.Gate.Img.Image

/-! # Table-driven x86 instruction decoder & step engine for the LOAD receive site

Every non-call, non-jump, non-ret, non-memcpy instruction in the LOAD arm (`0x400fb8..0x401000`,
`0x401dc5..0x405ce5`, and `drop_glue` `0x4065d0..0x4066c6`) is one of 36 `LoadOp` constructors.
`checkLoadInsn` checks the exact bytes against `Img.textSection.bytes`, and `LoadOp.step` turns
any checked entry into an exact `Engine.step` postcondition without generating per-instruction
boilerplate. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

/-! ### Computable validity helpers -/

def addrModeValidB : AddrMode → Bool
  | .base b d => decide (regLow b ≠ 4) && (!(decide (d = .none)) || decide (regLow b ≠ 5))
  | .sib b i _ d => decide (i ≠ some 4) && (!(decide (d = .none)) || decide (regLow b ≠ 5))
  | .rip _ => true
  | .abs i _ _ => decide (i ≠ some 4)

theorem addrModeValid_of_B {am : AddrMode} (h : addrModeValidB am = true) : am.Valid := by
  cases am with
  | base b d =>
    simp only [addrModeValidB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    exact ⟨h.1, fun hd => h.2.elim (fun hn => (hn hd).elim) id⟩
  | sib b i s d =>
    simp only [addrModeValidB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    exact ⟨h.1, fun hd => h.2.elim (fun hn => (hn hd).elim) id⟩
  | rip d => trivial
  | abs i s d =>
    simpa [addrModeValidB, AddrMode.Valid] using h

def isRexB (rex : UInt8) : Bool := 0x40 ≤ rex.toNat && rex.toNat ≤ 0x4f
def isRexWB (rex : UInt8) : Bool := 0x48 ≤ rex.toNat && rex.toNat ≤ 0x4f
def isRexNoWB (rex : UInt8) : Bool := 0x40 ≤ rex.toNat && rex.toNat ≤ 0x47
def isMovImmOpB (op : UInt8) : Bool := 0xb8 ≤ op.toNat && op.toNat ≤ 0xbf
def isMovR8LowB (op : UInt8) : Bool := 0xb0 ≤ op.toNat && op.toNat ≤ 0xb3
def isMovR8OpB (op : UInt8) : Bool := 0xb0 ≤ op.toNat && op.toNat ≤ 0xb7

theorem rexW_of_B {r : UInt8} (h : isRexWB r = true) : RexWPrefix r.toBitVec := by
  have h1 : 0x48 ≤ r.toNat ∧ r.toNat ≤ 0x4f := by simpa [isRexWB] using h
  have : r.toNat = 0x48 ∨ r.toNat = 0x49 ∨ r.toNat = 0x4a ∨ r.toNat = 0x4b ∨
         r.toNat = 0x4c ∨ r.toNat = 0x4d ∨ r.toNat = 0x4e ∨ r.toNat = 0x4f := by omega
  rcases this with hn | hn | hn | hn | hn | hn | hn | hn <;>
    simp [RexWPrefix, ← BitVec.toNat_inj, hn]

theorem rexNoW_of_B {r : UInt8} (h : isRexNoWB r = true) : RexNoWPrefix r.toBitVec := by
  have h1 : 0x40 ≤ r.toNat ∧ r.toNat ≤ 0x47 := by simpa [isRexNoWB] using h
  have : r.toNat = 0x40 ∨ r.toNat = 0x41 ∨ r.toNat = 0x42 ∨ r.toNat = 0x43 ∨
         r.toNat = 0x44 ∨ r.toNat = 0x45 ∨ r.toNat = 0x46 ∨ r.toNat = 0x47 := by omega
  rcases this with hn | hn | hn | hn | hn | hn | hn | hn <;>
    simp [RexNoWPrefix, ← BitVec.toNat_inj, hn]

theorem rex_of_B {r : UInt8} (h : isRexB r = true) : RexPrefix r.toBitVec := by
  have h1 : 0x40 ≤ r.toNat ∧ r.toNat ≤ 0x4f := by simpa [isRexB] using h
  by_cases hw : r.toNat ≤ 0x47
  · exact (rexNoW_of_B (by simp [isRexNoWB, h1.1, hw])).rexPrefix
  · exact (rexW_of_B (by simp [isRexWB, h1.2]; omega)).rexPrefix

theorem movImmOp_of_B {op : UInt8} (h : isMovImmOpB op = true) : MovImmOpcode op := by
  have h1 : 0xb8 ≤ op.toNat ∧ op.toNat ≤ 0xbf := by simpa [isMovImmOpB] using h
  have : op.toNat = 0xb8 ∨ op.toNat = 0xb9 ∨ op.toNat = 0xba ∨ op.toNat = 0xbb ∨
         op.toNat = 0xbc ∨ op.toNat = 0xbd ∨ op.toNat = 0xbe ∨ op.toNat = 0xbf := by omega
  rcases this with hn | hn | hn | hn | hn | hn | hn | hn <;>
    simp [MovImmOpcode, ← UInt8.toNat_inj, hn]

theorem movR8Low_of_B {op : UInt8} (h : isMovR8LowB op = true) :
    op ∈ ([0xB0, 0xB1, 0xB2, 0xB3] : List UInt8) := by
  have h1 : 0xb0 ≤ op.toNat ∧ op.toNat ≤ 0xb3 := by simpa [isMovR8LowB] using h
  have : op.toNat = 0xb0 ∨ op.toNat = 0xb1 ∨ op.toNat = 0xb2 ∨ op.toNat = 0xb3 := by omega
  rcases this with hn | hn | hn | hn <;>
    simp [← UInt8.toNat_inj, hn]

theorem movR8Op_of_B {op : UInt8} (h : isMovR8OpB op = true) :
    op ∈ ([0xB0, 0xB1, 0xB2, 0xB3, 0xB4, 0xB5, 0xB6, 0xB7] : List UInt8) := by
  have h1 : 0xb0 ≤ op.toNat ∧ op.toNat ≤ 0xb7 := by simpa [isMovR8OpB] using h
  have : op.toNat = 0xb0 ∨ op.toNat = 0xb1 ∨ op.toNat = 0xb2 ∨ op.toNat = 0xb3 ∨
         op.toNat = 0xb4 ∨ op.toNat = 0xb5 ∨ op.toNat = 0xb6 ∨ op.toNat = 0xb7 := by omega
  rcases this with hn | hn | hn | hn | hn | hn | hn | hn <;>
    simp [← UInt8.toNat_inj, hn]

/-! ### Gate BSS DataReadable / DataWritable from `MachineControl` -/

theorem gateBss_accessible {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (access : Memory_Access_Type) (hacc : access = .Memory_Read ∨ access = .Memory_Write)
    {addr : BitVec 64} {len : Nat}
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + len ≤ 0x554728) :
    LinuxUserProofs.Accessible access s.external addr len := by
  intro j hj
  obtain ⟨ref, _, _⟩ := m.user active
  have found : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  let bss : LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have offset : addr.toNat + j - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  obtain ⟨space, mp, bp, vm, mapped, back, perms, _, _⟩ := m.images.segment member offset
  have eqAddr : bss.vaddr + (addr.toNat + j - 0x408000) = addr.toNat + j := by
    change 0x408000 + _ = _; omega
  rw [eqAddr] at mapped
  have curSp : LinuxUserProofs.Memory.space s.external = space := by
    unfold LinuxUserProofs.Memory.space
    simp only [KernelData.currentSpace?, KernelData.currentTask?, active.1, found,
      Option.bind_some, m.images.taskSpace ref.task found, vm, Option.getD_some]
  have hwrite : mp.permissions.write = true := by
    rw [perms]; simp [bss, LoadSegment.permissions, Loader.PF_W]
  have hkind : mp.kind = .privateAnonymous :=
    m.privateWrites.anonymous space vm _ mp mapped hwrite
  refine ⟨mp, by rw [curSp]; exact mapped, ?_⟩
  simp only [AddressSpace.Mapping.pagePermissions, back, hkind, perms]
  rcases hacc with rfl | rfl <;>
    simp [LinuxUser.Machine.Platform.access, bss, LoadSegment.permissions,
      AddressSpace.Permissions.allows, Loader.PF_R, Loader.PF_W, Loader.PF_X]

theorem dataReadable_of_bss {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (tsc : BitVec 64) (pf : Bool) (i : StepInputs)
    {addr : BitVec 64} {len : Nat}
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + len ≤ 0x554728) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    DataReadable (attemptState s i.bits) addr len := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  refine ⟨?_, ?_⟩
  · change addr.toNat + len ≤ LinuxUserProofs.Memory.userLimit
    unfold LinuxUserProofs.Memory.userLimit; omega
  · exact gateBss_accessible m active .Memory_Read (.inl rfl) lo hi

theorem dataWritable_of_bss {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (tsc : BitVec 64) (pf : Bool) (i : StepInputs)
    {addr : BitVec 64} {len : Nat}
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + len ≤ 0x554728) :
    letI : Bindings := Profile.bindings tsc
    letI : Translate_Linear_To_Physical.Semantics KernelData :=
      ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel tsc pf
    letI := dataModel tsc pf
    DataWritable (attemptState s i.bits) addr len := by
  letI : Bindings := Profile.bindings tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pf
  letI := dataModel tsc pf
  refine ⟨?_, ?_, trivial⟩
  · change addr.toNat + len ≤ LinuxUserProofs.Memory.userLimit
    unfold LinuxUserProofs.Memory.userLimit; omega
  · exact gateBss_accessible m active .Memory_Write (.inr rfl) lo hi

/-! ### The 36-constructor LOAD instruction AST -/

inductive LoadOp where
  | movM8Imm8 (am : AddrMode) (imm : BitVec 8)
  | movM16Imm16 (am : AddrMode) (imm : BitVec 16)
  | movM32Imm32 (am : AddrMode) (imm : BitVec 32)
  | movM64Imm32 (rex : UInt8) (am : AddrMode) (imm : BitVec 32)
  | movM8R8 (reg : BitVec 3) (am : AddrMode)
  | movM8R8Rex (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
  | movM32R32 (reg : BitVec 3) (am : AddrMode)
  | movM64R64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
  | movR64M64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
  | movR32M32 (reg : BitVec 3) (am : AddrMode)
  | movzxR32M8 (reg : BitVec 3) (am : AddrMode)
  | movzxR32M8Rex (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
  | leaR64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode)
  | movR64Imm32 (rex modrm : UInt8) (imm : BitVec 32)
  | movR32Imm32 (op : UInt8) (imm : BitVec 32)
  | movR32Imm32Rex (rex op : UInt8) (imm : BitVec 32)
  | movR8Imm8 (op : UInt8) (imm : BitVec 8)
  | movR8Imm8Rex (rex op : UInt8) (imm : BitVec 8)
  | movR64R64 (rex modrm : UInt8)
  | movR32R32Rex (rex modrm : UInt8)
  | xorR32R32 (modrm : UInt8)
  | xorR32R32Rex (rex modrm : UInt8)
  | testR32R32 (modrm : UInt8)
  | testR64R64 (rex modrm : UInt8)
  | testR8R8 (modrm : UInt8)
  | testR8R8Rex (rex modrm : UInt8)
  | setccR8 (cc : BitVec 4) (modrm : UInt8)
  | setccR8Rex (cc : BitVec 4) (rex modrm : UInt8)
  | orR8R8 (modrm : UInt8)
  | orR8R8Rex (rex modrm : UInt8)
  | cmpM8Imm8 (am : AddrMode) (imm : UInt8)
  | cmpM64Imm8 (rex : UInt8) (am : AddrMode) (imm : BitVec 8)
  | cmpAlImm8 (imm : BitVec 8)
  | cmpR8Imm8Rex (rex modrm : UInt8) (imm : BitVec 8)
  | cmpR64Imm8 (rex modrm : UInt8) (imm : BitVec 8)
  | cmpRaxImm32 (rex : UInt8) (imm : BitVec 32)
  deriving DecidableEq

def LoadOp.bytes : LoadOp → List UInt8
  | .movM8Imm8 am imm => 0xC6 :: am.modrm 0 :: (am.tail ++ immBytes 8 imm)
  | .movM16Imm16 am imm => 0x66 :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 16 imm)
  | .movM32Imm32 am imm => 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)
  | .movM64Imm32 rex am imm => rex :: 0xC7 :: am.modrm 0 :: (am.tail ++ immBytes 32 imm)
  | .movM8R8 reg am => 0x88 :: am.modrm reg :: am.tail
  | .movM8R8Rex rex reg am => rex :: 0x88 :: am.modrm reg :: am.tail
  | .movM32R32 reg am => 0x89 :: am.modrm reg :: am.tail
  | .movM64R64 rex reg am => rex :: 0x89 :: am.modrm reg :: am.tail
  | .movR64M64 rex reg am => rex :: 0x8B :: am.modrm reg :: am.tail
  | .movR32M32 reg am => 0x8B :: am.modrm reg :: am.tail
  | .movzxR32M8 reg am => 0x0F :: 0xB6 :: am.modrm reg :: am.tail
  | .movzxR32M8Rex rex reg am => rex :: 0x0F :: 0xB6 :: am.modrm reg :: am.tail
  | .leaR64 rex reg am => rex :: 0x8D :: am.modrm reg :: am.tail
  | .movR64Imm32 rex modrm imm => rex :: 0xC7 :: modrm :: immBytes 32 imm
  | .movR32Imm32 op imm => op :: immBytes 32 imm
  | .movR32Imm32Rex rex op imm => rex :: op :: immBytes 32 imm
  | .movR8Imm8 op imm => op :: immBytes 8 imm
  | .movR8Imm8Rex rex op imm => rex :: op :: immBytes 8 imm
  | .movR64R64 rex modrm => [rex, 0x89, modrm]
  | .movR32R32Rex rex modrm => [rex, 0x89, modrm]
  | .xorR32R32 modrm => [0x31, modrm]
  | .xorR32R32Rex rex modrm => [rex, 0x31, modrm]
  | .testR32R32 modrm => [0x85, modrm]
  | .testR64R64 rex modrm => [rex, 0x85, modrm]
  | .testR8R8 modrm => [0x84, modrm]
  | .testR8R8Rex rex modrm => [rex, 0x84, modrm]
  | .setccR8 cc modrm => [0x0F, setccOpcode cc, modrm]
  | .setccR8Rex cc rex modrm => [rex, 0x0F, setccOpcode cc, modrm]
  | .orR8R8 modrm => [0x08, modrm]
  | .orR8R8Rex rex modrm => [rex, 0x08, modrm]
  | .cmpM8Imm8 am imm => 0x80 :: am.modrm 7 :: (am.tail ++ [imm])
  | .cmpM64Imm8 rex am imm => rex :: 0x83 :: am.modrm 7 :: (am.tail ++ immBytes 8 imm)
  | .cmpAlImm8 imm => 0x3C :: immBytes 8 imm
  | .cmpR8Imm8Rex rex modrm imm => rex :: 0x80 :: modrm :: immBytes 8 imm
  | .cmpR64Imm8 rex modrm imm => rex :: 0x83 :: modrm :: immBytes 8 imm
  | .cmpRaxImm32 rex imm => rex :: 0x3D :: immBytes 32 imm

def LoadOp.validB : LoadOp → Bool
  | .movM8Imm8 am _ => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movM16Imm16 am _ => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movM32Imm32 am _ => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movM64Imm32 rex am _ => isRexWB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .movM8R8 reg am => decide (reg.toNat < 4) && addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movM8R8Rex rex _ am => isRexB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .movM32R32 _ am => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movM64R64 rex _ am => isRexWB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .movR64M64 rex _ am => isRexWB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .movR32M32 _ am => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movzxR32M8 _ am => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .movzxR32M8Rex rex _ am => isRexNoWB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .leaR64 rex _ am => isRexWB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .movR64Imm32 rex modrm _ => isRexWB rex && modrmMod modrm == 3 && modrmReg modrm == 0
  | .movR32Imm32 op _ => isMovImmOpB op
  | .movR32Imm32Rex rex op _ => isRexNoWB rex && isMovImmOpB op
  | .movR8Imm8 op _ => isMovR8LowB op
  | .movR8Imm8Rex rex op _ => isRexB rex && isMovR8OpB op
  | .movR64R64 rex modrm => isRexWB rex && modrmMod modrm == 3
  | .movR32R32Rex rex modrm => isRexNoWB rex && modrmMod modrm == 3
  | .xorR32R32 modrm => modrmMod modrm == 3
  | .xorR32R32Rex rex modrm => isRexNoWB rex && modrmMod modrm == 3
  | .testR32R32 modrm => modrmMod modrm == 3
  | .testR64R64 rex modrm => isRexWB rex && modrmMod modrm == 3
  | .testR8R8 modrm => modrmMod modrm == 3 && decide ((modrmReg modrm).toNat < 4) && decide ((modrmRm modrm).toNat < 4)
  | .testR8R8Rex rex modrm => isRexB rex && modrmMod modrm == 3
  | .setccR8 _ modrm => modrmMod modrm == 3 && decide ((modrmRm modrm).toNat < 4)
  | .setccR8Rex _ rex modrm => isRexB rex && modrmMod modrm == 3
  | .orR8R8 modrm => modrmMod modrm == 3 && decide ((modrmReg modrm).toNat < 4) && decide ((modrmRm modrm).toNat < 4)
  | .orR8R8Rex rex modrm => isRexB rex && modrmMod modrm == 3
  | .cmpM8Imm8 am _ => addrModeValidB am && am.rexX == 0 && am.rexB == 0
  | .cmpM64Imm8 rex am _ => isRexWB rex && addrModeValidB am && rexX rex.toBitVec == am.rexX && rexB rex.toBitVec == am.rexB
  | .cmpAlImm8 _ => true
  | .cmpR8Imm8Rex rex modrm _ => isRexB rex && modrmMod modrm == 3 && modrmReg modrm == 7
  | .cmpR64Imm8 rex modrm _ => isRexWB rex && modrmMod modrm == 3 && modrmReg modrm == 7
  | .cmpRaxImm32 rex _ => isRexWB rex

def LoadOp.effect (p : BitVec 64) : LoadOp → KernelState → X86Proofs.Effect
  | .movM8Imm8 am imm => movM8Imm8Effect p am imm
  | .movM16Imm16 am imm => movM16Imm16Effect p am imm
  | .movM32Imm32 am imm => movM32Imm32Effect p (6 + am.tail.length) am imm
  | .movM64Imm32 _ am imm => movM64Imm32Effect p am imm
  | .movM8R8 reg am => movM8R8Effect p (2 + am.tail.length) (gprNumber 0 0 reg) am
  | .movM8R8Rex rex reg am => movM8R8Effect p (3 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am
  | .movM32R32 reg am => movM32R32LowEffect p (gprNumber 0 0 reg) am
  | .movM64R64 rex reg am => movM64R64Effect p (gprNumber 0 (rexR rex.toBitVec) reg) am
  | .movR64M64 rex reg am => movR64M64Effect p (gprNumber 0 (rexR rex.toBitVec) reg) am
  | .movR32M32 reg am => movR32M32LowEffect p (gprNumber 0 0 reg) am
  | .movzxR32M8 reg am => movzxR32M8Effect p (3 + am.tail.length) (gprNumber 0 0 reg) am
  | .movzxR32M8Rex rex reg am => movzxR32M8Effect p (4 + am.tail.length) (gprNumber 0 (rexR rex.toBitVec) reg) am
  | .leaR64 rex reg am => leaR64Effect p (gprNumber 0 (rexR rex.toBitVec) reg) am
  | .movR64Imm32 rex modrm imm => movR64Imm32Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm
  | .movR32Imm32 op imm => movR32Imm32Effect p 5 (gprNumber 0 0 (opcodeReg op)) imm
  | .movR32Imm32Rex rex op imm => movR32Imm32Effect p 6 (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) imm
  | .movR8Imm8 op imm => movR8Imm8Effect p 2 (gprNumber 0 0 (opcodeReg op)) imm
  | .movR8Imm8Rex rex op imm => movR8Imm8Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)) imm
  | .movR64R64 rex modrm => movR64R64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
  | .movR32R32Rex rex modrm => movR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
  | .xorR32R32 modrm => xorR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm)) (gprNumber 0 0 (modrmReg modrm))
  | .xorR32R32Rex rex modrm => xorR32R32Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
  | .testR32R32 modrm => testR32R32Effect p 2 (gprNumber 0 0 (modrmRm modrm)) (gprNumber 0 0 (modrmReg modrm))
  | .testR64R64 rex modrm => testR64R64Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
  | .testR8R8 modrm => testR8R8Effect p 2 (gprNumber 0 0 (modrmRm modrm)) (gprNumber 0 0 (modrmReg modrm))
  | .testR8R8Rex rex modrm => testR8R8Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
  | .setccR8 cc modrm => atFlags (condHolds cc) (setccR8Effect p 3 (gprNumber 0 0 (modrmRm modrm)))
  | .setccR8Rex cc rex modrm => atFlags (condHolds cc) (setccR8Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)))
  | .orR8R8 modrm => orR8R8Effect p 2 (gprNumber 0 0 (modrmRm modrm)) (gprNumber 0 0 (modrmReg modrm))
  | .orR8R8Rex rex modrm => orR8R8Effect p 3 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm))
  | .cmpM8Imm8 am imm => cmpM8Imm8Effect p (3 + am.tail.length) am imm.toBitVec
  | .cmpM64Imm8 _ am imm => cmpMImm8Effect p (4 + am.tail.length) 64 am imm
  | .cmpAlImm8 imm => cmpAlImm8Effect p imm
  | .cmpR8Imm8Rex rex modrm imm => cmpR8Imm8Effect p 4 (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm
  | .cmpR64Imm8 rex modrm imm => cmpR64Imm8Effect p (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) imm
  | .cmpRaxImm32 _ imm => cmpRaxImm32Effect p imm

/-- Memory address & width accessed by a memory `LoadOp`, or `none` for register-only ops. -/
def LoadOp.memAccess (p : BitVec 64) (s : KernelState) : LoadOp → Option (BitVec 64 × Nat)
  | .movM8Imm8 am _ => some (storeAddrAt p am (3 + am.tail.length) s, 1)
  | .movM16Imm16 am _ => some (storeAddrAt p am (5 + am.tail.length) s, 2)
  | .movM32Imm32 am _ => some (am.addr s (p + BitVec.ofNat 64 (6 + am.tail.length)), 4)
  | .movM64Imm32 _ am _ => some (storeAddrAt p am (7 + am.tail.length) s, 8)
  | .movM8R8 _ am => some (am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length)), 1)
  | .movM8R8Rex _ _ am => some (am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length)), 1)
  | .movM32R32 _ am => some (am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length)), 4)
  | .movM64R64 _ _ am => some (storeAddrAt p am (3 + am.tail.length) s, 8)
  | .movR64M64 _ _ am => some (am.addr s (p + BitVec.ofNat 64 (movLoadLen am)), 8)
  | .movR32M32 _ am => some (am.addr s (p + BitVec.ofNat 64 (2 + am.tail.length)), 4)
  | .movzxR32M8 _ am => some (am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length)), 1)
  | .movzxR32M8Rex _ _ am => some (am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length)), 1)
  | .cmpM8Imm8 am _ => some (am.addr s (p + BitVec.ofNat 64 (3 + am.tail.length)), 1)
  | .cmpM64Imm8 _ am _ => some (am.addr s (p + BitVec.ofNat 64 (4 + am.tail.length)), 8)
  | _ => none

/-- BSS bounds sufficient for every memory `LoadOp` in LOAD. -/
def LoadOp.memPre (p : BitVec 64) (op : LoadOp) (s : KernelState) : Prop :=
  match op.memAccess p s with
  | none => True
  | some (a, w) => 0x408000 ≤ a.toNat ∧ a.toNat + w ≤ 0x554728

/-- Static text-section checker for one `(pc, op)` entry. -/
noncomputable def checkLoadInsn (pc : Nat) (op : LoadOp) : Bool :=
  let bs := op.bytes
  let off := pc - 0x400000
  op.validB && decide (0x400000 ≤ pc) && decide (pc + bs.length ≤ 0x407000) &&
    decide (bs.length ≤ Img.textSection.bytes.chunkSize) &&
    decide (off + bs.length ≤ Img.textSection.bytes.size) &&
    decide (pc ∉ ReleasePC.repeatString) &&
    refusalFree bs &&
    decide (chunkedRead Img.textSection.bytes off bs.length = bs)

private theorem addrMode_addr_attemptState (am : AddrMode) (s : KernelState) (q : BitVec 64)
    (i : StepInputs) :
    am.addr (attemptState s i.bits) q = am.addr s q := by
  cases am with
  | base _ _ => rfl
  | rip _ => rfl
  | sib _ idx _ _ => cases idx <;> rfl
  | abs idx _ _ => cases idx <;> rfl

private theorem storeAddrAt_attemptState (p : BitVec 64) (am : AddrMode) (n : Nat)
    (s : KernelState) (i : StepInputs) :
    storeAddrAt p am n (attemptState s i.bits) = storeAddrAt p am n s :=
  addrMode_addr_attemptState am s _ i

private theorem step_of_models {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) {pc : BitVec 64} {bs : List UInt8}
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
    (atPC : s.RIP = pc) (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat + bs.length ≤ 0x407000)
    (chunkOk : bs.length ≤ Img.textSection.bytes.chunkSize)
    (fit : pc.toNat - 0x400000 + bs.length ≤ Img.textSection.bytes.size)
    (single : pc.toNat ∉ ReleasePC.repeatString)
    (free : refusalFree bs = true)
    (bytesEq : chunkedRead Img.textSection.bytes (pc.toNat - 0x400000) bs.length = bs)
    (hstep : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bs) eff)
    (hexact : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bs) eff)
    (hpre : pre (attemptState s i.bits))
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ KernelTables s u ∧
    (eff (attemptState s i.bits)).Holds s u ∧
    u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external := by
  have hpos : 0 < bs.length := refusalFree_ne_nil free
  have hi' : pc.toNat < 0x407000 := by omega
  have loaded : ∀ x ∈ codeRange pc bs, x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (pc.toNat - 0x400000) bs.length bytesEq chunkOk fit
    apply BitVec.eq_of_toNat_eq
    have haddr : Img.textSection.address.toNat = 0x400000 := rfl
    rw [BitVec.toNat_add, haddr, BitVec.toNat_ofNat]
    have hm1 : (pc.toNat - 0x400000) % 2 ^ 64 = pc.toNat - 0x400000 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.add_sub_of_le lo]
    exact Nat.mod_eq_of_lt (by omega)
  have gate := m.gateAt active (atPC ▸ lo) (atPC ▸ hi')
  have code := m.fetch active loaded
  have ⟨enc, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bs) s from atPC ▸ code)
    hpos (by omega)
  obtain ⟨task, user, _⟩ := m.user active
  obtain ⟨v, one, _, holds, mem⟩ := engineStep_of_stepExact s pid1 task i user
    (gate.ready (atPC ▸ single) i) hstep hexact code hpre
    (refusal_of_codeAt s bs free enc low)
  have inj := Step.Result.next.inj (one.symm.trans run)
  cases inj.1
  cases inj.2
  have extEq := mem.trans (applyWrites_byteStores s (eff (attemptState s i.bits)).writes)
  refine ⟨rfl, by rw [extEq], by unfold KernelTables; rw [extEq], holds, mem⟩

set_option maxHeartbeats 1600000 in
/-- Master execution theorem for all 36 `LoadOp` instruction forms. -/
theorem LoadOp.step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : BitVec 64) (op : LoadOp)
    (ok : checkLoadInsn pc.toNat op = true)
    (atPC : s.RIP = pc)
    (memOk : op.memPre pc s)
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ KernelTables s u ∧
    (op.effect pc (attemptState s i.bits)).Holds s u ∧
    u.external = (applyWrites s (op.effect pc (attemptState s i.bits)).writes).external := by
  simp only [checkLoadInsn, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hval, hlo⟩, hhi⟩, hchunk⟩, hfit⟩, hsingle⟩, hfree⟩, hbytes⟩ := ok
  have ripAtt : (attemptState s i.bits).RIP = pc := atPC
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  cases op with
  | movM8Imm8 am imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (storeAddrAt pc am (3 + am.tail.length) s).toNat ∧
        (storeAddrAt pc am (3 + am.tail.length) s).toNat + 1 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m8_imm8_effect_step_data pc am (addrModeValid_of_B hv) hx hb imm)
      (mov_m8_imm8_effect_exact_data pc am (addrModeValid_of_B hv) hx hb imm)
      ⟨ripAtt, by rw [storeAddrAt_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM16Imm16 am imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (storeAddrAt pc am (5 + am.tail.length) s).toNat ∧
        (storeAddrAt pc am (5 + am.tail.length) s).toNat + 2 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m16_imm16_effect_step_data pc am (addrModeValid_of_B hv) hx hb imm)
      (mov_m16_imm16_effect_exact_data pc am (addrModeValid_of_B hv) hx hb imm)
      ⟨ripAtt, by rw [storeAddrAt_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM32Imm32 am imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (6 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (6 + am.tail.length))).toNat + 4 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m32_imm32_effect_step_data pc am (addrModeValid_of_B hv) hx hb imm)
      (mov_m32_imm32_effect_exact_data pc am (addrModeValid_of_B hv) hx hb imm)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM64Imm32 rex am imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (storeAddrAt pc am (7 + am.tail.length) s).toNat ∧
        (storeAddrAt pc am (7 + am.tail.length) s).toNat + 8 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m64_imm32_effect_step_data pc rex (rexW_of_B hr) am (addrModeValid_of_B hv) hx hb imm)
      (mov_m64_imm32_effect_exact_data pc rex (rexW_of_B hr) am (addrModeValid_of_B hv) hx hb imm)
      ⟨ripAtt, by rw [storeAddrAt_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM8R8 reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨hreg, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (2 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (2 + am.tail.length))).toNat + 1 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m8_r8_effect_step_data pc reg hreg am (addrModeValid_of_B hv) hx hb)
      (mov_m8_r8_effect_exact_data pc reg hreg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM8R8Rex rex reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (3 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (3 + am.tail.length))).toNat + 1 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m8_r8_rex_effect_step_data pc rex (rex_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      (mov_m8_r8_rex_effect_exact_data pc rex (rex_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM32R32 reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (2 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (2 + am.tail.length))).toNat + 4 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m32_r32_low_effect_step_data pc reg am (addrModeValid_of_B hv) hx hb)
      (mov_m32_r32_low_effect_exact_data pc reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movM64R64 rex reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (storeAddrAt pc am (3 + am.tail.length) s).toNat ∧
        (storeAddrAt pc am (3 + am.tail.length) s).toNat + 8 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_m64_r64_effect_step_data pc rex (rexW_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      (mov_m64_r64_effect_exact_data pc rex (rexW_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [storeAddrAt_attemptState]; exact dataWritable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movR64M64 rex reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (movLoadLen am))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (movLoadLen am))).toNat + 8 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_r64_m64_effect_step_data pc rex (rexW_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      (mov_r64_m64_effect_exact_data pc rex (rexW_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataReadable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movR32M32 reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (2 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (2 + am.tail.length))).toNat + 4 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (mov_r32_m32_low_effect_step_data pc reg am (addrModeValid_of_B hv) hx hb)
      (mov_r32_m32_low_effect_exact_data pc reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataReadable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movzxR32M8 reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (3 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (3 + am.tail.length))).toNat + 1 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (movzx_r32_m8_effect_step_data pc reg am (addrModeValid_of_B hv) hx hb)
      (movzx_r32_m8_effect_exact_data pc reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataReadable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | movzxR32M8Rex rex reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (4 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (4 + am.tail.length))).toNat + 1 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (movzx_r32_m8_rex_effect_step_data pc rex (rexNoW_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      (movzx_r32_m8_rex_effect_exact_data pc rex (rexNoW_of_B hr) reg am (addrModeValid_of_B hv) hx hb)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataReadable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | leaR64 rex reg am =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (lea_r64_effect_step pc rex (rexW_of_B hr) reg am (addrModeValid_of_B hv) hx hb) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (lea_r64_effect_exact pc rex (rexW_of_B hr) reg am (addrModeValid_of_B hv) hx hb) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR64Imm32 rex modrm imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hr, hm⟩, hrg⟩ := hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r64_imm32_effect_step pc rex modrm (rexW_of_B hr) hm hrg imm) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r64_imm32_effect_exact pc rex modrm (rexW_of_B hr) hm hrg imm) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR32Imm32 op imm =>
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r32_imm32_effect_step pc op (movImmOp_of_B hval) imm) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r32_imm32_effect_exact pc op (movImmOp_of_B hval) imm) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR32Imm32Rex rex op imm =>
    simp only [LoadOp.validB, Bool.and_eq_true] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step pc rex op (rexNoW_of_B hval.1) (movImmOp_of_B hval.2) imm) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact pc rex op (rexNoW_of_B hval.1) (movImmOp_of_B hval.2) imm) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR8Imm8 op imm =>
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r8_imm8_effect_step pc op (movR8Low_of_B hval) imm) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r8_imm8_effect_exact pc op (movR8Low_of_B hval) imm) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR8Imm8Rex rex op imm =>
    simp only [LoadOp.validB, Bool.and_eq_true] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r8_imm8_rex_effect_step pc rex (rex_of_B hval.1) op (movR8Op_of_B hval.2) imm) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r8_imm8_rex_effect_exact pc rex (rex_of_B hval.1) op (movR8Op_of_B hval.2) imm) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR64R64 rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r64_r64_effect_step pc rex modrm (rexW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r64_r64_effect_exact pc rex modrm (rexW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | movR32R32Rex rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (mov_r32_r32_rex_effect_step pc rex modrm (rexNoW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (mov_r32_r32_rex_effect_exact pc rex modrm (rexNoW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | xorR32R32 modrm =>
    simp only [LoadOp.validB, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (xor_r32_r32_effect_step pc modrm hval) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (xor_r32_r32_effect_exact pc modrm hval) i.tsc i.pageFaultPresent)
      ripAtt run
  | xorR32R32Rex rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step pc rex modrm (rexNoW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (xor_r32_r32_rex_effect_exact pc rex modrm (rexNoW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | testR32R32 modrm =>
    simp only [LoadOp.validB, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (test_r32_r32_effect_step pc modrm hval) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (test_r32_r32_effect_exact pc modrm hval) i.tsc i.pageFaultPresent)
      ripAtt run
  | testR64R64 rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (test_r64_r64_effect_step pc rex modrm (rexW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (test_r64_r64_effect_exact pc rex modrm (rexW_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | testR8R8 modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (test_r8_r8_effect_step pc modrm hval.1.1 hval.1.2 hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (test_r8_r8_effect_exact pc modrm hval.1.1 hval.1.2 hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | testR8R8Rex rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (test_r8_r8_rex_effect_step pc rex modrm (rex_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (test_r8_r8_rex_effect_exact pc rex modrm (rex_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | setccR8 cc modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (StepEffect.atFlags fun c => setcc_r8_effect_step pc cc modrm hval.1 hval.2 c) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (StepExact.atFlags fun c => setcc_r8_effect_exact pc cc modrm hval.1 hval.2 c) i.tsc i.pageFaultPresent)
      ripAtt run
  | setccR8Rex cc rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (StepEffect.atFlags fun c => setcc_r8_rex_effect_step pc cc rex (rex_of_B hval.1) modrm hval.2 c) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (StepExact.atFlags fun c => setcc_r8_rex_effect_exact pc cc rex (rex_of_B hval.1) modrm hval.2 c) i.tsc i.pageFaultPresent)
      ripAtt run
  | orR8R8 modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (or_r8_r8_effect_step pc modrm hval.1.1 hval.1.2 hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (or_r8_r8_effect_exact pc modrm hval.1.1 hval.1.2 hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | orR8R8Rex rex modrm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (or_r8_r8_rex_effect_step pc rex modrm (rex_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (or_r8_r8_rex_effect_exact pc rex modrm (rex_of_B hval.1) hval.2) i.tsc i.pageFaultPresent)
      ripAtt run
  | cmpM8Imm8 am imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hv, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (3 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (3 + am.tail.length))).toNat + 1 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (cmp_m8_imm8_effect_step_data pc am (addrModeValid_of_B hv) hx hb imm)
      (cmp_m8_imm8_effect_exact_data pc am (addrModeValid_of_B hv) hx hb imm)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataReadable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | cmpM64Imm8 rex am imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨⟨hr, hv⟩, hx⟩, hb⟩ := hval
    have hmem : 0x408000 ≤ (am.addr s (pc + BitVec.ofNat 64 (4 + am.tail.length))).toNat ∧
        (am.addr s (pc + BitVec.ofNat 64 (4 + am.tail.length))).toNat + 8 ≤ 0x554728 := memOk
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (cmp_m64_imm8_effect_step_data pc rex (rexW_of_B hr) am (addrModeValid_of_B hv) hx hb imm)
      (cmp_m64_imm8_effect_exact_data pc rex (rexW_of_B hr) am (addrModeValid_of_B hv) hx hb imm)
      ⟨ripAtt, by rw [addrMode_addr_attemptState]; exact dataReadable_of_bss m active _ _ _ hmem.1 hmem.2⟩ run
  | cmpAlImm8 imm =>
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (cmp_al_imm8_effect_step pc imm) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (cmp_al_imm8_effect_exact pc imm) i.tsc i.pageFaultPresent)
      ripAtt run
  | cmpR8Imm8Rex rex modrm imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hr, hm⟩, hrg⟩ := hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (cmp_r8_imm8_rex_effect_step pc rex modrm imm (rex_of_B hr) hm hrg) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (cmp_r8_imm8_rex_effect_exact pc rex modrm imm (rex_of_B hr) hm hrg) i.tsc i.pageFaultPresent)
      ripAtt run
  | cmpR64Imm8 rex modrm imm =>
    simp only [LoadOp.validB, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hr, hm⟩, hrg⟩ := hval
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (cmp_r64_imm8_effect_step pc rex modrm imm (rexW_of_B hr) hm hrg) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (cmp_r64_imm8_effect_exact pc rex modrm imm (rexW_of_B hr) hm hrg) i.tsc i.pageFaultPresent)
      ripAtt run
  | cmpRaxImm32 rex imm =>
    exact step_of_models m active atPC hlo hhi hchunk hfit hsingle hfree hbytes
      (StepEffectAt.of_model (cmp_rax_imm32_effect_step pc rex imm (rexW_of_B hval)) i.tsc i.pageFaultPresent)
      (StepExactAt.of_model (cmp_rax_imm32_effect_exact pc rex imm (rexW_of_B hval)) i.tsc i.pageFaultPresent)
      ripAtt run

end ProvableZdr.Gate.Proof.Receive
