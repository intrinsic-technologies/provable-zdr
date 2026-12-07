import ProvableZdr.Llama2c.Musl.Libm.Trig
import ProvableZdr.Llama2c.Musl.Libm.RemPio2f
import ProvableZdr.Llama2c.Musl.Libm.Sincosf.Memory
import ProvableZdr.Llama2c.Musl.Libm.Sincosf.Call
import ProvableZdr.Llama2c.Musl.Libm.Sincosf.Steps

namespace ProvableZdr.Llama2c.Musl.Libm.Sincosf
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.sincosf

structure Lookups (img : Image KernelData) (π : Placement) : Prop where
  self : img.func "sincosf" = some (ir π)
  sindf : img.func "__sindf" = some (Img.Fn.__sindf.ir (placement π.sym "__sindf"))
  cosdf : img.func "__cosdf" = some (Img.Fn.__cosdf.ir (placement π.sym "__cosdf"))
  rem : img.func "__rem_pio2f" = some (Img.Fn.__rem_pio2f.ir (placement π.sym "__rem_pio2f"))

structure Constants (π : Placement) (m : KernelData) : Prop where
  sindf : ∀ a ∈ Sindf.coefficients (placement π.sym "__sindf"), Readable m a 8
  cosdf : ∀ a ∈ Cosdf.coefficients (placement π.sym "__cosdf"), Readable m a 8
  rem : RemPio2f.Reads (placement π.sym "__rem_pio2f") m
  ro0 : Readable m (π.pc code 17 + 8 + (π.rel32 code 0).signExtend 64) 4
  ro1 : Readable m (π.pc code 27 + 8 + (π.rel32 code 1).signExtend 64) 4
  ro4 : Readable m (π.pc code 48 + 8 + (π.rel32 code 4).signExtend 64) 8
  ro6 : Readable m (π.pc code 53 + 7 + (π.rel32 code 6).signExtend 64) 16
  align6 : HMod.hMod (π.pc code 53 + 7 + (π.rel32 code 6).signExtend 64).toNat (16 : Nat) = 0
  ro8 : Readable m (π.pc code 60 + 8 + (π.rel32 code 8).signExtend 64) 8
  ro10 : Readable m (π.pc code 69 + 8 + (π.rel32 code 10).signExtend 64) 8
  ro12 : Readable m (π.pc code 73 + 8 + (π.rel32 code 12).signExtend 64) 4
  ro14 : Readable m (π.pc code 79 + 8 + (π.rel32 code 14).signExtend 64) 4
  ro15 : Readable m (π.pc code 83 + 8 + (π.rel32 code 15).signExtend 64) 8
  ro16 : Readable m (π.pc code 93 + 8 + (π.rel32 code 16).signExtend 64) 8
  ro19 : Readable m (π.pc code 101 + 7 + (π.rel32 code 19).signExtend 64) 16
  align19 : HMod.hMod (π.pc code 101 + 7 + (π.rel32 code 19).signExtend 64).toNat (16 : Nat) = 0
  ro20 : Readable m (π.pc code 104 + 8 + (π.rel32 code 20).signExtend 64) 8
  ro22 : Readable m (π.pc code 108 + 7 + (π.rel32 code 22).signExtend 64) 16
  align22 : HMod.hMod (π.pc code 108 + 7 + (π.rel32 code 22).signExtend 64).toNat (16 : Nat) = 0
  ro23 : Readable m (π.pc code 112 + 8 + (π.rel32 code 23).signExtend 64) 8
  ro24 : Readable m (π.pc code 114 + 8 + (π.rel32 code 24).signExtend 64) 8
  ro28 : Readable m (π.pc code 143 + 7 + (π.rel32 code 28).signExtend 64) 16
  align28 : HMod.hMod (π.pc code 143 + 7 + (π.rel32 code 28).signExtend 64).toNat (16 : Nat) = 0
  ro29 : Readable m (π.pc code 146 + 8 + (π.rel32 code 29).signExtend 64) 4
  ro30 : Readable m (π.pc code 153 + 7 + (π.rel32 code 30).signExtend 64) 16
  align30 : HMod.hMod (π.pc code 153 + 7 + (π.rel32 code 30).signExtend 64).toNat (16 : Nat) = 0

structure Pre (cm : CodeMap) (π : Placement) (c : Call) : Prop extends MemPre cm c where
  masks : MxcsrMasked c.args
  smallArg : RemPio2f.small c.args
  consts : Constants π c.mem
  returnPc : ∀ i ∈ [34, 38, 53, 58, 65, 73, 79, 97, 101, 108, 124, 127, 130], (π.pc code i).toNat < Memory.userLimit

def post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ KeptBytes c.mem o.store (savedRegs c ++ scratch c) ∧ MxcsrMasked o.values

def spec (cm : CodeMap) (π : Placement) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Pre cm π c
  post := post

/-- RBX and RBP hold output pointers. R12 and R14 are available as temporaries. -/
structure Registers (c : Call) (d : Nat) (v : Regs) : Prop where
  sp : Value.get 64 v[4] = slot c d
  bx : Value.get 64 v[3] = cosOut c
  bp : Value.get 64 v[5] = sinOut c
  r13 : Value.get 64 v[13] = word c.args 13
  r15 : Value.get 64 v[15] = word c.args 15
  controls : savedControls v = savedControls c.args

structure Ready (cm : CodeMap) (π : Placement) (c : Call) (v : Regs) (m : KernelData) : Prop
    extends Pre cm π c, Registers c 72 v where
  memory : BodyMem c m

theorem Ready.mask {cm π c v m} (h : Ready cm π c v m) :
    (Value.get 32 v[39]).extractLsb' 7 6 = 63 := MxcsrMasked.of_saved h.controls h.masks

theorem Ready.next {cm π c v m w m'} (h : Ready cm π c v m) (mem : BodyMem c m')
    (sp : Value.get 64 w[4] = Value.get 64 v[4]) (bx : Value.get 64 w[3] = Value.get 64 v[3])
    (bp : Value.get 64 w[5] = Value.get 64 v[5]) (r13 : Value.get 64 w[13] = Value.get 64 v[13])
    (r15 : Value.get 64 w[15] = Value.get 64 v[15]) (ctrl : savedControls w = savedControls v) :
    Ready cm π c w m' :=
  ⟨h.toPre, ⟨sp.trans h.sp, bx.trans h.bx, bp.trans h.bp, r13.trans h.r13, r15.trans h.r15,
    ctrl.trans h.controls⟩, mem⟩

theorem remReads_kept {π m m' W} (h : KeptBytes m m' W) (r : RemPio2f.Reads π m) : RemPio2f.Reads π m' :=
  ⟨h.readable r.ro0, h.readable r.ro1, h.readable r.ro2, h.readable r.ro3, h.readable r.ro4,
    h.readable r.ro5, h.readable r.ro6, h.readable r.ro7, h.readable r.ro8⟩

end ProvableZdr.Llama2c.Musl.Libm.Sincosf
