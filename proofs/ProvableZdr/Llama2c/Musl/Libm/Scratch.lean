import ProvableZdr.Llama2c.Musl.Libm.Blocks

namespace ProvableZdr.Llama2c.Musl.Libm.Scratch
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Prelude.Execution.CallingConvention (mxcsrControlBits)

def address (c : Call) (bytes : Nat) := c.rsp - BitVec.ofNat 64 bytes

def post (bytes : Nat) (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ KeptBytes c.mem o.store [(address c bytes, bytes)] ∧ MxcsrMasked o.values

structure Pre (code : CodeMap) (reads : KernelData → Prop) (bytes : Nat) (c : Call) : Prop where
  ret : c.Returnable
  masks : MxcsrMasked c.args
  coeffs : reads c.mem
  write : Writable code c.mem (address c bytes) bytes
  apart : Apart c.mem c.rsp 8 (address c bytes) bytes

def spec (code : CodeMap) (reads : KernelData → Prop) (bytes : Nat) : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Pre code reads bytes c
  post := post bytes

structure Ready (code : CodeMap) (reads : KernelData → Prop) (bytes : Nat) (c : Call) (v : Regs) : Prop
    extends Pre code reads bytes c where
  keep : Keep c.args v

theorem Ready.next {code reads bytes c v w} (h : Ready code reads bytes c v) (pres : Keep v w) :
    Ready code reads bytes c w := ⟨h.toPre, h.keep.trans pres⟩

theorem Ready.mask {code reads bytes c v} (h : Ready code reads bytes c v) :
    (Value.get 32 v[39]).extractLsb' 7 6 = 63 :=
  MxcsrMasked.of_saved h.keep.2.2.2.2.2.2.2 h.masks

theorem Ready.returnable {code reads bytes c v} (h : Ready code reads bytes c v) :
    Readable c.mem (Value.get 64 v[4]) 8 ∧
    (memLoad c.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by
  rw [h.keep.2.1]
  exact h.ret

theorem Ready.load {code reads bytes c v w} (h : Ready code reads bytes c v) (x : BitVec w)
    (size : w / 8 = bytes) :
    memLoad (memStore c.mem (address c bytes) x) (Value.get 64 v[4]) 64 =
      memLoad c.mem (Value.get 64 v[4]) 64 := by
  rw [h.keep.2.1]
  exact memLoad_memStore_apart_kernel c.mem x h.ret.1.1 (size ▸ h.apart)

theorem finish {code reads bytes c v} (h : Ready code reads bytes c v)
    {o : CFG.Output Value KernelData Reg.count}
    (frame : KeptBytes c.mem o.store [(address c bytes, bytes)])
    (htag : o.tag = some ⟨64, memLoad c.mem (Value.get 64 v[4]) 64⟩)
    (h4 : Value.get 64 o.values[4] = Value.get 64 v[4] + 8)
    (h3 : o.values[3] = v[3]) (h5 : o.values[5] = v[5]) (h12 : o.values[12] = v[12])
    (h13 : o.values[13] = v[13]) (h14 : o.values[14] = v[14]) (h15 : o.values[15] = v[15])
    (ctrl : savedControls o.values = savedControls v) : post bytes c o := by
  have abi : c.Returns o := (leaf_returns (o := {o with store := c.mem}) h.keep rfl htag h4
    h3 h5 h12 h13 h14 h15 ctrl).1
  exact ⟨abi, frame, abi.2.2.masked h.masks⟩

theorem controls_or {entry mx : BitVec 32} {flags : BitVec 6}
    (h : mxcsrControlBits mx = mxcsrControlBits entry) :
    mxcsrControlBits (mxOr mx flags) = mxcsrControlBits entry := (mxcsrControlBits_mxOr ..).trans h

macro "scalar_controls" v:term : tactic => `(tactic|
  first
  | rfl
  | (refine savedControls_of_eq (v := $v) ?_ ?_
     · rfl
     change mxcsrControlBits (mxOr _ _) = mxcsrControlBits (Value.get 32 ($v)[39])
     repeat (with_reducible apply Scratch.controls_or)
     rfl))

macro "scalar_keep_regs" v:term : tactic => `(tactic|
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls $v⟩)

end ProvableZdr.Llama2c.Musl.Libm.Scratch
