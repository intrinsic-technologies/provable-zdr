import ProvableZdr.Llama2c.Musl.Stdio.StackInv
import ProvableZdr.Llama2c.Musl.Fn.StackWords
import ProvableZdr.Llama2c.Musl.Stdio.FormatArgs
import ProvableZdr.Llama2c.Img.Evals236
import ProvableZdr.Llama2c.Img.Evals248

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def name (explicitFile : Bool) : Sym := if explicitFile then "fprintf" else "printf"
abbrev stream (c : Call) (explicitFile : Bool) := if explicitFile then word c.args 7 else stdout
abbrev format (c : Call) (explicitFile : Bool) := if explicitFile then word c.args 6 else word c.args 7
abbrev gp (explicitFile : Bool) : BitVec 32 := if explicitFile then 16 else 8
abbrev returnPC (explicitFile : Bool) : Ptr := if explicitFile then 0x4088f6 else 0x408e27
abbrev frames (explicitFile : Bool) (s : List (Frame KernelData)) := Frame.call (name explicitFile) 3 (some ⟨64,returnPC explicitFile⟩)::s

abbrev Slot := Fin 29
abbrev ap (c : Call) := slot c (26 : Slot)
abbrev fpSlot (c : Call) := ap c+4
abbrev saveArea (c : Call) := slot c (23 : Slot)
abbrev childSlot (c : Call) := slot c (28 : Slot)
abbrev registerSpills (c : Call) (explicitFile : Bool) : List (Slot × Ptr) :=
  (if explicitFile then [] else [(22,word c.args 6)])++[(21,word c.args 2),(20,word c.args 1),(19,word c.args 8),(18,word c.args 9)]
abbrev pushed (c : Call) (explicitFile : Bool) := save c (registerSpills c explicitFile) c.mem
abbrev headerA (c : Call) (x : Bool) := memStore (pushed c x) (ap c) (gp x)
abbrev headerB (c : Call) (x : Bool) := memStore (headerA c x) (slot c (25 : Slot)) (c.rsp+8)
abbrev headerC (c : Call) (x : Bool) := memStore (headerB c x) (fpSlot c) (48 : BitVec 32)
abbrev header (c : Call) (x : Bool) := memStore (headerC c x) (slot c (24 : Slot)) (saveArea c)
abbrev linked (c : Call) (x : Bool) := memStore (header c x) (childSlot c) (returnPC x)
abbrev headerWrites (c : Call) : List Range := [(ap c,4),(slot c (25 : Slot),8),(fpSlot c,4),(slot c (24 : Slot),8),(childSlot c,8)]
abbrev writes (c : Call) (x : Bool) := ranges c (registerSpills c x)++headerWrites c

theorem headerFrame (c : Call) (x : Bool) : KeptBytes (pushed c x) (linked c x) (headerWrites c) :=
  ((((KeptBytes.store (pushed c x) (ap c) (gp x)).trans (KeptBytes.store (headerA c x) (slot c (25 : Slot)) (c.rsp+8))).trans
    (KeptBytes.store (headerB c x) (fpSlot c) (48 : BitVec 32))).trans (KeptBytes.store (headerC c x) (slot c (24 : Slot)) (saveArea c))).trans
    (KeptBytes.store (header c x) (childSlot c) (returnPC x))

theorem frame (c : Call) (x : Bool) : KeptBytes c.mem (linked c x) (writes c x) :=
  (save_kept c _ _).trans (headerFrame c x)

structure Entry (c : Call) : Prop where
  room : Room 28 c
  integerArgs : (word c.args 0).setWidth 8=0
  ret : c.Returnable
  halves : Apart c.mem (ap c) 4 (fpSlot c) 4

theorem Entry.fpAddr {c} (h : Entry c) : (fpSlot c).toNat=(ap c).toNat+4 := toNat_add_ofNat (h.room.read 26).1 (by decide : 4<8)
theorem Entry.gpWrite {c} (h : Entry c) : Writable code c.mem (ap c) 4 := (h.room.write 26 (by decide)).sub (Nat.le_refl _) (by unfold ap; omega)
theorem Entry.fpWrite {c} (h : Entry c) : Writable code c.mem (fpSlot c) 4 := by
  apply (h.room.write 26 (by decide)).sub <;> rw [h.fpAddr] <;> unfold ap <;> omega

structure Live (c : Call) (v : Regs) : Prop where
  stack : word v 4=c.rsp-216
  di : word v 7=word c.args 7
  si : word v 6=word c.args 6
  saved : CalleeSavedKept c.args v

structure Child (c : Call) (x : Bool) (inner : Call) : Prop where
  stack : inner.rsp=childSlot c
  file : word inner.args 7=stream c x
  fmt : word inner.args 6=format c x
  varargs : word inner.args 2=ap c
  saved : CalleeSavedKept c.args inner.args
  memory : inner.mem=linked c x

theorem Child.guard {c x inner} (h : Entry c) (child : Child c x inner) : inner.ret=returnPC x := by
  unfold Call.ret; rw [child.stack,child.memory]
  have fr := (((save_kept c (registerSpills c x) c.mem).trans (KeptBytes.store (pushed c x) (ap c) (gp x))).trans
    (KeptBytes.store (headerA c x) (slot c (25 : Slot)) (c.rsp+8))).trans (KeptBytes.store (headerB c x) (fpSlot c) (48 : BitVec 32))
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((fr.trans (KeptBytes.store (headerC c x) (slot c (24 : Slot)) (saveArea c))).writable (h.room.write 28 (by decide)))

end ProvableZdr.Llama2c.Musl.Stdio.Print
