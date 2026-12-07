import ProvableZdr.Llama2c.RunState.Layout
import ProvableZdr.Llama2c.Img.Image

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state

abbrev Frames := List (Frame KernelData)
abbrev Out := Output Value KernelData Reg.count
noncomputable abbrev π := Img.place_malloc_run_state

theorem lookup : Img.image.func "malloc_run_state" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "malloc_run_state")) rfl

def block (i : Nat) (b : Body KernelData) (v : Regs) (m : KernelData) (s : Frames) : Thread KernelData :=
  ⟨"malloc_run_state",i,0,⟨v,b,m⟩,s⟩

namespace Field

def label (f : Field) := f.ctorIdx + 1

noncomputable def body : Field → Body KernelData
  | .x => b1 π
  | .xb => b2 π
  | .xb2 => b3 π
  | .hb => b4 π
  | .hb2 => b5 π
  | .xq => b6 π
  | .xs => b7 π
  | .hq => b8 π
  | .hs => b9 π
  | .q => b10 π
  | .k => b11 π
  | .v => b12 π
  | .att => b13 π
  | .logits => b14 π
  | .keyCache => b15 π
  | .valueCache => b16 π

noncomputable def afterBody : Field → Body KernelData
  | .x => b2 π
  | .xb => b3 π
  | .xb2 => b4 π
  | .hb => b5 π
  | .hb2 => b6 π
  | .xq => b7 π
  | .xs => b8 π
  | .hq => b9 π
  | .hs => b10 π
  | .q => b11 π
  | .k => b12 π
  | .v => b13 π
  | .att => b14 π
  | .logits => b15 π
  | .keyCache => b16 π
  | .valueCache => b17 π

def pc : Field → BitVec 64
  | .x => 0x4015a7
  | .xb => 0x4015bc
  | .xb2 => 0x4015d2
  | .hb => 0x4015ed
  | .hb2 => 0x401603
  | .xq => 0x401617
  | .xs => 0x401627
  | .hq => 0x40163c
  | .hs => 0x40164c
  | .q => 0x401661
  | .k => 0x40167c
  | .v => 0x401692
  | .att => 0x4016b1
  | .logits => 0x4016c7
  | .keyCache => 0x4016ec
  | .valueCache => 0x401700

def frames (f : Field) (s : Frames) : Frames := .call "malloc_run_state" (f.label+1) (some ⟨64,f.pc⟩) :: s

theorem linked (f : Field) : π.pc code (match f with
    | .x => 20
    | .xb => 25
    | .xb2 => 30
    | .hb => 36
    | .hb2 => 41
    | .xq => 46
    | .xs => 50
    | .hq => 55
    | .hs => 59
    | .q => 64
    | .k => 70
    | .v => 75
    | .att => 83
    | .logits => 88
    | .keyCache => 97
    | .valueCache => 102) = f.pc := by cases f <;> decide +kernel

/-- Actual stores before a calloc return address is pushed. Some descriptor
    pointers are held in R14 until their corresponding scales are allocated. -/
def spill (f : Field) (v : Regs) (m : KernelData) : KernelData :=
  let obj := word v 3
  let sp := word v 4
  let p := word v 0
  match f with
  | .x => memStore (memStore m sp (32 : BitVec 32)) (sp+12) (4096 : BitVec 32)
  | .xb => memStore (memStore m obj p) (sp+56) p
  | .xb2 => memStore (memStore m (obj+8) p) (sp+48) p
  | .hb => memStore (memStore m (obj+16) p) (sp+40) p
  | .hb2 => memStore (memStore m (obj+24) p) (sp+32) p
  | .xq => memStore m (obj+32) p
  | .xs | .hs => m
  | .hq => memStore (memStore m (obj+40) (word v 14)) (obj+48) p
  | .q => memStore (memStore m (obj+56) (word v 14)) (obj+64) p
  | .k => memStore (memStore m (obj+72) p) (sp+24) p
  | .v => memStore (memStore m (obj+80) p) (sp+16) p
  | .att => memStore m (obj+88) p
  | .logits => memStore m (obj+96) p
  | .keyCache => memStore (memStore m sp p) (obj+104) p
  | .valueCache => memStore m (obj+112) p

def pushed (f : Field) (v : Regs) (m : KernelData) :=
  memStore (f.spill v m) (word v 4-8) f.pc

/-- Writable state fields and stack cells touched during this walk. -/
structure Room (v : Regs) (m : KernelData) : Prop where
  state : ∀ off : Nat, off % 8 = 0 → off ≤ 120 →
    Writable Img.image.code m (word v 3+BitVec.ofNat 64 off) 8
  locals : ∀ off bytes : Nat, off+bytes ≤ 72 →
    Writable Img.image.code m (word v 4+BitVec.ofNat 64 off) bytes
  push : Writable Img.image.code m (word v 4-8) 8

def Has32 (m : KernelData) (addr : BitVec 64) (val : BitVec 32) : Prop :=
  Readable m addr 4 ∧ memLoad m addr 32 = val

/-- Only the registers and loads used to compute this particular request.
    The key-cache block reloads kv_dim after it has overwritten two other words. -/
def Input (f : Field) (v : Regs) (m : KernelData) : Prop :=
  let bp := word v 5
  let sp := word v 4
  let cfg := word v 12
  match f with
  | .x => bp=4096 ∧ Has32 m (word v 6+16) 32 ∧ Has32 m (word v 6+12) 32
  | .xb | .xb2 | .xq | .xs | .q | .v => bp=4096
  | .hb => Has32 m (cfg+4) 11008
  | .hb2 | .hq | .hs => word v 13=11008
  | .k => Has32 m (sp+12) 4096
  | .att => Has32 m (cfg+24) 4096 ∧ Has32 m sp 32
  | .logits => Has32 m (cfg+20) 32000
  | .keyCache => bp.setWidth 32=4096 ∧ Has32 m (cfg+8) 32 ∧ Has32 (f.spill v m) (sp+12) 4096
  | .valueCache => bp=536870912

/-- SysV arguments and the caller's live values at the nested entry. -/
structure Args (f : Field) (v w : Regs) : Prop where
  count : word w 7 = BitVec.ofNat 64 f.elements
  size : word w 6 = BitVec.ofNat 64 f.width
  sp : word w 4 = word v 4-8
  obj : word w 3 = word v 3
  bp : word w 5 = (match f with | .k | .att => 4096 | .keyCache => 536870912 | _ => word v 5)
  r12 : word w 12 = (match f with | .valueCache => word v 0 | _ => word v 12)
  r13 : word w 13 = (match f with | .hb => 11008 | .logits => word v 0 | _ => word v 13)
  r14 : word w 14 = (match f with | .xs | .hs | .att => word v 0 | _ => word v 14)
  r15 : word w 15 = (match f with | .xq => word v 0 | _ => word v 15)
  direction : w[22] = v[22]
  controls : savedControls w = savedControls v

end Field
end ProvableZdr.Llama2c.RunState
