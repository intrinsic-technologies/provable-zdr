import ProvableZdr.Llama2c.Musl.Stdio.FileAccess
import ProvableZdr.Llama2c.Img.Evals347
import ProvableZdr.Llama2c.Img.Evals348

namespace ProvableZdr.Llama2c.Musl.Stdio.FileClear
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev Ptr := BitVec 64
abbrev dst (c : Call) := word c.args 7
abbrev addr (c : Call) (i : Nat) := dst c+BitVec.ofNat 64 (8*i)
abbrev writes (c : Call) : List Range := [(dst c,232)]

structure Entry (c : Call) : Prop where
  file : FileAccess c.mem (dst c)
  aligned : (dst c).toNat % 16=0
  byte : (word c.args 6).setWidth 8=0
  size : word c.args 2=232
  df : c.args[22].get 1=0
  ret : c.Returnable
  apart : Apart c.mem c.rsp 8 (dst c) 232

/-- The large aligned path first stores at offset 224, then uses REP STOSQ
to cover all 29 words, including the final word a second time. -/
def clear (c : Call) : Nat → KernelData
  | 0 => memStore c.mem (addr c 28) (0 : Ptr)
  | n+1 => memStore (clear c n) (addr c n) (0 : Ptr)

theorem frame {c} (e : Entry c) {i : Nat} (fit : i≤29) : KeptBytes c.mem (clear c i) (writes c) := by
  induction i with
  | zero =>
    exact e.file.storeField (KeptBytes.refl _ _) 224 64 (0 : Ptr) (by decide) (by decide)
  | succ i ih =>
    have prev := ih (by omega)
    exact e.file.storeField prev (8*i) 64 (0 : Ptr) (by change 8*i+8≤232; omega) (by decide)

theorem wordZero {c} (e : Entry c) {i : Nat} (fit : i≤29) (j : Nat) (done_ : j<i) :
    memLoad (clear c i) (addr c j) 64=0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    have prev := frame e (show i≤29 by omega)
    by_cases last : j=i
    · subst j
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (prev.writable
        (e.file.writeAt (8*i) 8 (by omega) (by decide)))
    · have a := e.file.apartAt (8*j) 8 (8*i) 8 (by omega) (by omega) (by decide) (by decide) (Or.inl (by omega))
      have low := (e.file.readAt (8*j) 8 (by omega) (by decide)).1
      exact (memLoad_memStore_apart_kernel (clear c i) (0 : Ptr) low (Apart.of_space' prev.space a)).trans (ih (by omega) (by omega))

/-- Any byte of the allocated FILE header is zero on return. -/
theorem byteZero {c} (e : Entry c) (off : Nat) (fit : off<232) :
    memLoad (clear c 29) (dst c+BitVec.ofNat 64 off) 8=0 := by
  let j := off/8
  let lane := off%8
  have hj : j<29 := by unfold j; omega
  have hl : lane<8 := Nat.mod_lt _ (by decide)
  have eq : 8*j+lane=off := Nat.div_add_mod _ _
  have x := extractLsb'_memLoad (clear c 29) (addr c j) (n:=64) (8*lane) 8 (by omega) (by decide) (by omega)
  rw [wordZero e (by decide) j hj] at x
  have atByte : addr c j + BitVec.ofNat 64 lane = dst c + BitVec.ofNat 64 off := by
    rw [←eq]; unfold addr; rw [BitVec.ofNat_add,BitVec.add_assoc]
  simpa [atByte] using x.symm

set_option maxRecDepth 8192 in
theorem lookup : image.func "memset"=some (Fn.memset.ir place_memset) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.memset.fn,place_memset⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="memset")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"memset",i,0,⟨v,body place_memset,m⟩,[]⟩

structure Live (c : Call) (i : Nat) (v : Regs) : Prop where
  ptr : word v 7=addr c i
  count : word v 1=BitVec.ofNat 64 (29-i)
  zero : word v 0=0
  base : word v 8=dst c
  sp : word v 4=c.rsp
  df : v[22]=c.args[22]
  saved : CalleeSavedKept c.args v

end ProvableZdr.Llama2c.Musl.Stdio.FileClear
