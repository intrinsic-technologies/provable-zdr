import LinuxUserProofs.VM.GrowthSite
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.BuildTokenizer.Represented
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem wordValue {v : Value} (width : v.width=64) : v=⟨64,v.get 64⟩ := by
  obtain ⟨n,bits⟩ := v
  change n=64 at width
  subst n
  rfl

private noncomputable def atPC (func : Sym) (label index : Nat) : RegMap :=
  match h : image.entry func with
  | some e => (((instrs.fn func e h).instrs label).drop index).2.map
  | none => []

private theorem atReg {t : Thread KernelData} {func label index r j x}
    (fn : t.fn=func) (block : t.label=label) (pc : t.index=index)
    (live : (r,j)∈atPC func label index) (value : t.cursor.scope[j]?=some x) :
    Thread.RegIs instrs.knows t r x := by
  refine ⟨j,?_,value⟩
  subst func; subst label; subst index
  unfold atPC at live
  split at live
  · rename_i e h
    rw [instrs.knows_of h]; exact live
  · contradiction

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- .movsb RSI RDI at 0x40c4c6. The source is read before translating the unmapped destination. -/
theorem movsb {u : Thread KernelData} {src : BitVec 64} (fn : u.fn="memcpy") (label : u.label=6) (pc : u.index=0)
    (rsi : u.cursor.scope[6]?=some ⟨64,src⟩) (rdi : u.cursor.scope[7]?=some ⟨64,0⟩)
    (read : Readable u.cursor.store src 1) (page : (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none) :
    (Thread.RegIs instrs.knows u 6 ⟨64,src⟩ ∧ Thread.RegIs instrs.knows u 7 ⟨64,0⟩ ∧ Readable u.cursor.store src 1) ∧
      (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none := by
  exact ⟨⟨atReg fn label pc (by decide +kernel) rsi,atReg fn label pc (by decide +kernel) rdi,read⟩,page⟩

/-- .repMovsq RSI RDI RCX at 0x40c4be, on the first positive iteration. -/
theorem repMovsq {u : Thread KernelData} {src count : BitVec 64} (fn : u.fn="memcpy") (label : u.label=4) (pc : u.index=0)
    (rsi : u.cursor.scope[6]?=some ⟨64,src⟩) (rdi : u.cursor.scope[7]?=some ⟨64,0⟩)
    (rcx : u.cursor.scope[1]?=some ⟨64,count⟩) (positive : count≠0)
    (read : Readable u.cursor.store src 8) (page : (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none) :
    ((Thread.RegIs instrs.knows u 6 ⟨64,src⟩ ∧ Thread.RegIs instrs.knows u 7 ⟨64,0⟩ ∧ Readable u.cursor.store src 8) ∧
      Thread.RegIs instrs.knows u 1 ⟨64,count⟩ ∧ count≠0) ∧ (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none := by
  exact ⟨⟨⟨atReg fn label pc (by decide +kernel) rsi,atReg fn label pc (by decide +kernel) rdi,read⟩,
    atReg fn label pc (by decide +kernel) rcx,positive⟩,page⟩

/-- .movSibByte R12 RBP at 0x40eff0. The final scalar destination is 0+1−1. -/
theorem scalar {u : Thread KernelData} (fn : u.fn="__stdio_read") (label : u.label=14) (pc : u.index=3)
    (r12 : u.cursor.scope[12]?=some ⟨64,0⟩) (rbp : u.cursor.scope[5]?=some ⟨64,1⟩)
    (page : (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none) :
    (Thread.RegIs instrs.knows u 12 ⟨64,0⟩ ∧ Thread.RegIs instrs.knows u 5 ⟨64,1⟩) ∧
      (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none :=
  ⟨⟨atReg fn label pc (by decide +kernel) r12,atReg fn label pc (by decide +kernel) rbp⟩,page⟩

/-- Address-size projection at the image's represented map, matching
    upstream StoreForm's Thread.RegWordIs before the pin update. -/
def WordAt (u : Thread KernelData) (reg : Nat) (x : BitVec 64) : Prop :=
  ∃ j, (reg,j)∈instrs.knows u ∧ u.cursor.scope[j]?.map (Value.get 64)=some x

theorem wordAt {u : Thread KernelData} {reg x} (h : Thread.RegIs instrs.knows u reg x) :
    WordAt u reg (x.get 64) := by
  obtain ⟨j,member,slot⟩ := h
  exact ⟨j,member,by rw [slot]; rfl⟩

/-- .movR14 R14 at 0x4044a4 uses the word preserved by malloc's ABI. -/
theorem table {u : Thread KernelData} {v : Value} (fn : u.fn="build_tokenizer") (label : u.label=17) (pc : u.index=3)
    (r14 : u.cursor.scope[14]?=some v) (zero : v.get 64=0) (page : (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none) :
    WordAt u 14 0 ∧ (LinuxUserProofs.Memory.space u.cursor.store).mappingAt? 0=none :=
  ⟨zero ▸ wordAt (atReg fn label pc (r:=14) (by decide +kernel) r14),page⟩

end ProvableZdr.Llama2c.BuildTokenizer.Represented
