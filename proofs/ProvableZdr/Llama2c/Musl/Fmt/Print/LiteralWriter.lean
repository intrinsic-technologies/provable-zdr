import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitLiteral
import ProvableZdr.Llama2c.Img.Evals260

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

noncomputable abbrev coreAt (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"printf_core", b, 0, ⟨v,body place_printf_core,m⟩,s⟩

abbrev literalPC := 0x40938c#64
abbrev literalFrame : Frame KernelData := Frame.call "printf_core" 19 (some ⟨64,literalPC⟩)
abbrev literalMem (m : KernelData) (B : BitVec 64) (n : Nat) :=
  memStore (memStore m (B+136#64) (u32 n)) (B-8#64) literalPC

/-- Live state of the actual literal write. R12 and R15 both carry the
length; RBX carries the cursor for the next iteration of the format parser. -/
structure LiteralChild (v : Regs) (m : KernelData) (B src file : BitVec 64) (n l : Nat) (d : Call) : Prop where
  source : word d.args 7 = src
  count : word d.args 6 = u64 l
  stream : word d.args 2 = file
  stack : d.rsp = B-8#64
  memory : d.mem = literalMem m B n
  bx : d.args[3]=v[3]
  bp : d.args[5]=v[5]
  r12 : d.args[12]=v[12]
  r13 : d.args[13]=v[13]
  r14 : d.args[14]=v[14]
  r15 : d.args[15]=v[15]
  df : d.args[22]=v[22]
  ctrl : savedControls d.args=savedControls v

private theorem link : place_printf_core.pc Fn.printf_core.code 63 = literalPC := by decide +kernel

theorem literalWrite {m v B p f n l}
    (bp : v[5].get 64 = B+320#64) (sp : v[4].get 64 = B)
    (src : v[14].get 64 = p) (file : v[0].get 64 = f)
    (len : v[12].get 64 = u64 l) (cnt : v[8].get 64 = u64 n) (fits : l ≤ intMax)
    (spill : Writable code m (B+136#64) 4) (push_ : Writable code m (B-8#64) 8)
    (s : List (Frame KernelData)) :
    ∃ d : Call, LiteralChild v m B p f n l d ∧
      (coreAt 18 Fn.printf_core.b18 v m s).blockStep image =
        .ofOption (Thread.enterFn image "__fwritex" d.args d.mem (literalFrame::s)) := by
  have push := (KeptBytes.store m (B+136#64) (u32 n)).writable push_
  have length : cbwSpec 64 ((u64 l).setWidth 32) = u64 l := by
    rw [narrowCount]; exact extendCount fits
  refine ⟨⟨?_,literalMem m B n⟩,?post,?edge⟩
  case edge =>
    rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b18_eval]
    scan_simp [bp,sp,len,cnt,src,file,narrowCount,spill,push,link,literalMem,extendCount fits]
    rfl
  case post =>
    refine ⟨?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    all_goals first | rfl | (call_norm; simp only [len,src,file,sp,narrowCount,length,extendCount fits])

end ProvableZdr.Llama2c.Musl.Fmt.Print
