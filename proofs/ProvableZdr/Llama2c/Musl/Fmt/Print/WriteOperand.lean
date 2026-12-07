import ProvableZdr.Llama2c.Musl.Fmt.Print.WritePrefix
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDirective
import ProvableZdr.Llama2c.Musl.Fmt.Print.IntDirective
import ProvableZdr.Llama2c.Musl.Fmt.Print.Release

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- Writer and operand memory obligations at block 20. For strings the
boundary retains the scan footprint and the surviving C-string bytes. -/
def OperandReady {s writer} (choice : WriterChoice s writer) (v : Regs) (m : KernelData)
    (B fmt f : BitVec 64) (n : Nat) (tail_ : KernelData → Prop) : Operand → Prop
  | .str p bs => ∃ ap base i, StringArgInput m B fmt f ap base p i bs n ∧
      ∀ mid d, KeptBytes (dispatched m B ap .pointer i base) mid (stringChanges B) →
        ProvableZdr.Llama2c.CString mid p bs → memLoad mid (B+136#64) 32=u32 bs.length →
        PrefixSite v mid B (fmt+1#64+1#64) f p n (stringOutput bs) d →
        PrefixUse choice m v B (fmt+1#64+1#64) f p n (stringOutput bs) d tail_
  | .int x => ∃ ap base i, IntArgInput m B fmt f ap base i x n ∧
      let mid := decimalStores (dispatched m B ap .int i base) B x
      ∀ d, PrefixSite v mid B (fmt+1#64+1#64) f (digitBase B x) n (intOutput x) d →
        PrefixUse choice m v B (fmt+1#64+1#64) f (digitBase B x) n (intOutput x) d tail_

def Operand.scanCost : Operand → Nat
  | .str _ bs => 9*bs.length
  | .int _ => 0

theorem compileOperand {s writer} {choice : WriterChoice s writer} {v m B fmt f n tail_ finish rest cost}
    (aligned : AlignedRead) (a : Operand) (regs : BeforeDirective v B fmt n)
    (ok : OperandReady choice v m B fmt f n tail_ a)
    (more : HeadTail choice B (fmt+1#64+1#64) f n a.output.count cost finish rest v tail_) :
    WriteProgram s writer choice.limit (1100+a.scanCost+cost) f finish (a.output.chunks++rest)
      (block 20 Fn.printf_core.b20 v m) := by
  cases a with
  | str p bs =>
    obtain ⟨ap,base,i,input,writes⟩ := ok
    obtain ⟨mid,d,site,_,stores,str,precision,path⟩ := stringDirectiveFields aligned input regs
    exact (compilePrefix site (.ofLocal (.core (by rfl)) path) (writes mid d stores str precision site) more).mono
      (Nat.le_refl _) (by change max (651+9*bs.length) (80+cost)≤1100+9*bs.length+cost; omega)
  | int x =>
    obtain ⟨ap,base,i,input,writes⟩ := ok
    obtain ⟨d,site,_,path⟩ := intDirective input regs
    exact (compilePrefix site (.ofLocal (.core (by rfl)) path) (writes d site) more).mono (Nat.le_refl _)
      (by change max 1051 (80+cost)≤1100+0+cost; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Print
