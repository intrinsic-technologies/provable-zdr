import ProvableZdr.Llama2c.Musl.Fmt.Print.WritePayload

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

def DataReady {s writer} (choice : WriterChoice s writer) (m : KernelData)
    (v : Regs) (B next f p : BitVec 64) (n : Nat) (a : OutputPlan) (tail_ : KernelData → Prop) :=
  PayloadInput m B f p a ∧ ∀ child, PayloadSite v m B next f p n a child →
    PayloadUse choice m B f n a child tail_

structure PadDataFooter (m : KernelData) (B : BitVec 64) (n : Nat) (a : OutputPlan) : Prop where
  empty : a.payload.length=0
  count : memLoad m (B+96#64) 32=u32 n
  zero : memLoad m (B+128#64) 64=0
  fits : n≤intMax

def PadUse {s writer} (choice : WriterChoice s writer) (m : KernelData) (v : Regs)
    (B next f p : BitVec 64) (n : Nat) (a : OutputPlan) (d : Call) (tail_ : KernelData → Prop) :=
  WriterUse choice .padZero m d f [48] (fun o =>
    PadDataFooter o.store B n a ∧ DataReady choice o.store v B next f p n a tail_)

/-- The zero-precision path calls pad.part.0, returns through block 546
and issues the zero-length data writer before returning to the loop. -/
theorem compilePad {s writer} {choice : WriterChoice s writer} {t : Thread KernelData}
    {v m B p f next n a d tail_ finish rest cost budget}
    (site : PadSite v m B next f p n a d)
    (path : ReachesChild t d .padZero corePadFrame budget)
    (use : PadUse choice t.cursor.store v B next f p n a d tail_)
    (more : HeadTail choice B next f n a.count cost finish rest v tail_) :
    WriteProgram s writer choice.limit (max budget (max 48 (48+cost))) f finish ([48]::a.payload::rest) t := by
  apply use.issue path ⟨site.file,site.byte,site.one,site.zero,rfl⟩
  intro o abi dir ok
  obtain ⟨ft,data,writes⟩ := ok
  obtain ⟨child,hit,steps⟩ := afterPadData site abi (dir.trans site.df) data ft.empty ft.count ft.zero ft.fits
  refine ⟨block 546 Fn.printf_core.b546 o.values o.store,rfl,corePadResume abi site.ret,?_⟩
  exact compilePayload hit (.ofLocal (.core (by rfl)) steps) (writes child hit) more

end ProvableZdr.Llama2c.Musl.Fmt.Print
