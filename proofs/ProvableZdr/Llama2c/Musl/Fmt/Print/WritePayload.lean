import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterUse
import ProvableZdr.Llama2c.Musl.Fmt.Print.AfterPrefix
import ProvableZdr.Llama2c.Musl.Fmt.Print.Loop

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

abbrev HeadTail {s writer} (choice : WriterChoice s writer) (B p f : BitVec 64)
    (n prev cost : Nat) (finish : Output → Prop) (rest : List Bytes)
    (v : Regs) (ready : KernelData → Prop) :=
  ∀ w m, HeadRegs w B p n prev → w[22]=v[22] → savedControls w=savedControls v → ready m →
    WriteProgram s writer choice.limit cost f finish rest (block 14 Fn.printf_core.b14 w m)

def PayloadUse {s writer} (choice : WriterChoice s writer) (before : KernelData)
    (B f : BitVec 64) (n : Nat) (a : OutputPlan) (d : Call) (tail_ : KernelData → Prop) :=
  WriterUse choice .direct before d f a.payload (fun o => LiteralFooter o.store B n ∧ tail_ o.store)

/-- Run the data writer and its real return block, then continue at the
format loop with the payload width in the previous-width register. -/
theorem compilePayload {s writer} {choice : WriterChoice s writer} {t : Thread KernelData}
    {v m B p f next n a d tail_ finish rest cost budget}
    (site : PayloadSite v m B next f p n a d)
    (path : ReachesChild t d .direct OutputSite.data_.frame budget)
    (use : PayloadUse choice t.cursor.store B f n a d tail_)
    (more : HeadTail choice B next f n a.count cost finish rest v tail_) :
    WriteProgram s writer choice.limit (max budget (48+cost)) f finish (a.payload::rest) t := by
  apply use.issue path ⟨site.file,site.length,site.source ▸ site.bytes⟩
  intro o abi dir ok
  obtain ⟨ft,tailReady⟩ := ok
  obtain ⟨w,mem,steps,eq,regs,df,ctrl⟩ := payloadNext site abi ft.fr ft.count ft.fit
  subst mem
  have prog := more w o.store regs ((df.trans dir).trans site.df) ctrl tailReady
  refine ⟨block 553 Fn.printf_core.b553 o.values o.store,rfl,outputResume .data_ abi site.ret,?_⟩
  exact prog.prefix (.core (by rfl)) steps (SuccessfulBytes.refl s f o.store)

end ProvableZdr.Llama2c.Musl.Fmt.Print
