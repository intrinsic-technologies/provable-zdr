import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutMeter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

abbrev charged (s : Session) (n : Nat) (P : KernelData → Prop) (m : KernelData) :=
  P m ∧ outputUsed s m≤n

/-- The last literal is the only positive-size writer on the label path.
The continuation at the format NUL has no further memory effects. -/
theorem chargeLiteral {s sink} {w : WriterChoice sink (stdoutWriter s)} {c B ap f total R lit fmt m start}
    (h : EmitReady w c B f total R [.literal lit] fmt 0 0 m)
    (layout : MeterLayout m B ap) (spent : outputUsed s m≤start) :
    EmitReady w c B f total (charged s (start+lit.length) R) [.literal lit] fmt 0 0 m := by
  obtain ⟨input,pos,fit,issue⟩ := h
  refine ⟨input,pos,fit,?_⟩
  intro v origin regs d site
  have use := issue v origin regs d site
  have same := layout.quiet (s:=s) site.footprint (by meter_range)
  apply meterWrite use site.length (same ▸ spent)
  intro o _ _ after_ cost
  exact ⟨after_.1,after_.2.1,after_.2.2,cost⟩

/-- Account for the empty conversion prefix, then the actual string write.
The two setup stores between them leave the static output windows intact. -/
theorem chargeStringPrefix {s sink} {w : WriterChoice sink (stdoutWriter s)} {v m B next f p n d bs ap c total R start}
    (use : PrefixUse w m v B next f p n (stringOutput bs) d
      (EmitReady w c B f total R [] next n (stringOutput bs).count))
    (layout : MeterLayout d.mem B ap) (fr : Region d.mem B 336)
    (sp : d.rsp=B-8#64) (zero : word d.args 6=0) (spent : outputUsed s d.mem≤start) :
    PrefixUse w m v B next f p n (stringOutput bs) d
      (EmitReady w c B f total (charged s (start+bs.length) R) [] next n (stringOutput bs).count) := by
  apply meterWrite use zero spent
  intro o rs post after_ cost
  have view := (emptyWriterMemory use fr sp zero post).1
  have g := layout.move view
  refine ⟨after_.1,?_,fun bad => by contradiction⟩
  intro plain
  obtain ⟨data,children⟩ := after_.2.1 plain
  refine ⟨data,fun child site => ?_⟩
  have kept : KeptBytes o.store child.mem [(B+136#64,4),(B-8#64,8)] := by
    rw [site.memory]; exact (KeptBytes.store o.store (B+136#64) (u32 n)).trans (KeptBytes.store ..)
  have same := g.quiet (s:=s) kept (by meter_range)
  have prior : outputUsed s child.mem≤start := same ▸ cost
  apply meterWrite (children child site) site.length prior
  intro mid _ _ after_ final
  exact ⟨after_.1,after_.2.1,after_.2.2,final⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
