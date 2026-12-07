import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

abbrev meterRanges (B ap : BitVec 64) : List Range :=
  argumentWrites B ap ++ stringChanges B ++ [(B+136#64,4)]

structure MeterLayout (m : KernelData) (B ap : BitVec 64) : Prop where
  away : ∀ q ∈ [stdout,stderr], Away m q Stdio.fileBytes (meterRanges B ap)
  link : Apart m B 336 (B-8#64) 8

theorem MeterLayout.move {m k B ap} (g : MeterLayout m B ap) (space : Memory.space k=Memory.space m) :
    MeterLayout k B ap := ⟨fun q h w hw => Apart.of_space' space (g.away q h w hw),Apart.of_space' space g.link⟩

theorem MeterLayout.quiet {m k B ap ws s} (g : MeterLayout m B ap) (frame : KeptBytes m k ws)
    (inRange : ∀ w∈ws, w∈meterRanges B ap) : outputUsed s k=outputUsed s m :=
  stackOutputUsed frame (fun q h w hw => g.away q h w (inRange _ hw))

macro "meter_range" : tactic => `(tactic| (
  intro w hw
  simp only [meterRanges,argumentWrites,parserWrites,List.mem_append,List.mem_cons,List.mem_singleton] at *
  grind))

theorem meterWrite {s sink} {choice : WriterChoice sink (stdoutWriter s)} {before d f bs P Q}
    (use : WriterUse choice .direct before d f bs P) {n}
    (amount : word d.args 6=u64 bs.length) (room : outputUsed s d.mem≤n)
    (next : ∀ o rs, (stdoutWriter s).post (choice.context .direct d) o rs →
      P o → outputUsed s o.store≤n+bs.length → Q o) :
    WriterUse choice .direct before d f bs Q := by
  refine {use with returned := ?_}
  intro o rs post
  obtain ⟨abi,df,eff,after_⟩ := use.returned o rs post
  have cost := stdoutWriteCost (d:=d) use.pre post
  rw [amount] at cost
  have le : (u64 bs.length).toNat≤bs.length := Nat.mod_le ..
  exact ⟨abi,df,eff,next o rs post after_ (by omega)⟩

/-- The literal call writes the count and return link below the argument
pointer. Empty fitting copies also leave this stack word intact. -/
theorem literalVa {m v B p f lit d n ap} (layout : MeterLayout m B ap) (fr : Region m B 336)
    (slot : memLoad m (B+120#64) 64=ap) (site : LiteralSite v m B p f n lit d) :
    memLoad d.mem (B+120#64) 64=ap := by
  rw [site.memory]
  unfold literalMem roomStore
  scan_simp [Region.loadInside (q:=B-8#64) fr literalPC layout.link,fr.skipL,slot]

theorem emptyWriterMemory {s sink} {choice : WriterChoice sink (stdoutWriter s)} {before d f P B}
    (use : WriterUse choice .direct before d f [] P)
    (fr : Region d.mem B 336) (sp : d.rsp=B-8#64) (zero : word d.args 6=0)
    {o rs} (post : (stdoutWriter s).post (choice.context .direct d) o rs) :
    Memory.space o.store=Memory.space d.mem ∧ memLoad o.store (B+120#64) 64=memLoad d.mem (B+120#64) 64 := by
  have q : d.rsp+128#64=B+120#64 := by rw [sp]; bv_omega
  have low := (fr.rdL (a:=120#64) (len:=8) rfl (by decide)).1
  have h := stdoutEmptyFrame (d:=d) use.pre post zero (q ▸ low)
  rwa [q] at h

end ProvableZdr.Llama2c.Musl.Fmt.Print
