import ProvableZdr.Llama2c.Musl.Fmt.Print.WritePadding

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

def PrefixUse {s writer} (choice : WriterChoice s writer) (before : KernelData) (v : Regs)
    (B next f p : BitVec 64) (n : Nat) (a : OutputPlan) (d : Call) (tail_ : KernelData → Prop) :=
  WriterUse choice .direct before d f a.sign (fun o => PrefixFooter o.store B n a ∧
    (a.pad=false → DataReady choice o.store v B next f p n a tail_) ∧
    (a.pad=true → memLoad o.store (B+144#64) 64=f ∧ Writable code o.store (B-8#64) 8 ∧
      ∀ child, PadSite v o.store B next f p n a child → PadUse choice o.store v B next f p n a child tail_))

/-- Compose the prefix with the optional ASCII zero and the data call.
The choice is the branch selected by the machine's precision comparison. -/
theorem compilePrefix {s writer} {choice : WriterChoice s writer} {t : Thread KernelData}
    {v m B p f next n a d tail_ finish rest cost budget}
    (site : PrefixSite v m B next f p n a d)
    (path : ReachesChild t d .direct OutputSite.prefix_.frame budget)
    (use : PrefixUse choice t.cursor.store v B next f p n a d tail_)
    (more : HeadTail choice B next f n a.count cost finish rest v tail_) :
    WriteProgram s writer choice.limit (max budget (80+cost)) f finish (a.chunks++rest) t := by
  cases hp : a.pad with
  | false =>
    simp only [OutputPlan.chunks,hp,Bool.false_eq_true,↓reduceIte,List.nil_append,List.cons_append]
    apply use.issue path ⟨site.file,site.length,site.source ▸ site.bytes⟩
    intro o abi dir ok
    obtain ⟨ft,direct,_⟩ := ok
    obtain ⟨data,writes⟩ := direct hp
    obtain ⟨child,hit,steps⟩ := afterPrefixData site abi ft hp (dir.trans site.df) data
    refine ⟨block 539 Fn.printf_core.b539 o.values o.store,rfl,outputResume .prefix_ abi site.ret,?_⟩
    exact (compilePayload hit (.ofLocal (.core (by rfl)) steps) (writes child hit) more).mono (Nat.le_refl _) (by omega)
  | true =>
    simp only [OutputPlan.chunks,hp,↓reduceIte,List.nil_append,List.cons_append]
    rw [show ascii "0"=([48] : Bytes) by decide +kernel]
    apply use.issue path ⟨site.file,site.length,site.source ▸ site.bytes⟩
    intro o abi dir ok
    obtain ⟨ft,_,pad⟩ := ok
    obtain ⟨file,push,writes⟩ := pad hp
    obtain ⟨child,hit,steps⟩ := afterPrefixPad site abi ft hp (dir.trans site.df) file push
    refine ⟨block 539 Fn.printf_core.b539 o.values o.store,rfl,outputResume .prefix_ abi site.ret,?_⟩
    exact (compilePad hit (.ofLocal (.core (by rfl)) steps) (writes child hit) more).mono (Nat.le_refl _) (by omega)

end ProvableZdr.Llama2c.Musl.Fmt.Print
