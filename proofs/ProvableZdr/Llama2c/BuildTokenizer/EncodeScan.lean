import ProvableZdr.Llama2c.BuildTokenizer.EncodeInput
import ProvableZdr.Llama2c.BuildTokenizer.EncodeScanEdges
import ProvableZdr.Llama2c.BuildTokenizer.EncodeScanTest
import ProvableZdr.Llama2c.BuildTokenizer.EncodeProbe

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Calls.Tokenizer Img.Fn.encode Musl.Fmt

def InputLayout.probeWrites (g : InputLayout) : List Range :=
  [(g.sp-8,8),(g.buf,57),(g.sp-8-BitVec.ofNat 64 sprintfFrame,sprintfFrame)]++SearchSite.merge.stackWrites g.sp

def InputLayout.scoreWrites (g : InputLayout) : List Range := [(g.sp+4,4),(g.sp+8,4)]
def InputLayout.passWrites (g : InputLayout) := g.probeWrites++g.scoreWrites
def InputLayout.mergeWrites (g : InputLayout) := g.passWrites++emitWrites g.array g.num

structure PassAt (g : InputLayout) (ids : List Nat) (winner : Option (Candidate ids)) (i : Nat) (v : Regs) (m : KernelData) : Prop where
  regs : g.RegsAt v
  frame : KeptBytes g.seed m g.mergeWrites
  stored : Stored m g.array g.num ids
  candidate : WinnerAt winner v m
  cursor : word v 15=BitVec.ofNat 64 i

private theorem passKept {g ids win i v w m} (h : PassAt g ids win i v m) (held : RegistersKeptBut [0,19] v w) :
    PassAt g ids win i w m := by
  have keep (j : Nat) (lt : j<Reg.count) (live : j∉([0,19]:List Nat)) : word w j lt=word v j lt := congrArg (Value.get 64) (held.get j lt live)
  exact ⟨h.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all)),h.frame,h.stored,
    ⟨by rw [keep 3 (by decide) (by decide)]; exact h.candidate.pos,
     by rw [keep 4 (by decide) (by decide)]; exact h.candidate.id⟩,(keep 15 (by decide) (by decide)).trans h.cursor⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
