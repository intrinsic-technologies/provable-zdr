import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillAcross
import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillWindow
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileZero

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec.Llama2c Composition Pipe Musl.Stdio

/-- Execute the scalar positive read through its actual native RET. The
    instruction suffix returns exactly one byte and retains any lookahead. -/
theorem scalarPositiveReturnWithPost {l s e as t q copied value prior tid} {r : PipeRequest l s e}
    {c v} (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩]) (inj : AllInjective t.external)
    (times : TimersExpired (ReadRequest.prepared c ReadLine.buffer) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)
    (pre : ReadRequest.Input c ReadLine.buffer 0) (layout : ReadFile.Layout c ReadLine.buffer)
    (ret : c.Returnable) (saved : ReadReply.Saved c v)
    (count : word c.args 2 = 1) (file : word c.args 7 = Musl.Stdio.stdin)
    (length : word v 5 = word c.args 2) (dst : word v 12 = word c.args 6)
    (result : (word v 0).toInt = value) (positive : 0 < value)
    (read : Readable c.mem ReadLine.buffer 1024)
    (apart : ∀ i < value.toNat, 0 < i → ∀ w ∈ ReadLine.userWrites c,
      Apart c.mem (ReadLine.buffer + BitVec.ofNat 64 i) 1 w.1 w.2) :
    ∃ o, ExecWithin Img.image 46 (ReadReply.fromKernel true v t.external) o ∧ c.Returns o ∧
      ReadFile.Positive c true ReadLine.buffer v t.external o ∧ word o.values 0 = 1 ∧
      (∃ b, (pipeBytes s l.ports.source)[0]? = some b ∧ memLoad o.store (ReadReply.lastByte c) 8 = b.toBitVec) ∧
      PipeInputWindow l {t with external := o.store} ((pipeBytes s l.ports.source).drop 1) := by
  have across := acrossScalarRead copy buffers times phase current
  have raw : 0 < (word v 0).toInt := result ▸ positive
  obtain ⟨o,path,abi,post⟩ := ReadFile.positive pre layout ret across raw saved length dst
  have reported : (word v 0).toNat = value.toNat := by
    have sign : (word v 0).msb = false := by simp [BitVec.msb_eq_toInt,show ¬ (word v 0).toInt < 0 by omega]
    rw [BitVec.toInt_eq_toNat_of_msb sign] at result
    omega
  refine ⟨o,path,abi,post,windowAfterScalarReturn copy reading buffers inj (by omega) queue post count file
    saved.sp reported (across.read read) ?_⟩
  exact fun i hi nz w hw => Apart.of_space' across.space (apart i hi nz w hw)

theorem scalarPositiveReturn {l s e as t q copied value prior tid} {r : PipeRequest l s e}
    {c v} (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩]) (inj : AllInjective t.external)
    (times : TimersExpired (ReadRequest.prepared c ReadLine.buffer) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)
    (pre : ReadRequest.Input c ReadLine.buffer 0) (layout : ReadFile.Layout c ReadLine.buffer)
    (ret : c.Returnable) (saved : ReadReply.Saved c v)
    (count : word c.args 2 = 1) (file : word c.args 7 = Musl.Stdio.stdin)
    (length : word v 5 = word c.args 2) (dst : word v 12 = word c.args 6)
    (result : (word v 0).toInt = value) (positive : 0 < value)
    (read : Readable c.mem ReadLine.buffer 1024)
    (apart : ∀ i < value.toNat, 0 < i → ∀ w ∈ ReadLine.userWrites c,
      Apart c.mem (ReadLine.buffer + BitVec.ofNat 64 i) 1 w.1 w.2) :
    ∃ o, ExecWithin Img.image 46 (ReadReply.fromKernel true v t.external) o ∧ c.Returns o ∧
      word o.values 0 = 1 ∧
      (∃ b, (pipeBytes s l.ports.source)[0]? = some b ∧ memLoad o.store (ReadReply.lastByte c) 8 = b.toBitVec) ∧
      PipeInputWindow l {t with external := o.store} ((pipeBytes s l.ports.source).drop 1) := by
  obtain ⟨o,path,abi,_,kept⟩ := scalarPositiveReturnWithPost copy reading buffers inj times phase current
    queue pre layout ret saved count file length dst result positive read apart
  exact ⟨o,path,abi,kept⟩

/-- A zero or errno answer executes the native failure epilogue, including
    the errno store and FILE flag update from that particular reply. -/
theorem scalarNonpositiveReturn {l s e as t q copied value prior tid} {r : PipeRequest l s e}
    {c v} (copy : ReadCopy r as t q copied value) (buffers : r.buffers = [⟨0x4177e8,1024⟩])
    (times : TimersExpired (ReadRequest.prepared c ReadLine.buffer) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid)
    (pre : ReadRequest.Input c ReadLine.buffer 0) (layout : ReadFile.Layout c ReadLine.buffer)
    (scratch : ReadFile.Scratch c ReadLine.buffer) (ret : c.Returnable) (saved : ReadReply.Saved c v)
    (result : (word v 0).toInt = value) (raw : value = 0 ∨ -4095 ≤ value ∧ value < 0) :
    ∃ o, ExecWithin Img.image 32 (ReadReply.fromKernel true v t.external) o ∧ c.Returns o ∧
      ReadFile.Zero c true v t.external o := by
  apply ReadFile.zero pre layout scratch ret (acrossScalarRead copy buffers times phase current) _ saved
  rcases raw with zero | err
  · left; apply BitVec.eq_of_toInt_eq; simpa [zero] using result
  · right
    unfold Musl.ErrorResult
    change 18446744073709547520 < (word v 0).toNat
    unfold BitVec.toInt at result
    split at result <;> omega

end ProvableZdr.Llama2c.ChatLoop.Prompt
