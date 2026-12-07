import ProvableZdr.Gate.Contracts.Receive.AttestDrawReply
import ProvableZdr.Gate.Contracts.Receive.AttestDrawHistory

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CallSetup

/-- At the first successful block instruction, join its measured comparison,
the matched syscall and the actual seed slot. Every later edge up to that
instruction preserves the exact 32 bytes observed by the transcript. -/
theorem attest_draw_at_matched_slot (coverage : GateTransferCoverage)
    (joined : GetrandomContinuation) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401462) (slot : s.regValue .rbp = 0x4479f0) :
    ∃ pre draw mid c seed, h = pre ++ draw :: mid ∧ draw.call = some c ∧ c.tid = pid1 ∧
      c.nr = 318 ∧ c.args.arg1.toNat = 0x4479f0 ∧ seed.size = 32 ∧
      returnedBytes draw c c.args.arg1 = some seed ∧
      ∀ e ∈ mid, ∀ j < 32, Control.gateByte e.after (0x4479f0+j) = Control.gateByte e.before (0x4479f0+j) := by
  obtain ⟨before,cmp,after,v,cut,arch,active,_,ip,ax,bp,stable⟩ := attest_draw_guard_history inv sel pc coverage
  obtain ⟨pre,draw,suffix,c,split,called,pid,nr,whereAt,result,kept⟩ :=
    attest_draw_reply_from_call coverage joined arch active ip
  have ptr : c.args.arg1.toNat = 0x4479f0 := by rw [whereAt,bp,slot]; rfl
  have count : c.result = some 32 := by rw [result,ax]; rfl
  obtain ⟨_,atDraw⟩ := attest_after_edge (e := draw) (split ▸ arch)
  obtain ⟨task,found,_⟩ := atDraw.endpoint.pid1Process.task
  obtain ⟨seed,size,bytes⟩ := attest_draw_returned_bytes atDraw.endpoint.refined.machine found pid ptr count
  refine ⟨pre,draw,suffix ++ cmp :: after,c,seed,by simp [cut,split,List.append_assoc],called,pid,nr,ptr,size,bytes,?_⟩
  intro e mem j _
  rcases List.mem_append.mp mem with left | right
  · exact kept e left _
  · exact stable e right _

end ProvableZdr.Gate.Proof.Receive
