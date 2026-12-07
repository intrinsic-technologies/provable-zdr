import ProvableZdr.Gate.Contracts.CallSetup.RegisterPath
import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyCall

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge X86 X86.UserProcess X86Proofs

private theorem history_machine {pre : List Edge} {s w} (inv : Invariant installed pre s w)
    (e : Edge) (mem : e ∈ pre) : ∃ h, Control.MachineControl h e.before := by
  obtain ⟨n,atEdge⟩ := List.getElem?_of_mem mem
  obtain ⟨_,src⟩ := inv.prefix n e atEdge
  exact ⟨_,src.endpoint.refined.machine⟩

/-- Follow an indexed CALL through the first return of the shared memcpy.
The CALL's stack write is the only additional store before memcpy starts. -/
theorem attest_called_move {pre post : List Edge} {call : Edge} {t w i}
    (site : AttestMove) (inv : Invariant installed (pre ++ call :: post) t w)
    (solo : Solo pid1 call.before) (active : Control.selected call.before)
    (pc : call.before.RIP = site.callPC) (run : call.decision = .run i)
    (finish : t.RIP = 0x40681e)
    (first : ∀ e ∈ post, ∀ i, e.decision = .run i → e.before.RIP ≠ 0x40681e)
    (si : call.before.regValue .rsi = BitVec.ofNat 64 site.source)
    (di : call.before.regValue .rdi = BitVec.ofNat 64 site.dest)
    (dx : call.before.regValue .rdx = BitVec.ofNat 64 site.count)
    (j : Fin site.count) {v : UInt8} (read : Control.gateByte call.before (site.source+j.val) = some v)
    (stack : ∀ k < 8, (pushAddr call.before + BitVec.ofNat 64 k).toNat ≠ site.source+j.val) :
    Control.gateByte t (site.dest+j.val) = some v := by
  obtain ⟨_,src⟩ := inv.prefix pre.length call (by simp)
  obtain ⟨step,path⟩ := last_segment inv.reached
  rw [run] at step
  obtain ⟨entry,si',di',dx',mem,frame⟩ := attest_memcpy_call src.endpoint.refined.machine active site pc i step
  exact attest_move_history site path (solo.of_tables (by unfold KernelTables; rw [mem]))
    (fun d h => history_machine inv d (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    entry finish first (si'.trans si) (di'.trans di) (dx'.trans dx) j ((frame _ stack).trans read)

end ProvableZdr.Gate.Contracts.Wire
