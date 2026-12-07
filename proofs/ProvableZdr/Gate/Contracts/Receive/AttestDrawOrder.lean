import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.SegmentLayout

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs Standards.SECG.ECC

/-- Use the installed PID 1 mapping and the returned count to recover the
exact bytes observed by the getrandom transcript at the reply edge. -/
theorem attest_draw_returned_bytes {h} {e : Edge} {c : Call}
    (m : Control.MachineControl h e.after) {t : Task} (present : e.after.external.task? pid1 = some t)
    (pid : c.tid = pid1) (ptr : c.args.arg1.toNat = 0x4479f0) (count : c.result = some 32) :
    ∃ seed, seed.size = 32 ∧ returnedBytes e c c.args.arg1 = some seed := by
  obtain ⟨_,_,_,space,_,vm,_⟩ := m.images.source
  have mapped : e.after.external.space? t.space = some space := m.images.taskSpace _ present ▸ vm
  obtain ⟨seed,size,bytes⟩ := CallSetup.observed_bytes present mapped 0x4479f0 32 (by decide) (fun i => by
    have read := m.images.gateBssReadable present (addr := 0x4479f0+i.val) (by omega) (by have := i.isLt; omega)
    have user : AddressSpace.isUserAddress (0x4479f0+i.val) = true := by
      change decide (_ < 2^47-4096) = true; exact decide_eq_true (by have := i.isLt; omega)
    simpa [Control.gateByte,present,mapped,user] using read)
  refine ⟨seed,size,?_⟩
  unfold bytesAt at bytes
  simpa [returnedBytes,count,pid,ptr,guard,size] using bytes

/-- On the prefix before the first successful scalar draw, rejection of each
earlier candidate rules out a selected secret and therefore any NSM request. -/
theorem attest_before_draw {pre s w} (inv : Invariant installed pre s w)
    (reject : ∀ b ∈ (rxAt installed pre).draws, Keys.decodeSecret Hpke.domain b = none) :
    sk (rxAt installed pre) = none ∧ nsmRequests installed (history pre) = [] := by
  have empty : sk (rxAt installed pre) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro b mem
    have member := List.mem_of_mem_take ((List.takeWhile_sublist _).subset mem)
    simp [reject b member]
  refine ⟨empty,?_⟩
  rcases inv.endpoint.nsm with none | ⟨_,_,_,_,secret,_⟩
  · exact none
  · rw [empty] at secret; contradiction

/-- The transcript order is the execution order. A successful draw splits the
list exactly at this edge; intervening or later entropy calls may follow it. -/
theorem attest_draw_split {pre post : List Edge} {draw : Edge} {c : Call} {key : ByteArray}
    (call : draw.call = some c) (parent : c.tid = pid1) (number : c.nr = 318)
    (seen : returnedBytes draw c c.args.arg1 = some key) :
    (rxAt installed (pre ++ draw :: post)).draws =
      (rxAt installed pre).draws ++ key :: (rxAt installed post).draws := by
  simp [rxAt,received,List.filterMap_append,call,parent,number,seen,guard]

end ProvableZdr.Gate.Proof.Receive
