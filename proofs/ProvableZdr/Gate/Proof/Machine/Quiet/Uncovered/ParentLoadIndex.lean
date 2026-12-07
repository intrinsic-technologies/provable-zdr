import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadCreateRow
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSwitch
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSpan

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Sub.Kept

/-- Preserve each byte from the LOAD marker to the creating open, including retries. -/
theorem create_zero {h s w a} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fdc) (addr : IndexByte a) : Control.gateByte s a = some 0 := by
  have pos : ∃ p ∈ loadCreateRow.live, onSpan h (Machine.ThreadContext.capture s) p :=
    ⟨⟨0x400fbf,0x400fe5,[]⟩,by decide,by change 0x400fbf ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x400fe5; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,on,anchor,_,_,stay,_⟩ := Row.holds_regs_src loadCreateRow loadCreate_closed
    (by simp [loadCreateRow]) rfl (by simp [loadCreateRow]) inv src _ (here_capture sel) pos
  have ip : e.before.RIP = 0x400fb8 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · simp [loadCreateRow] at bad
  have priorSrc := src_prefix src cut
  have start := load_marker_zero prior priorSrc on ip addr
  obtain ⟨first,path⟩ := last_segment (cut ▸ inv.reached)
  have after := zero_step prior priorSrc first (fun _ _ _ => by rw [ip]; decide) addr start
  suffices walk : ∀ {k rest t}, DispatcherPath k rest t → ∀ visited : List Edge, tail = visited ++ rest →
      Control.gateByte k a = some 0 → Control.gateByte t a = some 0 by
    exact walk path [] rfl after
  intro k rest t edges
  induction edges with
  | nil => exact fun _ _ old => old
  | @cons k d next es rest t step _ _ ih =>
    intro visited whole old
    let x := Edge.mk k d next es
    let front := pre ++ e :: visited
    have split : h = front ++ x :: rest := by simpa [front,x,whole] using cut
    obtain ⟨_,arch⟩ := Sub.Pid1FdSources.inv_at inv split
    have sf := src_prefix src split
    apply ih (visited ++ [x]) (by simpa [x] using whole)
    apply zero_step arch sf step _ addr old
    intro j dj active inc
    have num : k.RIP.toNat = 0x403216 := by rw [inc]; rfl
    obtain ⟨p,pm,lo,hi,chain⟩ := stay visited x rest whole _ (here_capture active)
      (show ReleasePC.reached k.RIP.toNat = true by rw [num]; decide +kernel)
    change p.lo ≤ k.RIP.toNat at lo
    change k.RIP.toNat ≤ p.hi at hi
    have ch := inc_span p pm (num ▸ lo) (num ▸ hi)
    rw [ch] at chain
    exact no_load_increment arch sf active inc chain

/-- At the successful LOAD scrub jump the stored little-endian chunk index is zero. -/
theorem scrub_index {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x401000) : bytesAt s 0x5510d8 (littleBytes 4 0) := by
  obtain ⟨pre,e,tail,v,cut,prior,active,create,fixed⟩ := create_origin inv src sel pc
  obtain ⟨ref,_,sid⟩ := inv.endpoint.refined.machine.user sel
  obtain ⟨_,_,_,sp,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
  have bytes : (littleBytes 4 0).data.toList = [0,0,0,0] := by decide +kernel
  intro j
  have size : (littleBytes 4 0).data.toList.length = 4 := congrArg List.length bytes
  have len : j.val < 4 := Nat.lt_of_lt_of_eq j.isLt size
  have addr : IndexByte (0x5510d8 + j.val) := by unfold IndexByte; omega
  rw [fixed _ (.inr (.inr addr)),create_zero prior (src_prefix src cut) active create addr]
  have allZero : ∀ z ∈ (littleBytes 4 0).data.toList, z = 0 := by rw [bytes]; simp
  exact congrArg some (allZero _ (List.getElem_mem _)).symm

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Chunk
