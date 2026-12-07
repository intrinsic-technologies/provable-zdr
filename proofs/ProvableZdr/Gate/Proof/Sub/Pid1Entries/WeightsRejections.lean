import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsOpenReturn
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsFailureSource

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

/-- Read the accepted plaintext or the already pending rejection at the latest certified return.
After this return the selected row has no syscall. -/
private theorem afterOpen (entry : Receive.WeightsEntry) {r : Row} (anchors : r.anchors = [])
    (returns : r.returns = [.at 0x401398 chain])
    (quiet : Coverage.syscallRows.all (fun row => !((r.live ++ r.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (holds : r.Holds h s)
    (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    (monAt installed h).session.phase = .sending fail .paused ∨
    ∃ t, (∀ reg ∈ r.regs, s.regValue reg = t.regValue reg) ∧
      (∀ a, r.Q a → Control.gateByte s a = Control.gateByte t a) ∧ success t ∧
      ∃ j pt, j < chunkCount ∧ bytesAt t 0x5510d8 (littleBytes 4 j) ∧ bytesAt t 0x4510c0 pt ∧
        pt.size = chunkSize j ∧ (j ≠ 0 ∨ pt.extract 0 Llama2c.hdrLen = octets Llama2c.header) := by
  obtain ⟨h0,e0,_,rest,i,split,src,dec,active,anch,regs,bytes,stay,_⟩ := holds _ (here_capture sel) on
  rcases anch with ⟨_, p, mem, _⟩ | ⟨p, mem, pre, call, tail, im, ret, _, cc, stack, pos, live, rip⟩
  · simp [anchors] at mem
  rw [returns] at mem
  obtain rfl := List.mem_singleton.mp mem
  have callPc := (rip_of_on pos).1
  have table : ∀ row ∈ ReleasePC.cryptoCalls, row.1 = 0x401398 → row.2.2 = 0x40139d := by decide +kernel
  obtain rfl : ret = 0x40139d := table _ cc.call callPc
  have chainH : 0x401398 :: chain <+: callSites h0 := by
    rw [callSites_of stack]
    apply List.cons_prefix_cons.mpr
    exact ⟨callPc.symm, pos.2.2⟩
  obtain ⟨_, next⟩ := inv_after' (split ▸ inv)
  have eEq : e0 = ⟨e0.before,.run i,e0.after,e0.events⟩ := by cases e0; simp only at dec ⊢; rw [dec]
  have decision := decisionAtReturn entry src live active.1 (Phase.anchor_step inv split dec)
    (by rw [rip]; rfl) chainH (eEq ▸ next)
  rw [← eEq] at decision
  rcases decision with failed | accepted
  · left
    rw [split, ← List.singleton_append, ← List.append_assoc]
    exact Sub.SealSite.quiet_stretch _ failed (fun y hy =>
      since_quiet quiet (split ▸ inv) dec stay y (List.mem_cons_of_mem _ hy))
  · exact .inr ⟨_,regs,bytes,accepted⟩

/-- A negative GCM result is incompatible with an authenticated chunk. -/
theorem openRejected (entry : Receive.WeightsEntry) : OpenRejected := by
  intro h s w inv sel pc caller
  have on : ∃ p ∈ failureWipe.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨h0,e,_,rest,i,split,src,dec,active,anch,_,_,stay,_⟩ :=
    Row.holds_regs failureWipe failureWipe_closed (by simp [failureWipe]) rfl
      (by simp [failureWipe]) inv _ (here_capture sel) on
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x4013a2 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    have on0 : ∃ p ∈ openExit.live, onSpan h0 (ThreadContext.capture e.before) p :=
      ⟨_, List.mem_singleton_self _, by change _ ≤ e.before.RIP.toNat; rw [ip]; decide,
        by change e.before.RIP.toNat ≤ _; rw [ip]; decide, pos.2.2⟩
    rcases afterOpen entry (r := openExit) rfl rfl (by decide +kernel) src active
        (Row.holds_regs _ openExit_closed (by simp [openExit]) rfl (by simp [openExit]) src) on0 with
      failed | ⟨t, regs, _, success0, _⟩
    · rw [split]
      exact Sub.SealSite.quiet_stretch _ failed (since_quiet (r := failureWipe) (by decide +kernel)
        (split ▸ inv) dec stay)
    · obtain ⟨_,_,_,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x4013a2) (cc := 4) (d := 0x1d69)
        (T := 0x403111) (F := 0x4013a8) src.endpoint.refined.machine active ip (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) (Phase.anchor_step inv split dec)
      have ok : condHolds 4 (StatusFlags.ofRFLAGS e.before.RFLAGS) = true := by
        rw [openFlags src active ip, regs .rax (by decide), show (t.regValue .rax).setWidth 32 = 0 from success0]; rfl
      rw [ok] at dest
      have reached : e.after.RIP = 0x403111 := dest
      have activeU := (F4011a0P00.step4013a2 src active ip (Phase.anchor_step inv split dec)).1
      obtain ⟨_,p,mem,onU⟩ := after_anchor_on inv (here_capture sel) on split stay (selected_of_runRow activeU active)
        (by rw [reached]; decide)
      exact (not_on_of_all (pc := 0x403111) (L := failureWipe.live ++ failureWipe.anchors) (by decide)
        (congrArg BitVec.toNat reached) ⟨p,mem,onU⟩).elim
  · simp [failureWipe] at bad

private theorem headerStores : ∀ pc ∈ headerCompare.byHand, OwnStepKeeps headerCompare pc := by
  intro pc mem h s w i u es inv parts past sel ip _ st a q
  have inList : headerCompare.byHand.all LibStores.repStorePCs.contains = true := by decide
  obtain ⟨pair,pm,lo,hi⟩ := q
  simp only [headerCompare, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl
  all_goals
    exact LibStores.rep_keeps pc (List.contains_iff_mem.mp (List.all_eq_true.mp inList pc mem))
      inv parts past sel ip st a ⟨by dsimp at lo; omega, by dsimp at hi; omega, .inr (by dsimp at lo; omega)⟩

/-- On the mismatch edge of memcmp, the parser must already have rejected the input. -/
private theorem compareFailure (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x406771) (ch : memcmpChain <+: callSites h)
    (mismatch : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true) :
    (monAt installed h).session.phase = .sending fail .paused := by
  have on : ∃ p ∈ headerCompare.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x406720, 0x40677a, memcmpChain⟩, by simp [headerCompare], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, ch⟩
  have holds := Row.holds headerCompare headerCompare_closed headerStores (fun p mem =>
    Phase.calls_quiet (List.all_eq_true.mp (by decide +kernel : headerCompare.live.all Phase.noSys = true) _ mem)
      (List.all_eq_true.mp (by decide +kernel : headerCompare.live.all Phase.noCrypto = true) _ mem))
    (by simp [headerCompare]) inv
  rcases afterOpen entry (r := headerCompare) rfl rfl (by decide +kernel) inv sel holds on with
    failed | ⟨t,_,bytes,_,j,pt,bnd,jAt,plainAt,sz,hdr⟩
  · exact failed
  obtain ⟨zeroAt,matched⟩ := (cryptoPoints entry inv sel (weighedSite inv sel
    (by decide : 0x400dbe ∈ memcmpChain) ch (by rw [pc]; decide))).compare pc
  have jSz := Receive.littleBytes4_size j
  have idx : bytesAt s 0x5510d8 (littleBytes 4 j) := Receive.bytesAt_of_gateByte_eq jAt (by omega)
    (fun i hi => bytes _ ⟨(0x5510d8,0x5510dc), by simp [headerCompare], by dsimp; omega, by dsimp; omega⟩)
  obtain rfl : j = 0 := littleBytes4_inj (by unfold chunkCount at bnd; omega) (by decide)
    (bytesAt_unique (by rw [jSz, Receive.littleBytes4_size]) idx zeroAt)
  have want := hdr.resolve_left (by simp)
  have headAt := Receive.bytesAt_prefix (n := Llama2c.hdrLen) plainAt (by rw [sz]; decide)
  rw [want, ← Receive.expectedHeaderByte_eq_llama2c] at headAt
  have hs : (octets ((List.range 256).map Receive.expectedHeaderByte)).size = 256 := by simp [octets, ByteArray.size]
  have here := Receive.bytesAt_of_gateByte_eq headAt (by omega) (fun i hi =>
    bytes _ ⟨(0x4510c0,0x4511c0),by simp [headerCompare],by dsimp; omega,by dsimp; omega⟩)
  have machine := inv.endpoint.refined.machine
  obtain ⟨ref,_,sid⟩ := machine.user sel
  obtain ⟨_,_,_,_,_,vm,_⟩ := machine.images.source
  have match0 := matched (by
    intro i hi
    have obs := Receive.observed_bytes_of_bytesAt (Option.get_mem ref.present) (sid ▸ vm) here
      ⟨i, by simpa [octets] using hi⟩
    simpa [octets] using obs)
  rw [match0] at mismatch
  contradiction

/-- A nonzero byte difference is reached only through the mismatch jump. -/
private theorem mismatchExit (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4067e1) (caller : memcmpChain <+: callSites h) :
    (monAt installed h).session.phase = .sending fail .paused := by
  have on : ∃ p ∈ headerMismatch.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4067da, 0x4067e1, memcmpChain⟩, by simp [headerMismatch],
      by change _ ≤ s.RIP.toNat; rw [pc]; decide, by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨_, e, _, _, _, split, src, dec, active, anch, _, _, stay, _⟩ :=
    Row.holds_regs headerMismatch headerMismatch_closed (by simp [headerMismatch]) rfl
      (by simp [headerMismatch]) inv _ (here_capture sel) on
  rcases anch with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x406771 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    obtain ⟨st, dest⟩ := jump_taken inv (here_capture sel) on split stay F406720.step406771
      src active ip dec (by decide) (by decide)
    obtain ⟨_, _, _, dir⟩ := Sub.MTruncate.jcc8_exec (p := 0x406771) (cc := 5) (d := 0x1d)
      (T := 0x406790) (F := 0x406773) src.endpoint.refined.machine active ip (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide) (by decide) st
    have mismatch : condHolds 5 (StatusFlags.ofRFLAGS e.before.RFLAGS) = true := by
      cases fl : condHolds 5 (StatusFlags.ofRFLAGS e.before.RFLAGS) with
      | false => rw [fl, dest] at dir; exact absurd dir (by decide)
      | true => rfl
    rw [split]
    exact Sub.SealSite.quiet_stretch _ (compareFailure entry src active ip pos.2.2 mismatch)
      (since_quiet (r := headerMismatch) (by decide +kernel) (split ▸ inv) dec stay)
  · simp [headerMismatch] at bad

/-- The first-chunk header can yield a nonzero memcmp return only on a rejected load. -/
theorem headerRejected (entry : Receive.WeightsEntry) : HeaderRejected := by
  intro h s w inv sel pc caller bad
  have on : ∃ p ∈ headerResult.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4031c3, 0x4031c5, chain⟩, by simp [headerResult], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨_,e,_,_,src,active,st,⟨_,mem,pos⟩,regs,keep⟩ :=
    resultSource headerResult headerResult_closed rfl rfl rfl (by simp [headerResult])
      (by decide +kernel) inv sel on
  have nonzero : (e.after.regValue .rax).setWidth 32 ≠ 0 := by
    intro z
    rw [headerFlags inv sel pc, regs .rax (by decide), z] at bad
    contradiction
  simp only [headerResult, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have ip : e.before.RIP = 0x40678e := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    have site := weighedSite src active (by decide : 0x400dbe ∈ memcmpChain) pos.2.2 (by rw [ip]; decide)
    have zero := (cryptoPoints entry src active site).equalTail ip
    have preserved := RegRows.R406720.reg40678e src active (congrArg BitVec.toNat ip) st .rax (by decide)
    exact (nonzero (by rw [preserved,zero]; rfl)).elim
  · have ip : e.before.RIP = 0x4067e1 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    exact keep _ _ (mismatchExit entry src active ip pos.2.2)
  · have ip : e.before.RIP = 0x4067d6 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    have zero := (F406720.row4067d6.step src.endpoint.refined.machine active ip st).1.writes
    change e.after.regValue .rax =
      ((e.before.regValue .rax).setWidth 32 ^^^ (e.before.regValue .rax).setWidth 32).setWidth 64 at zero
    rw [BitVec.xor_self] at zero
    exact (nonzero (by rw [zero]; rfl)).elim

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
