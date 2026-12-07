import ProvableZdr.Gate.Proof.Sub.CryptoLate.SeedAtSave
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedCopy
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedReload

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Sub.Kept
open Pid1Entries.Phase Sub.AttestIoctl

private def savedSeedRow : Row where
  anchors := [Span.at 0x40681e [0x40194a], Span.at 0x401938]
  live := [⟨0x401950, 0x401bed, []⟩]
  bytes := [(0x447a50, 0x447a70)]

set_option maxRecDepth 65536

private theorem savedSeed_holds {h s w} (inv : Invariant installed h s w) : savedSeedRow.Holds h s :=
  Row.holds savedSeedRow (by kept_closed savedSeedRow) (fun _ mem => by simp [savedSeedRow] at mem)
    (fun p mem => by obtain rfl := List.mem_singleton.mp mem; exact calls_quiet (by decide +kernel) (by decide +kernel))
    (fun _ mem => by simp [savedSeedRow] at mem) inv

private theorem DrawnScalarAt.copy {pre h s t w a b} (old : DrawnScalarAt pre s a)
    (hist : ∃ tail, h = pre ++ tail) (inv : Invariant installed h t w) (sel : Control.selected t)
    (copy : ∀ j : Fin 32, ∀ v, Control.gateByte s (a+j.val) = some v →
      Control.gateByte t (b+j.val) = some v) : DrawnScalarAt h t b := by
  obtain ⟨seed,pk,size,seen,valid,data⟩ := old
  obtain ⟨tail,rfl⟩ := hist
  refine ⟨seed,pk,size,Key.draws_prefix seen,valid,?_⟩
  apply Receive.bytesAt_of_gateBytes inv.endpoint.refined.machine sel
  intro j
  exact copy ⟨j.val,size ▸ j.isLt⟩ _ (Receive.gateByte_of_bytesAt data j.val j.isLt)

private theorem save_origin (j : Fin 32) : Key.moveOrigin .save (0x447a50+j.val) = 0x447a50+j.val := by
  exact (by decide +kernel : ∀ k : Fin 32, Key.moveOrigin .save (0x447a50+k.val) = 0x447a50+k.val) j

private theorem drawn_at_record_copy (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn)
    (drawn : Key.SeedDrawn) {h q w} (inv : Invariant installed h q w) (sel : Control.selected q)
    (pc : q.RIP = 0x401bed) : DrawnScalarAt h q 0x447bb0 := by
  obtain ⟨pre,e,v,rest,i,split,src,dec,act,anch,_,kept,_⟩ :=
    savedSeed_holds inv (ctxOf q) (here_of sel) ⟨_,List.mem_singleton_self _,
      by change 0x401950 ≤ q.RIP.toNat; rw [pc]; decide,
      by change q.RIP.toNat ≤ 0x401bed; rw [pc]; decide,List.nil_prefix⟩
  have keptSeed (j : Fin 32) : Control.gateByte q (0x447a50+j.val) = Control.gateByte e.after (0x447a50+j.val) :=
    kept _ ⟨_,List.mem_singleton_self _,by omega,by have := j.isLt; change _ < 0x447a70; omega⟩
  rcases anch with ⟨_,p,mem,lo,hi,chain⟩ | ⟨p,mem,_⟩
  · simp only [savedSeedRow,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl
    · have ip : e.before.RIP = 0x40681e := pc_of_at rfl rfl lo hi
      obtain ⟨pfx,c,body,_,before,prior,active,site,moved⟩ :=
        Key.memcpy_leg_origin aligned frames .save (.inl rfl) src act ip dec (anchor_step inv split dec) chain
      obtain ⟨si,di,dx⟩ := Key.save_args prior active site
      have seed := drawn_at_save drawn prior active (by rw [site]; decide) (by rw [site]; decide)
      apply seed.copy ⟨c :: body ++ e :: rest,by rw [split,before]; simp⟩ inv sel
      intro j val read
      apply Key.seedCopied inv sel pc j val
      rw [keptSeed]
      exact moved si di dx _ val (by rw [save_origin]; omega) (by rw [save_origin]; exact read)
    · have ip : e.before.RIP = 0x401938 := pc_of_at rfl rfl lo hi
      obtain ⟨_,ext,_,_⟩ := Receive.jumpForm_step_exact (.jcc8 5 0x16) src.endpoint.refined.machine act
        (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) (anchor_step inv split dec)
      have seed := drawn_at_save drawn src act (by rw [ip]; decide) (by rw [ip]; decide)
      apply seed.copy ⟨_,split⟩ inv sel
      intro j val read
      apply Key.seedCopied inv sel pc j val
      rw [keptSeed]
      simpa only [Control.gateByte,ext] using read
  · simp [savedSeedRow] at mem

/-- The record and reload copies preserve the drawn scalar and put it at the
session key address before the CBOR encoder starts. -/
theorem drawn_at_encoder (aligned : Receive.Pid1RetAlignedOwn) (frames : Coverage.Pid1LiveFramesOwn)
    (drawn : Key.SeedDrawn) {h x w} (inv : Invariant installed h x w) (sel : Control.selected x)
    (pc : x.RIP = 0x402d7e) : DrawnScalarAt h x 0x451040 := by
  obtain ⟨hR,r,_,_,splitR,invR,selR,pcR,_,reload⟩ := Key.pairFromReload aligned frames inv sel pc
  obtain ⟨hC,c,_,_,splitC,invC,selC,pcC,record⟩ := Key.record_at_reload aligned frames invR selR pcR
  obtain ⟨hQ,q,_,_,splitQ,invQ,selQ,pcQ,_,save⟩ := Key.pairAtRecord aligned frames Key.r12AtCopies invC selC pcC
  have seed := drawn_at_record_copy aligned frames drawn invQ selQ pcQ
  have atC := seed.copy ⟨_,splitQ⟩ invC selC save
  have atR := atC.copy (b := 0x447b30) ⟨_,splitC⟩ invR selR
    (fun j => record ⟨j.val,by have := j.isLt; omega⟩)
  exact atR.copy ⟨_,splitR⟩ inv sel reload

end ProvableZdr.Gate.Proof.Sub.CryptoLate
