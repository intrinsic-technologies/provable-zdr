import ProvableZdr.Gate.Proof.Pid1Prov.EncoderField

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open Receive AttestEnc

private def fields : List EncodeField := [.userData,.nonceName,.nonce,.keyName,.key]

inductive EncoderCallKind where
  | head | copy

def EncoderCallKind.offset : EncoderCallKind → BitVec 64
  | .head => 0x16 | .copy => 0x40

set_option maxRecDepth 65536 in
private theorem encoderSites (k : EncoderCallKind) (pc : BitVec 64)
    (hit : pc = (0x4063b0 : BitVec 64) + k.offset ∨ pc = (0x406520 : BitVec 64) + k.offset) :
    (successors.filter (fun row => match row.2 with
      | .call target _ => target == fnOf pc.toNat | _ => false)).all
        (fun row => fields.any (fun p => (p.entry + k.offset) == pc && p.call.toNat == row.1)) = true := by
  rcases hit with rfl | rfl <;> cases k <;> decide +kernel

theorem EncoderCallKind.field (k : EncoderCallKind) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s)
    (pc : s.RIP = (0x4063b0 : BitVec 64) + k.offset ∨ s.RIP = (0x406520 : BitVec 64) + k.offset) :
    ∃ p : EncodeField, s.RIP = p.entry + k.offset ∧ [p.call.toNat] <+: callSites h := by
  have seen : ReleasePC.reached s.RIP.toNat = true := by rcases pc with ip | ip <;> rw [ip] <;> cases k <;> decide +kernel
  cases stack : callStack h with
  | nil =>
    have top := (fnTop_of_parts inv (parts_of_src src) (past_of_src src)).selected sel seen
    rw [stack] at top
    have outside : fnOf s.RIP.toNat ∉ rootFns := by rcases pc with ip | ip <;> rw [ip] <;> cases k <;> decide +kernel
    exact (outside top).elim
  | cons f older =>
    have flow := selected_top_frame_flow inv (parts_of_src src) (past_of_src src) sel seen stack
    have ok := List.all_eq_true.mp (encoderSites k s.RIP pc) _ (List.mem_filter.mpr ⟨flow,by simp⟩)
    obtain ⟨p,_,both⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    obtain ⟨ip,callee⟩ := both
    refine ⟨p,ip.symm,?_⟩
    rw [callSites,stack,List.map_cons,callee]
    exact ⟨_,rfl⟩

/-- Both encoder memcpy operands come from the descriptor initialized at 0x402d96
and the selected dispatcher field. The complete copy fits before 0x447c50. -/
theorem encoderCopyInputs_of_source : EncoderCopyInputs := by
  intro h s w i u es v inv src sel pc run post
  obtain ⟨p,copy,chain⟩ := EncoderCallKind.copy.field inv src sel pc
  obtain ⟨pre,e,rest,j,w0,split,prior,dec,on,start,clean⟩ :=
    (EncodeCut.inner p).history inv src sel copy chain
  have full : Invariant installed (pre ++ e :: rest) s w := split ▸ inv
  obtain ⟨oldRun,path⟩ := last_segment full.reached
  obtain ⟨vAfter,after⟩ := attest_after_edge full
  rw [dec] at oldRun
  have eq : (⟨e.before,.run j,e.after,e.events⟩ : Edge) = e := by rw [← dec]
  have entered := EncodeField.entered p prior (src_prefix src split) on start oldRun (eq ▸ after)
  let observed : Edge := ⟨s,.run i,u,es⟩
  have fullPost : Invariant installed ((pre ++ [e]) ++ (rest ++ [observed])) u v := by
    simpa only [split,observed,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using post
  have endPC := ((EncodeCut.inner p).step inv sel copy run).2.1
  obtain ⟨left,x,right,cut,ran,ip,alone,di,dx⟩ := p.copyCall entered (pathSnoc path run) fullPost endPC
  have found := lastMeasuredCall clean cut ran (solo_selected alone) ip
  subst x
  change s.regValue .rdi = _ at di
  change s.regValue .rdx = _ at dx
  refine ⟨alone,?_⟩
  rw [di,dx]
  cases p <;> decide

end ProvableZdr.Gate.Proof.Pid1Prov
