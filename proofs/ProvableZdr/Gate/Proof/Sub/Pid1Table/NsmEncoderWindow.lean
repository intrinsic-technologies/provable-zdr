import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmDescriptorSpill
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

private def encoder : Row where
  anchors := [Span.at 0x402d7e,Span.at 0x402eb8]
  live := [⟨0x402d83,0x402eb8,[]⟩,
    ⟨0x4066d0,0x406714,[0x402d90]⟩,
    ⟨0x4063b0,0x406407,[0x402df9]⟩,
    ⟨0x4063b0,0x406407,[0x402e47]⟩,
    ⟨0x406520,0x406577,[0x402e68]⟩,
    ⟨0x4063b0,0x406407,[0x402e89]⟩,
    ⟨0x406520,0x406577,[0x402eab]⟩,
    ⟨0x406410,0x406516,[0x4063c6,0x402df9]⟩,
    ⟨0x406410,0x406516,[0x4063c6,0x402e47]⟩,
    ⟨0x406410,0x406516,[0x4063c6,0x402e89]⟩,
    ⟨0x4067f0,0x40681e,[0x4063f0,0x402df9]⟩,
    ⟨0x4067f0,0x40681e,[0x4063f0,0x402e47]⟩,
    ⟨0x4067f0,0x40681e,[0x4063f0,0x402e89]⟩,
    ⟨0x406410,0x406516,[0x406536,0x402e68]⟩,
    ⟨0x406410,0x406516,[0x406536,0x402eab]⟩,
    ⟨0x4067f0,0x40681e,[0x406560,0x402e68]⟩,
    ⟨0x4067f0,0x40681e,[0x406560,0x402eab]⟩]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem encoderClosed : encoder.closed = true := by kept_closed encoder

private theorem first_match {α : Type} {P : α → Prop} {xs : List α} (present : ∃ x ∈ xs, P x) :
    ∃ a x b, xs = a ++ x :: b ∧ P x ∧ ∀ z ∈ a, ¬ P z := by
  induction xs with
  | nil => simp at present
  | cons x rest ih =>
    by_cases hit : P x
    · exact ⟨[],x,rest,rfl,hit,by simp⟩
    · obtain ⟨z,mem,ok⟩ := present
      have inRest : z ∈ rest := (List.mem_cons.mp mem).resolve_left (fun same => hit (same ▸ ok))
      obtain ⟨a,y,b,cut,py,none⟩ := ih ⟨z,inRest,ok⟩
      refine ⟨x :: a,y,b,by simp [cut],py,?_⟩
      intro z mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact hit
      · exact none z m

/-- The encoder interval runs from its current entry, and contains no earlier selected
execution of the final load. This includes waiting and descheduling in the raw edge history. -/
private theorem encoder_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x402eb8) :
    ∃ g t steps v, h = g ++ steps ∧ Invariant installed g t v ∧ SourceFacts g t ∧ Control.selected t ∧
      t.RIP = 0x402d7e ∧ DispatcherPath t steps s ∧
      ∀ front x back, steps = front ++ x :: back → ∀ i, x.decision = .run i →
        Control.selected x.before → x.before.RIP ≠ 0x402eb8 := by
  have live : ∃ p ∈ encoder.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x402d83,0x402eb8,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,v,tail,i,cut,prior,dec,active,anch,_,_,stay,no⟩ :=
    Row.holds_of_regs _ encoderClosed (by simp [encoder]) rfl (by simp [encoder]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) live
  rcases anch with ⟨_,p,member,lo,hi,_⟩ | ⟨_,bad,_⟩
  · rcases List.mem_cons.mp member with rfl | last
    · have ip : e.before.RIP = 0x402d7e := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      obtain ⟨step,path⟩ := last_segment (cut ▸ inv.reached)
      refine ⟨g,e.before,e :: tail,v,cut,prior,src_at src cut,active,ip,?_,?_⟩
      · exact .cons step (fun _ => trivial) path
      · intro front x back split k dx sx loc
        cases front with
        | nil =>
          have eq := (List.cons.inj split).1
          exact (by decide : (0x402d7e : BitVec 64) ≠ 0x402eb8) (ip.symm.trans (eq ▸ loc))
        | cons z rest =>
          have eq := (List.cons.inj split).2
          exact no rest x back k eq dx sx (.inl ⟨by rw [loc]; decide +kernel,
            Span.at 0x402eb8,by decide,by change _ ≤ x.before.RIP.toNat; rw [loc]; decide,
            by change x.before.RIP.toNat ≤ _; rw [loc]; decide,List.nil_prefix⟩)
    · obtain rfl := List.mem_singleton.mp last
      have ip : e.before.RIP = 0x402eb8 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
      obtain ⟨eff,_,dest⟩ := F4011a0P07.step402eb8 prior active ip (KfSigkill.SessionRbxParts.anchor_step inv cut dec)
      have sel : Control.selected e.after := ⟨eff.current.trans active.1,eff.task ▸ active.2⟩
      have rip : e.after.RIP = 0x402ec0 := dest.1
      obtain ⟨_,q,mem,pos⟩ := after_anchor_on inv (here_capture on) live cut stay sel (by rw [rip]; decide +kernel)
      have hit := has_of_on pos
      change q.has e.after.RIP.toNat = true at hit
      rw [rip] at hit
      exact False.elim ((show ∀ q ∈ encoder.live ++ encoder.anchors, q.has 0x402ec0 ≠ true from
        by decide +kernel) q mem hit)
  · cases bad

/-- The encoder's actual execution preserves the eight fd bytes, including across all nested
CBOR, memset and memcpy calls. -/
theorem nsm_spill_after_encoder
    (atStart : ∀ {g t v}, Invariant installed g t v → SourceFacts g t → Control.selected t →
      t.RIP = 0x402d7e → memLoad t.external 0x447a98 64 = 0)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x402eb8) : memLoad s.external 0x447a98 64 = 0 := by
  obtain ⟨g,t,steps,v,cut,prior,old,active,atEntry,path,no⟩ := encoder_origin inv src on pc
  have only := Receive.solo_of_selected prior active (show outstandingChild g = none from by
    cases child : outstandingChild g with
    | none => rfl
    | some tid =>
      have inside := prior.endpoint.refined.lifetime.parent tid child active.1 active.2
      rw [atEntry] at inside
      exact False.elim ((by decide : ¬ ChildWindow 0x402d7e) inside))
  have sp := KfSigkill.ConfigFd.Issue.fixedRsp (Pid1FdSources.parts_of_src old) active
    (congrArg BitVec.toNat atEntry) (value := 0x4479d0) (by decide +kernel)
  have bx := Sub.Kept.Session.Src.rbx_at _ (Nat.le_refl _) prior old _ (here_capture active)
    ⟨⟨0x402bdf,0x4030d6,[]⟩,by decide +kernel,by change _ ≤ t.RIP.toNat; rw [atEntry]; decide,
      by change t.RIP.toNat ≤ _; rw [atEntry]; decide,List.nil_prefix⟩
  have word := atStart prior old active atEntry
  have byte (j : Nat) (small : j < 8) : Control.gateByte t (0x447a98+j) = some (storedByte (0 : BitVec 64) j) := by
    simpa using Receive.weights_bss_word_byte prior.endpoint.refined.machine active 0x447a98 (0 : BitVec 64)
      word j small (by change 0x408000 ≤ 0x447a98+j; omega) (by change 0x447a98+j < 0x554728; omega)
  have first : ∀ x ∈ steps, ∀ i, x.decision = .run i → x.before.RIP ≠ 0x402eb8 := by
    intro x mem i dec loc
    obtain ⟨front,y,back,split,⟨⟨k,dy⟩,iy⟩,before⟩ := first_match
      (P := fun z : Edge => (∃ k, z.decision = .run k) ∧ z.before.RIP = 0x402eb8) ⟨x,mem,⟨i,dec⟩,loc⟩
    obtain ⟨middle,path1,rest⟩ := AttestEnc.path_split (split ▸ path)
    obtain rfl := AttestEnc.path_head rest
    have full : h = (g ++ front) ++ y :: back := by simp [cut,split]
    obtain ⟨_,earlier⟩ := inv_at inv full
    have first1 := fun z m k d ip => before z m ⟨⟨k,d⟩,ip⟩
    have solo := (AttestEnc.exec_encoder_stack_byte path1 earlier only atEntry sp bx first1 iy
      (x := 0x447a98) (by decide) (by decide) (byte 0 (by decide))).1
    exact no front y back split k dy (AttestEnc.solo_selected solo) iy
  apply Eq.trans _ word
  apply Receive.memLoad_of_gateByte_eq prior.endpoint.refined.machine active inv.endpoint.refined.machine on
    (by decide) (by decide) (by decide)
  intro j small
  change j < 8 at small
  have preserved := (AttestEnc.exec_encoder_stack_byte path (cut ▸ inv) only atEntry sp bx first pc
    (x := 0x447a98+j) (by omega) (by omega) (byte j small)).2
  exact preserved.trans (byte j small).symm

end ProvableZdr.Gate.Proof.Sub.Pid1Table
