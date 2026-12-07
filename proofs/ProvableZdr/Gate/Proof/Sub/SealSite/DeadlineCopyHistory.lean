import ProvableZdr.Gate.Proof.Sub.SealSite.DeadlineKept
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseDeadlineProof
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseWake
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

private theorem copyCaptureRip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

private def beforeSealRow : Row where
  anchors := [.at 0x403a88]
  live := [⟨0x403a8f,0x403af3,[]⟩,⟨0x406580,0x40659f,[]⟩]

set_option maxRecDepth 100000 in
private theorem beforeSeal_closed : beforeSealRow.closed = true := by decide +kernel

private theorem noFail_beforeSeal : (beforeSealRow.live ++ beforeSealRow.anchors).all
    (fun p => !p.has 0x4057dd) = true := by decide

private theorem noFail_tail : (tailRow.live ++ tailRow.anchors).all
    (fun p => !p.has 0x4057dd) = true := by decide

/-- A selected failure exit cannot appear within a stay whose positions exclude it. -/
private theorem noFailInStay {r : Row} {pre : List Edge} {e : Edge} {tail : List Edge}
    (exclude : (r.live ++ r.anchors).all (fun p => !p.has 0x4057dd) = true)
    (stay : ∀ a x b, tail = a ++ x :: b → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (pre ++ e :: a) ctx' p) :
    ∀ x ∈ tail, Control.selected x.before → x.before.RIP ≠ 0x4057dd := by
  intro x mem sel pc
  obtain ⟨a,b,eq⟩ := List.append_of_mem mem
  obtain ⟨p,pm,lo,hi,_⟩ := stay a x b eq _ (here_capture sel) (by rw [copyCaptureRip,pc]; decide +kernel)
  rw [copyCaptureRip,pc] at lo hi
  have miss := List.all_eq_true.mp exclude p pm
  have hits : p.has 0x4057dd = true := Span.has_iff.mpr ⟨lo,hi⟩
  simp [hits] at miss

private theorem deadlineStoreBeforeSeal {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    ∃ (pre : List Edge) (e : Edge) (tail : List Edge) (i : StepInputs), h = pre ++ e :: tail ∧ e.decision = .run i ∧
      Control.selected e.before ∧ e.before.RIP = 0x403a88 ∧
      ∀ x ∈ tail, Control.selected x.before → x.before.RIP ≠ 0x4057dd := by
  have holds := Row.holds_regs beforeSealRow beforeSeal_closed (by simp [beforeSealRow])
    rfl (by simp [beforeSealRow]) inv
  have atCall : onSpan h (ThreadContext.capture s) ⟨0x406580,0x40659f,[]⟩ :=
    ⟨by rw [copyCaptureRip,pc]; decide, by rw [copyCaptureRip,pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,rest,i,split,_,run,active,anchor,_,_,stay,_⟩ :=
    holds _ (here_capture sel) ⟨_, by decide, atCall⟩
  obtain ⟨p,mem,on⟩ := Sub.Kept.anchored_anchor rfl anchor
  cases List.mem_singleton.mp mem
  exact ⟨pre,e,rest,i,split,run,active,BitVec.eq_of_toNat_eq (rip_of_on on).1,
    noFailInStay noFail_beforeSeal stay⟩

/-- At a REP copy the last nonnegative launch return came from the seal. The
failure exit is excluded both inside that invocation and in the caller's tail. -/
private theorem sealBeforeCopy (tail : KeptHolds tailRow) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400f2f)
    (site : siteAt h s = .reply) :
    ∃ (pre : List Edge) (call : Edge) (rest : List Edge), h = pre ++ call :: rest ∧
      Control.selected call.before ∧ call.before.RIP = 0x40659f ∧
      ∀ x ∈ rest, Control.selected x.before → x.before.RIP ≠ 0x4057dd := by
  let ctx := ThreadContext.capture s
  have atCopy : onSpan h ctx ⟨0x400ed2,0x400f7d,[]⟩ :=
    ⟨by change _ ≤ s.RIP.toNat; rw [pc]; decide,by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  have on : ∃ p ∈ tailRow.live, onSpan h ctx p := ⟨_,by decide,atCopy⟩
  obtain ⟨pre,e,v,rest,i,split,_,_,selected,anchor,_,_,stay,_⟩ := tail inv _ (here_capture sel) on
  obtain ⟨p,mem,span⟩ := Sub.Kept.anchored_anchor rfl anchor
  cases List.mem_singleton.mp mem
  have marker : e.before.RIP = 0x400ecf := BitVec.eq_of_toNat_eq (rip_of_on span).1
  rw [split] at site on
  obtain ⟨a,y,b,eq,selY,pcY,sign⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.SendKept ProvableZdr.Gate.Proof.Sub.SealSite.last_main)
      site (here_capture sel) on selected marker stay
  have full : h = (pre ++ a) ++ y :: b := by rw [split,eq]; simp
  obtain ⟨vY,invY⟩ := inv_split inv full
  obtain ⟨front,call,body,slice,selC,pcC,_,avoid⟩ := Sub.Kept.reply_window invY selY pcY sign
  refine ⟨front,call,body ++ y :: b,by rw [full,slice]; simp,selC,pcC,?_⟩
  intro x member selX
  rcases List.mem_append.mp member with inBody | later
  · exact avoid x inBody selX
  · have inRest : x ∈ e :: rest := by rw [eq]; exact List.mem_append_right _ later
    rcases List.mem_cons.mp inRest with rfl | after
    · rw [marker]; decide
    · exact noFailInStay noFail_tail stay x after selX


private theorem deadline_noCalls : Coverage.syscallRows.all (fun row =>
    !((deadlineRow.live ++ deadlineRow.anchors).any
      (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true := by decide +kernel

/-- The row's last anchor at a REP copy is the deadline store. The failure
anchor is excluded by the successful invocation of the seal and its caller. -/
theorem deadlineCopyOrigin_of_kept (apart : PhaseSaveApart) : DeadlineCopyOrigin := by
  intro h s w inv sel pc site
  obtain ⟨front,call,post,splitC,selC,pcC,clearPost⟩ :=
    sealBeforeCopy (tail_holds apart) inv sel pc site
  obtain ⟨_,invC⟩ := inv_split inv splitC
  obtain ⟨preA,a,mid,j,splitS,runA,selA,pcA,clearMid⟩ := deadlineStoreBeforeSeal invC selC pcC
  have splitA : h = preA ++ a :: (mid ++ call :: post) := by simp [splitC,splitS]
  have clear (x : Edge) (mem : x ∈ mid ++ call :: post) (selX : Control.selected x.before) :
      x.before.RIP ≠ 0x4057dd := by
    rcases List.mem_append.mp mem with m | m
    · exact clearMid x m selX
    · rcases List.mem_cons.mp m with rfl | n
      · rw [pcC]; decide
      · exact clearPost x n selX
  have atCopy : onSpan h (ThreadContext.capture s) ⟨0x400ed2,0x400f2f,[]⟩ :=
    ⟨by rw [copyCaptureRip,pc]; decide, by rw [copyCaptureRip,pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,rest,i,split,before,run,selE,anchor,_,bytes,stay,last⟩ :=
    deadline_kept apart inv _ (here_capture sel) ⟨_,by decide,atCopy⟩
  have pcE : e.before.RIP = 0x403a88 := by
    obtain ⟨p,member,on⟩ := Sub.Kept.anchored_anchor rfl anchor
    change p ∈ [Span.at 0x403a88,Span.at 0x4057dd phaseChain] at member
    rcases List.mem_cons.mp member with rfl | mem
    · exact BitVec.eq_of_toNat_eq (rip_of_on on).1
    cases List.mem_singleton.mp mem
    have fail : e.before.RIP = 0x4057dd := BitVec.eq_of_toNat_eq (rip_of_on on).1
    rcases List.append_eq_append_iff.mp (split.symm.trans splitA) with ⟨m,_,order⟩ | ⟨m,_,order⟩
    · cases m with
      | nil =>
        exact (List.cons.inj (by simpa using order : e :: rest = a :: (mid ++ call :: post))).1 ▸ pcA
      | cons hd gap =>
        obtain ⟨_,more⟩ := List.cons.inj (by simpa using order : e :: rest = hd :: (gap ++ a :: (mid ++ call :: post)))
        exfalso
        apply last gap a _ j more runA selA
        refine .inl ⟨by rw [pcA]; decide +kernel, Span.at 0x403a88, by decide, ?_, ?_, List.nil_prefix⟩
        · change _ ≤ a.before.RIP.toNat; rw [pcA]; decide
        · change a.before.RIP.toNat ≤ _; rw [pcA]; decide
    · cases m with
      | nil =>
        exact (List.cons.inj (by simpa using order : a :: (mid ++ call :: post) = e :: rest)).1 ▸ pcA
      | cons hd gap =>
        obtain ⟨_,more⟩ := List.cons.inj (by simpa using order : a :: (mid ++ call :: post) = hd :: (gap ++ e :: rest))
        exact (clear e (by rw [more]; simp) selE fail).elim
  refine ⟨pre,e,rest,v,i,split,before,selE,pcE,run,?_,?_⟩
  · intro k hk
    apply bytes
    exact ⟨(0x4510b0,0x4510c0),by decide,by dsimp; omega,by dsimp; omega⟩
  · intro y mem c seen who
    rcases List.mem_cons.mp mem with rfl | m
    · exact (no_call_of_run run seen).elim
    · exact (stay_nocall (fun inv => parts_of_inv inv) deadline_noCalls inv split stay y m c seen who).elim

end ProvableZdr.Gate.Proof.Sub.SealSite
