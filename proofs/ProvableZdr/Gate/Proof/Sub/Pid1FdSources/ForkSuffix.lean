import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.WordRow
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeFlag
import ProvableZdr.Gate.Census.Prov.ForkGuard
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkSetup

/-! # The successful preparation branch supplies the fork's descriptor words

The register test guarding the fork rules out the failed preparation branches at
the CONFIG load. From there the clock, deadline checks and fork wrapper keep
the descriptor ledger and the two words. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov CryptoBridge Sub.Kept Sub.Pid1OpenSites

/-- The child input and output ends, including their distinct kernel pipe identities. -/
def ForkEnds (L : Ledger) : Prop :=
  ∃ input output a b, L 2 = some input ∧ input.target = .pipe a ∧ input.status = 0 ∧
    L 5 = some output ∧ output.target = .pipe b ∧ output.status = 1 ∧ a ≠ b

structure ForkMaterial (h : List Edge) (s : KernelState) : Prop where
  input : WordAt s 0x451080 2
  output : WordAt s 0x45108c 5
  «ends» : ForkEnds (pid1FdLedger h)

theorem ForkMaterial.transport {g h t s} (old : ForkMaterial g t)
    (ledger : pid1FdLedger h = pid1FdLedger g)
    (bytes : ∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) :
    ForkMaterial h s := by
  exact ⟨wordAt_of_eq (fd_pipes (by decide) (by decide)) bytes old.input,
    wordAt_of_eq (fd_pipes (by decide) (by decide)) bytes old.output, ledger ▸ old.ends⟩

private def toFork : Row where
  anchors := [Span.at 0x4036ab]
  live := [⟨0x4036b3, 0x4037a5, []⟩, ⟨0x400310, 0x40032a, [0x4036db]⟩,
    ⟨0x400200, 0x400214, []⟩]
  regs := [.r13]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem toFork_closed : toFork.closed = true := by kept_closed toFork
private theorem toFork_safe : fdSafe (toFork.live ++ toFork.anchors) = true := by decide +kernel
private theorem toFork_noWriter : writerFree toFork.live = true := by decide +kernel

/-- A claim determined by the descriptor ledger and the protected BSS bytes. -/
def CopyFdClaim (claim : List Edge → KernelState → Prop) : Prop :=
  ∀ {g h t s}, claim g t → pid1FdLedger h = pid1FdLedger g →
    (∀ a, BssFdAddress a → Control.gateByte s a = Control.gateByte t a) → claim h s

def AfterInputClose (claim : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x403415 → claim h s

abbrev ForkMaterialAtClose := AfterInputClose ForkMaterial

private theorem material_at_config (bss : BssFdStepSrc) {claim} (copy : CopyFdClaim claim) (closed : AfterInputClose claim)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4036ab) (clear : (s.regValue .r13).extractLsb' 0 8 = 0) :
    claim h s := by
  obtain ⟨pre, jump, idle, i, cut, ran, selected, ip, quiet, view⟩ :=
    Pid1Prov.closeJump_before_config_of_table inv src (Pid1Prov.preparationHistory_of_source inv src)
      ⟨_, Control.activeContext on.1 on.2, pc⟩ clear
  obtain ⟨_, before⟩ := inv_at inv cut
  have earlier := src_at src cut
  have step := step_at inv cut
  have atPC {g : List Edge} {t : KernelState} (seen : parentAt t 0x4036ab) :
      StaysOn [Span.at 0x4036ab] g t := by
    intro ctx here _
    obtain ⟨c, shown, eq⟩ := seen
    obtain rfl := Here.unique here (.inl shown)
    exact ⟨_, List.mem_singleton_self _, ⟨by rw [eq]; decide, by rw [eq]; decide, List.nil_prefix⟩⟩
  have ledger := ledger_stays (fdSafe_single 0x4036ab) (pre ++ [jump]) h.length (Nat.le_refl _) inv
    (fun sp => (src.past sp).1.1) idle (by rw [cut]; simp)
    (fun g e t sp => atPC (quiet e (by rw [sp]; simp)).2.1)
    (atPC ⟨_,Control.activeContext on.1 on.2,pc⟩) ⟨_,here_capture on⟩
  rw [pid1FdLedger_snoc_other (by simp [fdReply,ran])] at ledger
  apply copy (closed before earlier selected ip) ledger
  intro a tag
  have first := bss before earlier step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by rw [ran] at eq; cases eq) a tag
  have last : Control.gateByte s a = Control.gateByte jump.after a := by
    unfold Control.gateByte
    simp only [KernelData.task?, KernelData.space?, view.tasks, view.spaces, view.backing]
  exact last.trans first

private theorem material_on_fork_row (bss : BssFdStepSrc) {claim} (copy : CopyFdClaim claim) (closed : AfterInputClose claim)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (live : ∃ p ∈ toFork.live, onSpan h ctx p)
    (clear : (ctx.get .r13).extractLsb' 0 8 = 0) : claim h s := by
  obtain ⟨g, e, _, _, before, earlier, _, selected, step, ⟨p, mem, lo, hi, _⟩, regs, ledger, kept⟩ :=
    wordRow_anchor bss toFork_closed toFork_safe toFork_noWriter ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at 0x4036ab := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x4036ab := BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
  obtain ⟨eff, _, _⟩ := F4011a0P09.row4036ab.step before.endpoint.refined.machine selected ip step
  have unchanged : e.after.regValue .r13 = e.before.regValue .r13 :=
    eff.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
  rw [regs .r13 (by decide), unchanged] at clear
  apply copy (material_at_config bss copy closed before earlier selected ip clear) ledger
  intro a tag
  exact (kept a tag).trans (bss before earlier step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)

private def forkWrapper : Row where
  anchors := [Span.at 0x4037a5]
  live := [⟨0x400200,0x400214,[]⟩]

private theorem forkWrapperClosed : forkWrapper.closed = true := by kept_closed forkWrapper

/-- The unique caller supplies the preparation byte throughout the fork wrapper,
including when its context belongs to a descheduled parent. -/
theorem claim_in_fork_wrapper (bss : BssFdStepSrc) {claim} (copy : CopyFdClaim claim) (closed : AfterInputClose claim)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (lo : 0x400200 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400214) : claim h s := by
  have live : ∃ p ∈ forkWrapper.live, onSpan h ctx p :=
    ⟨_,List.mem_singleton_self _,lo,hi,List.nil_prefix⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,low,high,_⟩,_,ledger,kept⟩ :=
    wordRow_anchor bss forkWrapperClosed (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at 0x4037a5 := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x4037a5 := BitVec.eq_of_toNat_eq (Nat.le_antisymm high low)
  have inRow : ∃ p ∈ toFork.live, onSpan g (ThreadContext.capture e.before) p :=
    ⟨⟨0x4036b3,0x4037a5,[]⟩,by decide,⟨by change 0x4036b3 ≤ e.before.RIP.toNat; rw [ip]; decide,
      by change e.before.RIP.toNat ≤ 0x4037a5; rw [ip]; decide,List.nil_prefix⟩⟩
  have clear := prepByte_at_forkCall prev past.extra.transfers ⟨_,Control.activeContext selected.1 selected.2,ip⟩
  apply copy (material_on_fork_row bss copy closed prev past (here_capture selected) inRow clear) ledger
  intro a tag
  exact (kept a tag).trans (bss prev past step (fun _ _ _ => ip ▸ (by decide))
    (fun _ _ eq => by cases eq) a tag)

theorem forkMaterial_in_wrapper (bss : BssFdStepSrc) (closed : ForkMaterialAtClose)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (lo : 0x400200 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400214) : ForkMaterial h s :=
  claim_in_fork_wrapper bss (fun old => old.transport) closed inv src here lo hi

theorem forkMaterial_of_close (bss : BssFdStepSrc) (closed : ForkMaterialAtClose)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400214) : ForkMaterial h s :=
  forkMaterial_in_wrapper bss closed inv src (here_capture on)
    (by change 0x400200 ≤ s.RIP.toNat; rw [pc]; decide)
    (by change s.RIP.toNat ≤ 0x400214; rw [pc]; decide)

theorem forkWords_of_close_agree (agree : SourceAgreement) (bss : BssFdStepSrc) (closed : ForkMaterialAtClose)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Sub.MTruncate.ForkWordsAt s := by
  intro on ip _
  obtain ⟨read, write, old, new, i, o, two, inTarget, inStatus, five, outTarget, outStatus, ne⟩ :=
    forkMaterial_of_close bss closed inv src on ip
  refine ⟨read, write, ?_⟩
  intro f g x y lookupF lookupG xTarget yTarget
  have agrees := agree inv src
  obtain ⟨fi, hitI, _, ki⟩ := agrees.held 2 old two
  obtain ⟨fo, hitO, _, ko⟩ := agrees.held 5 new five
  obtain rfl := Option.some.inj (hitI.symm.trans lookupF)
  obtain rfl := Option.some.inj (hitO.symm.trans lookupG)
  have xi := (ki.eq ⟨by rw [inTarget]; nofun, by rw [inTarget]; nofun, by rw [inTarget]; nofun⟩).trans inTarget
  have yo := (ko.eq ⟨by rw [outTarget]; nofun, by rw [outTarget]; nofun, by rw [outTarget]; nofun⟩).trans outTarget
  exact (OpenTarget.pipe.inj (xTarget.symm.trans xi)) ▸ (OpenTarget.pipe.inj (yTarget.symm.trans yo)) ▸ ne

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
