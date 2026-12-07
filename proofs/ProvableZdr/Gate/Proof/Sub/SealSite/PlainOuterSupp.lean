import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PrepFailWalkSrc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathA
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathB
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkDeadline
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # The two `PlainOuter` suppliers at a state with source facts

`PlainOuter` takes `NoChild.noChildPhase (ConfigWord.replyOffsetApart_of spill)` and
`Coverage.gateTransferCoverage_local`. Both reach `Machine.HistoryInduction` (through
`inv.sourceFacts`), so a step lemma of the history induction cannot use them. Their forms here ask
for the source facts at the state instead, and their closures avoid the history induction.

* `noChildPhaseAt`: the no-child join 0x403a61. `noChildPhase_src` is `noChildPhase_of`
  (`NoChild/Phase.lean`) at one state. Its path A (`prepFailed_session_src`) takes F1 from
  `prepFlagAtRead_src` (`NoChild/PrepFailWalkSrc.lean`). It takes the configured reply offset at
  the CONFIG read 0x4036ab from `ChildSetup.ForkDeadline.replyOffset`, so neither the spill fact F2
  nor its call disjointness (`ReplyOffsetApart`, the `OutputSpill` premise) is needed.
* `gateTransferCoverageAt`: `Coverage.gateTransferCoverage_local` (`HistoryInduction.lean`) with
  the source facts as a premise in place of `inv.sourceFacts`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Census.F4011a0P09 Receive
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

/-- Copy of `prepFailed_session` (`NoChild/PathA.lean`) on the source facts. F1 comes from
`prepFlagAtRead_src`, and the reply offset at the CONFIG read from `ChildSetup.ForkDeadline.replyOffset`,
in place of the premises `PrepFlagAtRead` and `ReplyOffsetAtSpill`. **Path A.** At a selected arrival
at the preparation branch 0x40379f whose ZF is clear (so the branch is taken), the session waits to
send the not-started reply. -/
theorem prepFailed_session_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40379f) (taken : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false) :
    Solo pid1 s ∧ ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
      sealRep keys i (frameOf .notStarted .empty) = some f := by
  have zf := prepFlag_at_prepBranch inv src.extra.transfers ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have failed : (s.regValue .r13).extractLsb' 0 8 ≠ 0 := by
    intro zero
    rw [taken,zero] at zf
    exact absurd zf (by decide)
  obtain ⟨solo,pre,r,mid,origin,last,val,split,caller,observed,kept,sample,deadline,quiet⟩ :=
    clockFromCaller_at_prepBranch inv src sel pc
  refine ⟨solo,?_⟩
  obtain ⟨front,push,setup,entered,pushSel,pushPC,_,regs,beforeQuiet⟩ := caller
  have whole : h = front ++ push :: (setup ++ r :: (mid ++ origin :: last)) := by simp [split,entered]
  obtain ⟨v,archive⟩ := inv.prefix front.length push (by simp [whole])
  have prior : Invariant installed front push.before v := by simpa [whole] using archive
  obtain ⟨preR,read,delay,seen,on,readPC,_,⟨r13,offsetEq⟩,loaded⟩ :=
    configReads_at_clockCall prior (src.past whole).1.2.transfers ⟨_,Control.activeContext pushSel.1 pushSel.2,pushPC⟩
  have flag : origin.before.regValue .r13 = read.before.regValue .r13 := (congrArg Prod.fst regs).trans r13
  have readFailed : (read.before.regValue .r13).extractLsb' 0 8 ≠ 0 := by rw [← flag,← kept]; exact failed
  let afterRead := delay ++ push :: setup
  have prefixSplit : pre = preR ++ read :: afterRead := by simp [afterRead,entered,seen]
  let rest := r :: (mid ++ origin :: last)
  have allEdges : h = preR ++ read :: (afterRead ++ rest) := by simp [rest,split,prefixSplit]
  obtain ⟨v1,arch1⟩ := inv.prefix preR.length read (by simp [allEdges])
  have atRead : Invariant installed preR read.before v1 := by simpa [allEdges] using arch1
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past allEdges
  have readFacts : SourceFacts preR read.before := ⟨mi,extra,fun {p x tail} eq =>
    src.past (pre := p) (tail := tail ++ read :: (afterRead ++ rest)) (by simp [allEdges,eq])⟩
  have starting : Launch.StartingPost preR :=
    (Pid1Prov.prepJoinChecks_of_table (Pid1Prov.prepInv_of_source atRead readFacts) on).1 readPC
  obtain ⟨keys,i,phase0,_⟩ := id starting
  obtain ⟨_,active0,q,at0,_⟩ := Launch.monAt_starting_invariants atRead.endpoint.monitor phase0
  have setupFailed : q.setupFailed = true := prepFlagAtRead_src atRead readFacts on readPC i q active0 at0 readFailed
  have valid : (monAt installed (preR ++ read :: afterRead)).valid = true :=
    Launch.monAt_valid_prefix _ _ rest (by simpa [allEdges] using inv.endpoint.monitor)
  have quietRead (e : Edge) (mem : e ∈ read :: afterRead) :
      e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    change e ∈ (read :: delay) ++ push :: setup at mem
    exact (List.mem_append.mp mem).elim (loaded e) (beforeQuiet e)
  obtain ⟨session,attempts,active⟩ := Pid1Prov.quietMonitor valid quietRead
  rw [← prefixSplit] at session attempts active
  have phase : (monAt installed pre).session.phase = .starting keys i := by rw [session]; exact phase0
  have activeP : (monAt installed pre).active = some i := by rw [active]; exact active0
  have atP : (monAt installed pre).attempts[i]? = some q := by rw [attempts]; exact at0
  have offsetVal : origin.before.regValue .rbp = 500200 := by
    have keptBp : origin.before.regValue .rbp = configuredReplyOffset read.before :=
      (congrArg Prod.snd regs).trans offsetEq
    obtain ⟨ptr0,_⟩ :=
      Pid1Prov.configWords_at_read_of_table atRead readFacts (Pid1Prov.preparationHistory_of_source atRead readFacts) on readPC
    rw [keptBp,configuredReplyOffset,ptr0]
    exact ChildSetup.ForkDeadline.replyOffset atRead readFacts on readPC
  obtain ⟨w0,arch⟩ := inv.prefix pre.length r (by simp [split])
  have old : Invariant installed pre r.before w0 := by simpa [split] using arch
  obtain ⟨saved,answers,decision,_,arg,ptr,empty,clock,ns⟩ := observed
  have edge : r = ⟨r.before,.reply answers,r.after,[]⟩ := by cases r; simp_all
  have seen : (Edge.mk r.before (.reply answers) r.after []).call =
      some ⟨pid1,228,Engine.syscallArguments saved.entry.context,some (0 : BitVec 64).toInt⟩ := by
    rw [← edge]; exact clock
  obtain ⟨_,_,_,_,_,outcome⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
    ProvableZdr.Gate.Proof.Launch.clock_observe_eq) old seen arg ns phase activeP atP
      (fun bad => by rw [setupFailed] at bad; cases bad)
  rcases outcome with ⟨none,_⟩ | ⟨t,some,outcome⟩
  · rw [ptr,sample] at none; cases none
  rcases outcome with ⟨bad,_⟩ | ⟨_,sess,_⟩
  · exact (bad (by decide)).elim
  rw [ptr,sample] at some
  cases some
  simp only [setupFailed,↓reduceIte] at sess
  have times : requestDeadlines val (monAt installed pre).session.lifetimeMs =
      some (val+499700000000,val+500200000000) := by
    rw [Launch.monAt_lifetimeMs]; exact deadline.configured offsetVal
  obtain ⟨f,sealed⟩ := sealRep_of_serving (h := pre) (keys := keys) (i := i) (by rw [phase]; rfl)
  have after : (monAt installed (pre ++ [r])).session.phase = .waitingToReply keys i (val+500200000000) f := by
    rw [edge,sess,prepared_failure_before_release _ keys i val _ _ f phase times sealed]; rfl
  have validAll : (monAt installed ((pre ++ [r]) ++ (mid ++ origin :: last))).valid = true := by
    simpa [split] using inv.endpoint.monitor
  obtain ⟨sessionH,_,_⟩ := Pid1Prov.quietMonitor validAll quiet
  refine ⟨keys,i,val+500200000000,f,?_,sealed⟩
  rw [split,show pre ++ r :: (mid ++ origin :: last) = (pre ++ [r]) ++ (mid ++ origin :: last) by simp,sessionH]
  exact after

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs Receive

/-- Copy of `noChildPhase_of` (`NoChild/Phase.lean`) at one state with its source facts, with
`prepFailed_session_src` for path A. -/
theorem noChildPhase_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x403a61) :
    ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
      sealRep keys i (frameOf .notStarted .empty) = some f := by
  obtain ⟨pre,e,idle,_,i,split,before,run,on,step,ext,landed,quiet,origin⟩ := noChild_source inv src sel pc
  have srcE := sourceFacts_at src split
  have m := before.endpoint.refined.machine
  have transfer (soloE : Solo pid1 e.before)
      (phaseE : ∃ keys i r f, (monAt installed pre).session.phase = .waitingToReply keys i r f ∧
        sealRep keys i (frameOf .notStarted .empty) = some f) :
      ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
        sealRep keys i (frameOf .notStarted .empty) = some f := by
    obtain ⟨sess,_,_⟩ := session_after_jump inv split run (by rw [ext])
      (soloE.of_tables (by unfold KernelTables; rw [ext])) (fun x mem => (quiet x mem).1)
    rw [sess]; exact phaseE
  rcases origin with jne | js
  · obtain ⟨_,_,_,toPC⟩ := jumpForm_step_exact (.jcc32 5 0x2bc) m on (by rw [jne]; decide) (by rw [jne]; decide)
      (by rw [jne]; decide +kernel) step
    dsimp only at toPC
    have taken : (StatusFlags.ofRFLAGS e.before.RFLAGS).ZF = false := by
      split at toPC
      · rename_i holds
        have ne : (!(StatusFlags.ofRFLAGS e.before.RFLAGS).ZF) = true := holds
        simpa using ne
      · rw [landed,jne] at toPC
        exact absurd toPC (by decide)
    obtain ⟨soloE,phaseE⟩ := prepFailed_session_src before srcE on jne taken
    exact transfer soloE phaseE
  · obtain ⟨_,_,_,toPC⟩ := jumpForm_step_exact (.jcc32 8 0x2ae) m on (by rw [js]; decide) (by rw [js]; decide)
      (by rw [js]; decide +kernel) step
    dsimp only at toPC
    have taken : (StatusFlags.ofRFLAGS e.before.RFLAGS).SF = true := by
      split at toPC
      · rename_i holds
        exact holds
      · rw [landed,js] at toPC
        exact absurd toPC (by decide)
    have endEmpty : outstandingChild h = none := by
      cases child : outstandingChild h with
      | none => rfl
      | some tid =>
        have window := inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2
        rw [pc] at window
        exact absurd window (by decide +kernel)
    have vis : VisibleAll (e :: idle) := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact visible_selected on
      · exact ⟨_,(quiet x later).2.1⟩
    have child : outstandingChild pre = none := by
      rw [← outstanding_visible_suffix (pre := pre) vis,← split]; exact endEmpty
    obtain ⟨soloE,phaseE⟩ := forkFailed_session before srcE child on js taken
    exact transfer soloE phaseE

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine

/-- `NoChild.noChildPhase` at a state with source facts: at the no-child join 0x403a61 the session
waits to send the not-started reply. -/
theorem noChildPhaseAt : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x403a61 → ∃ keys i r f, (monAt installed h).session.phase = .waitingToReply keys i r f ∧
      sealRep keys i (frameOf .notStarted .empty) = some f :=
  fun inv src sel pc => Pid1OpenSites.NoChild.noChildPhase_src inv src sel pc

/-- `Coverage.gateTransferCoverage_local` at an edge whose source has source facts. -/
theorem gateTransferCoverageAt : ∀ {h w} {e : Edge} {target : BitVec 64},
    Invariant installed h e.before w → SourceFacts h e.before →
    Engine.step P e.before e.decision = .next e.after e.events → ¬Control.LiveCrypto h e.before →
    (∀ id a, e.decision ≠ .network id a) → (∀ file answers, e.decision ≠ .trigger file answers) →
    0x400000 < target.toNat → target.toNat < 0x407000 → CallSetup.parentAt e.after target →
    CallSetup.GateArrival e target := by
  intro h w e target inv src step live noNetwork noTrigger lo hi arrived
  exact Coverage.transferAt_of_run inv src.machine
    (fun decision selected live lo hi arrived =>
      Census.selectedRunTransfer_local Coverage.retTransfer_of_machineStack
        Receive.pid1VisibleKept_closed inv src.machine src.prefixMachine step src.extra.transfers
        decision selected live lo hi arrived) step live noNetwork noTrigger lo hi arrived

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
