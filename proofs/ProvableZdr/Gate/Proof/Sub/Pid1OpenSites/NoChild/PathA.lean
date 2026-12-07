import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Facts
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Seal
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Tail
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitorSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSpillHistory
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Census.Prov.ClockExecution
import ProvableZdr.Gate.Contracts.Launch.Setup

/-! # Path A: the preparation-failed branch 0x40379f into the no-child join

At the branch, the thirty-seven executed rows since the clock wrapper returned (the main proof's
`clockRows_at_forkCall`, cut one row earlier) keep R13, and the preceding `test r13b, r13b`
sets ZF. Taking the branch means R13B ≠ 0. That byte is the one read at 0x4036ab before the
clock call, so F1 gives `setupFailed = true` for the starting attempt; F2 gives the configured
reply offset, hence both monitor deadlines. The clock reply then feeds `.prepareFailed t`, and
`prepared_failure_before_release` lands in `.waitingToReply`. Every later edge up to the branch
is silent. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Census.F4011a0P09 Receive
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

/-- Copy of the private `ClockRows.passive` (`Census/Prov/ClockExecution.lean`). -/
theorem clockRows_passive {start j s t} (steps : ClockRows start j s) (pos : 0 < j)
    (view : SameProcessView s t) : ClockRows start j t := by
  cases steps with
  | nil => omega
  | snoc prev row =>
    obtain ⟨h,w,i,after,es,inv,sel,pc,run,dst,old⟩ := row
    exact .snoc prev ⟨h,w,i,after,es,inv,sel,pc,run,dst,view_trans old view⟩

/-- Copy of `clockRows_at_forkCall` (`Census/Prov/ClockExecution.lean`), cut one row earlier at
the preparation branch, also returning `Solo`. -/
theorem clockRows_at_prepBranch {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (cut : parentAt s 0x40379f) : Solo pid1 s ∧ ∃ start, ClockOrigin start h ∧ ClockRows start 37 s := by
  let F := fun j h t => 0 < j ∧ ∃ start, ClockOrigin start h ∧ ClockRows start j t
  have full : Solo pid1 s ∧ F 37 h s := by
    apply quietField_of_arrivals (b := clockPath) PriorTransfers
      (fun {h e} old {pre x tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
      (fun prior reach => prior.noExceptional reach (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
      (by decide +kernel) (fun prior sel pc => dispatcher_solo prior.endpoint sel (by rw [pc]; decide +kernel))
      F _ _ past inv (k := 37) (by decide) (by decide) cut
    · intro j pre e view nc ns old
      obtain ⟨pos,start,origin,steps⟩ := old
      exact ⟨pos,start,origin.snoc e ⟨nc,ns⟩,clockRows_passive steps pos view⟩
    · intro j pre t v i u es before on ip prev ran dst
      have tabs := ((privconst% ProvableZdr.Gate.Census.Prov.ClockForkEvidence
        ProvableZdr.Gate.Proof.Census.Prov.rowState) j before on ip ran).1
      have silent : u.external.drivers.nsmRequests = t.external.drivers.nsmRequests := tabs.project (fun k => k.drivers.nsmRequests) (fun _ _ => rfl)
      have sel : Control.selected u := by unfold Control.selected; rw [tabs]; exact on
      have row : ClockRow j.val t u := ⟨pre,v,i,u,es,before,on,ip,ran,
        (parentAt_selected_eq sel dst).symm,SameProcessView.refl _⟩
      refine ⟨tabs,Nat.zero_lt_succ _,?_⟩
      by_cases first : j.val = 0
      · rw [first] at ip row ⊢
        exact ⟨t,⟨pre,_,[],rfl,rfl,on,ip,fun x hx => List.mem_singleton.mp hx ▸ ⟨rfl,silent⟩⟩,.snoc .nil row⟩
      · obtain ⟨_,start,origin,steps⟩ := prev (Nat.pos_of_ne_zero first)
        exact ⟨start,origin.snoc _ ⟨rfl,silent⟩,.snoc steps row⟩
  exact ⟨full.1,full.2.2⟩

/-- Copy of the private `prepGuard` (`Census/Prov/ForkGuard.lean`). -/
private def prepGuard : InstructionPath := ⟨fun j => BitVec.ofNat 64 ([0x40379c,0x40379f,0x4037a5].getD j 0),2⟩

/-- Copy of the private `prepStatus` (`Census/Prov/ForkGuard.lean`). -/
private def prepStatus (j : Nat) (s : KernelState) : Prop :=
  if j = 1 then (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .r13).extractLsb' 0 8 == 0)
  else (s.regValue .r13).extractLsb' 0 8 = 0

set_option maxRecDepth 4096 in
/-- Copy of `prepByte_at_forkCall` (`Census/Prov/ForkGuard.lean`), read at the branch itself:
ZF there is the test of the preparation error byte. -/
theorem prepFlag_at_prepBranch {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (atBranch : parentAt s 0x40379f) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .r13).extractLsb' 0 8 == 0) := by
  apply (historyField_of_path_steps_when (b := prepGuard) PriorTransfers
    (fun {h e} old {pre a tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
    (fun prior reached => prior.noExceptional reached (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
    0 (fun j _ t => prepStatus j t) (by decide +kernel)
    (fun {j pre} e view held => by
      unfold prepStatus at held ⊢
      rw [view.cpu]; exact held)
    _ past inv (k := 1) (by decide) (by decide) atBranch).2
  intro j _ pre t v i u es next _ prior on pc previous step _ dst
  have casesJ : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
  rcases casesJ with test | branch
  · rw [test] at pc ⊢
    obtain ⟨effect,_,ext⟩ := row40379c.step prior.endpoint.refined.machine on pc step
    have flags := Launch.testFlags8_self_z (u := u) (b := (t.regValue .r13).extractLsb' 0 8) effect.flags
    have reg : u.regValue .r13 = t.regValue .r13 := effect.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    exact ⟨by unfold KernelTables; rw [ext],flags.trans (by rw [reg])⟩
  · rw [branch] at pc previous dst ⊢
    have site : t.RIP = 0x40379f := pc
    let form : JumpForm := .jcc32 5 0x2bc
    obtain ⟨_,ext,registers,ip⟩ := jumpForm_step_exact form prior.endpoint.refined.machine on
      (by rw [site]; decide) (by rw [site]; decide) (by rw [site]; decide +kernel) step
    have sel : Control.selected u := by simpa only [Control.selected,ext] using on
    obtain ⟨ctx,seen,loc⟩ := dst
    cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans seen)
    have dest : u.RIP = 0x4037a5 := loc
    have test := previous (by decide)
    change (StatusFlags.ofRFLAGS t.RFLAGS).ZF = ((t.regValue .r13).extractLsb' 0 8 == 0) at test
    have clear : (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true := by
      cases z : (StatusFlags.ofRFLAGS t.RFLAGS).ZF with
      | true => rfl
      | false =>
        have taken : condHolds 5 (StatusFlags.ofRFLAGS t.RFLAGS) = true := by
          change (!(StatusFlags.ofRFLAGS t.RFLAGS).ZF) = true; rw [z]; rfl
        change u.RIP = if condHolds 5 _ then form.target t.RIP else _ at ip
        simp only [taken,ite_true,site,dest] at ip
        exact ((by decide : (0x4037a5 : BitVec 64) ≠ form.target 0x40379f) ip).elim
    have same : u.regValue .r13 = t.regValue .r13 := congrArg (fun regs => regs[13]) registers
    refine ⟨by unfold KernelTables; rw [ext],?_⟩
    change (u.regValue .r13).extractLsb' 0 8 = 0
    rw [same]; exact beq_iff_eq.mp (test.symm.trans clear)

set_option maxRecDepth 4096 in
/-- Copy of `checkedDeadline_at_forkCall` (`Census/Prov/ClockArithmetic.lean`) at the
preparation branch: R13 at the branch is R13 at the clock return. -/
theorem checkedDeadline_at_prepBranch {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (cut : parentAt s 0x40379f) : Solo pid1 s ∧ ∃ start value, ClockOrigin start h ∧
      s.regValue .r13 = start.regValue .r13 ∧ (start.regValue .rax).msb = false ∧
      timespec start 0x447bb0 = some value ∧ (value : Int) + (start.regValue .rbp).toInt * 1000000 < 2^63 ∧
      (start.regValue .rbp = 500200 → requestDeadlines value 500000 =
        some (value+499700000000,value+500200000000)) := by
  obtain ⟨solo,start,origin,rows⟩ := clockRows_at_prepBranch inv past cut
  obtain ⟨t,tr⟩ := rows.prefix 23 (by decide)
  obtain ⟨_,eight⟩ := tr.prefix 8 (by decide)
  obtain ⟨sign,secs,nanos⟩ := clockRanges_of_rows eight
  obtain ⟨pre,e,tail,split,was,on,_,_⟩ := (show ClockOrigin start h from origin)
  obtain ⟨v,arch⟩ := inv.prefix pre.length e (by simp [split])
  have prior : Invariant installed pre start v := by simpa [split,was] using arch
  have kept := (privconst% ProvableZdr.Gate.Census.Prov.ClockReadChecks ProvableZdr.Gate.Proof.Census.Prov.keptR13) rows (by decide)
  let sec := memLoad start.external 0x447bb0 64
  let ns := memLoad start.external 0x447bb8 64
  let value := sec.toNat * 1000000000 + ns.toNat
  have positive (x : BitVec 64) (lt : x.toNat < 2^63) : x.toInt = (x.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))
  have limited := BitVec.toInt_le (x := t.regValue .r12)
  rw [clockReplyDeadline_of_rows tr,positive sec secs,positive ns (by change ns.toNat < 2^63; change ns.toNat < 1000000000 at nanos; omega)] at limited
  have bound : (value : Int) + (start.regValue .rbp).toInt * 1000000 < 2^63 := by
    change ((sec.toNat * 1000000000 + ns.toNat : Nat) : Int) + _ < _
    simp only [Int.natCast_add,Int.natCast_mul]
    change (sec.toNat : Int)*1000000000 + (ns.toNat : Int) + _ < _
    omega
  refine ⟨solo,start,value,origin,kept,sign,Pid1Prov.timespec_of_clock_words prior on secs nanos,bound,?_⟩
  intro configured
  rw [configured] at bound
  change (value : Int) + 500200 * 1000000 < 2^63 at bound
  exact (privconst% ProvableZdr.Gate.Census.Prov.ClockArithmetic ProvableZdr.Gate.Proof.Census.Prov.monitorDeadline) value bound

/-- Analogue of the private `sampleEpisode_at_pendingFork` (`Pid1Prov/ForkClockSuccess.lean`)
from the preparation branch instead of the fork call. -/
theorem sampleEpisode_at_prepBranch {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40379f) :
    Solo pid1 s ∧ ∃ front e last val, h = front ++ e :: last ∧ Pid1Prov.ClockEpisode front ∧
      e.before.RIP = 0x4036e0 ∧ s.regValue .r13 = e.before.regValue .r13 ∧ (e.before.regValue .rax).msb = false ∧
      timespec e.before 0x447bb0 = some val ∧ Pid1Prov.ClockDeadline e.before val ∧
      ∀ x ∈ e :: last, x.call = none ∧ x.after.external.drivers.nsmRequests = x.before.external.drivers.nsmRequests := by
  obtain ⟨solo,start,val,⟨front,e,mid,split,was,on,ip,post⟩,kept,sign,sample,limited,bounds⟩ :=
    checkedDeadline_at_prepBranch inv src.extra.transfers ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  subst start
  obtain ⟨v,arch⟩ := inv.prefix front.length e (by simp [split])
  have before : Invariant installed front e.before v := by simpa [split] using arch
  have earlier : History.EarlierAt Held front := fun {p x t} part =>
    src.past (pre := p) (tail := t ++ e :: mid) (by simp [split,part])
  exact ⟨solo,front,e,mid,val,split,
    (Pid1Prov.clockEpisode_at_continuation before earlier ⟨_,Control.activeContext on.1 on.2,ip⟩).2,
    ip,kept,sign,sample,⟨limited,bounds⟩,post⟩

/-- Copy of `clockDeadlineFromCaller_at_pendingFork` (`Pid1Prov/ForkClockSuccess.lean`) from the
preparation branch: the observed clock reply, its caller's registers and the silent rest. -/
theorem clockFromCaller_at_prepBranch {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40379f) :
    Solo pid1 s ∧ ∃ pre reply middle, ∃ (origin : Edge), ∃ last val, h = pre ++ reply :: (middle ++ origin :: last) ∧
      Pid1Prov.ClockPreparationCaller pre origin.before ∧ Pid1Prov.ClockReplyValue reply 0 ∧
      s.regValue .r13 = origin.before.regValue .r13 ∧
      timespec reply.after 0x447bb0 = some val ∧ Pid1Prov.ClockDeadline origin.before val ∧
      ∀ e ∈ middle ++ origin :: last, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  obtain ⟨soloS,front,origin,last,time,overall,episode,_,kept,nonnegative,valid,deadline,postClock⟩ :=
    sampleEpisode_at_prepBranch inv src sel pc
  obtain ⟨v,arch⟩ := inv.prefix front.length origin (by simp [overall])
  have start : Invariant installed front origin.before v := by simpa [overall] using arch
  obtain ⟨pre,push,body,ret,tail,cut,pushPC,pushSel,pushRun,pushCall,pushNsm,solo,entered,span,issue,⟨i,decision⟩,sel,_,afterRet,views⟩ :=
    Pid1Prov.clockInvocation_at_continuation start episode
  let atRet := pre ++ push :: body
  have split : front = atRet ++ ret :: tail := by simp [atRet,cut]
  obtain ⟨v,arch⟩ := start.prefix atRet.length ret (by simp [split])
  have before : Invariant installed atRet ret.before v := by simpa [split] using arch
  obtain ⟨pushStep,inside⟩ := last_segment (e := push) before.reached
  have pushRegs : clockCallerRegisters push.after = clockCallerRegisters push.before := by
    obtain ⟨v,arch⟩ := start.prefix pre.length push (by simp [cut])
    have prior : Invariant installed pre push.before v := by simpa [cut] using arch
    obtain ⟨j,chosen⟩ := pushRun
    have callLen : gateCallLength push.before.RIP.toNat = some 5 := by rw [pushPC]; decide +kernel
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length callLen
    have same := row.register prior.endpoint.refined.machine pushSel ip (chosen ▸ pushStep)
    exact Prod.ext (same 13 (by decide)) (same 5 (by decide))
  have supply (e : Edge) (mem : e ∈ body) : ∃ pre c, Invariant installed pre e.before c ∧ SourceFacts pre e.before := by
    obtain ⟨early,late,part⟩ := List.append_of_mem mem
    let prefixH := pre ++ push :: early
    have placed : h = prefixH ++ e :: (late ++ ret :: (tail ++ origin :: last)) := by simp [prefixH,overall,cut,part]
    obtain ⟨c,prior⟩ := inv.prefix prefixH.length e (by simp [placed])
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past placed
    exact ⟨prefixH,c,by simpa [placed] using prior,mi,extra,fun {front x rest} sub =>
      src.past (pre := front) (tail := rest ++ e :: (late ++ ret :: (tail ++ origin :: last))) (by simp [placed,sub])⟩
  obtain ⟨bodyRegs,b,reply,endBody,val,part,quietBefore,observed,result,saved,retPC,sample,quiet⟩ :=
    Pid1Prov.clockFrameWithCaller_before_matchedRet inside span supply solo entered issue
  obtain ⟨step,path⟩ := last_segment (e := ret) (split ▸ start.reached)
  obtain ⟨rax,retRegs,ext⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
    ProvableZdr.Gate.Proof.Pid1Prov.retValue) before sel retPC (decision ▸ step)
  obtain ⟨reg,passive,clock⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
    ProvableZdr.Gate.Proof.Pid1Prov.passiveClockState) path views
  have eq := reg.trans (rax.trans saved)
  have unchanged : timespec ret.after 0x447bb0 = timespec ret.before 0x447bb0 := by
    simp only [timespec,memory,ext]
  have zero : val = 0 := by
    rcases result with ok | bad
    · exact ok
    · rw [eq,bad] at nonnegative; contradiction
  rw [zero] at observed
  have prepPrefix : Pid1Prov.ClockPreparationCaller (pre ++ push :: b) origin.before :=
    ⟨pre,push,b,rfl,pushSel,pushPC,pushRun,passive.trans (retRegs.trans (bodyRegs.trans pushRegs)),fun e mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨pushCall,pushNsm⟩) (quietBefore e)⟩
  refine ⟨soloS,pre ++ push :: b,reply,endBody ++ ret :: tail,origin,last,time,by simp [overall,cut,part],prepPrefix,observed,
    kept,(clock.trans (unchanged.trans sample)).symm.trans valid,deadline,?_⟩
  intro e mem
  simp only [List.append_assoc,List.cons_append] at mem
  rcases List.mem_append.mp mem with inner | later
  · exact quiet _ inner
  rcases List.mem_cons.mp later with rfl | later
  · exact ⟨by change (Edge.mk e.before e.decision e.after e.events).call = none; rw [decision]; rfl,congrArg (fun k : KernelData => k.drivers.nsmRequests) ext⟩
  exact (List.mem_append.mp later).elim (afterRet e) (postClock e)

/-- **Path A.** At a selected arrival at the preparation branch 0x40379f whose ZF is clear (so
the branch is taken), the session waits to send the not-started reply. -/
theorem prepFailed_session {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (flagged : PrepFlagAtRead) (offset : ReplyOffsetAtSpill)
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
  have setupFailed : q.setupFailed = true := flagged atRead on readPC starting i q active0 at0 readFailed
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
    obtain ⟨ptr0,spillPre,spill,_,_,cutS,spillSel,spillPC,_,_,_,word⟩ :=
      Pid1Prov.configWords_at_read_of_table atRead readFacts (Pid1Prov.preparationHistory_of_source atRead readFacts) on readPC
    obtain ⟨v2,arch2⟩ := atRead.prefix spillPre.length spill (by simp [cutS])
    have atSpill : Invariant installed spillPre spill.before v2 := by simpa [cutS] using arch2
    rw [keptBp,configuredReplyOffset,ptr0]
    exact word.trans (offset atSpill spillSel spillPC)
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
