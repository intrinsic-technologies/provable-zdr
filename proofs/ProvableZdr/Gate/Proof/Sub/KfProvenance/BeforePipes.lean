import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReqState
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ServeRow
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RecordInput
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader
import ProvableZdr.Gate.Proof.Machine.TransferCoverage
import ProvableZdr.Gate.Census.RunCensus

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Contracts.Wire CallSetup Census Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Every earlier PID-1 close precedes a prefix at which no attempt was active. -/
def CloseBeforeRecord (h : List Edge) : Prop :=
  ∀ j e c, h[j]? = some e → e.call = some c → c.tid = pid1 → c.nr = 3 →
    ∃ k, j < k ∧ k ≤ h.length ∧ (monAt installed (h.take k)).active = none

private theorem at_record {h s w} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400b5d) : CloseBeforeRecord h := by
  have recv : Receiving (monAt installed h).session.phase := by
    have vals := inv.endpoint.memory.record ⟨on.1,on.2,BitVec.eq_of_toNat_eq pc⟩
    generalize (monAt installed h).session.phase = ph at vals
    cases ph <;> first | constructor | exact False.elim vals
  intro j e c pos _ _ _
  exact ⟨h.length,(List.getElem?_eq_some_iff.mp pos).1,Nat.le_refl _,by
    simpa using ReadParts.active_none_of_receiving recv⟩

private theorem keep_close_before {h : List Edge} {e : Edge} (old : CloseBeforeRecord h)
    (no : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 3) : CloseBeforeRecord (h ++ [e]) := by
  intro j x c pos seen who nr
  by_cases earlier : j < h.length
  · rw [List.getElem?_append_left earlier] at pos
    obtain ⟨k,jk,kh,inactive⟩ := old j x c pos seen who nr
    exact ⟨k,jk,by simp; omega,by simpa [List.take_append, Nat.sub_eq_zero_of_le kh] using inactive⟩
  · have bound := (List.getElem?_eq_some_iff.mp pos).1
    simp only [List.length_append,List.length_singleton] at bound
    obtain rfl : j = h.length := by omega
    obtain rfl : x = e := by simpa using pos.symm
    exact (no c seen who nr).elim

private theorem no_close_here {h s w} {e : Edge} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (before : e.before = s) {L : List Span} (off : L.all (fun p => !p.has 0x400232) = true)
    (stay : StaysOn L h s) : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 3 := by
  subst s
  intro c seen who nr
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · have pending := Contracts.Attempt.call_reply dec seen
    rw [who] at pending
    obtain ⟨ref,_,num,_,_⟩ := pending
    have row := (complete_row src.machine (Option.get_mem ref.present) (.inl (Cleanup.phase_of_pending ref)) 0).1
    have unique : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide +kernel
    have ip : (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = 0x400232 := unique _ row (num.symm.trans nr)
    obtain ⟨span,mem,pos⟩ := stay _ (here_pending ref) (by rw [ip]; decide +kernel)
    have within := has_of_on pos
    rw [ip] at within
    have away := List.all_eq_true.mp off _ mem
    simp [within] at away
  · obtain ⟨_,t,en,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    have list := src.extra.stop.pid1_blocked_number (who ▸ found) blocked
    rw [show Engine.syscallNumber en.context = 3 from BitVec.eq_of_toNat_eq (num.symm.trans nr)] at list
    exact (by decide : (3 : BitVec 64) ∉ [0,1,20,34,42,61,230]) list

/-- The measured suffix preserves the position of the most recent close. -/
private theorem close_row {r : Row} (closed : r.closed = true)
    (plain : r.byHand = [] ∧ r.bytes = [] ∧ r.returns = [])
    (dead : ∀ p ∈ r.dead, Never p) (safe : (r.live ++ r.anchors).all (fun p => !p.has 0x400232) = true)
    {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (live : ∃ p ∈ r.live, onSpan h ctx p) :
    ∃ g, ∃ (e : Edge), ∃ v i, Invariant installed g e.before v ∧ SourceFacts g e.before ∧ Control.selected e.before ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      (∃ p ∈ r.anchors, onSpan g (ThreadContext.capture e.before) p) ∧
      (∀ reg ∈ r.regs, ctx.get reg = e.after.regValue reg) ∧
      (CloseBeforeRecord g → CloseBeforeRecord h) := by
  obtain ⟨g,e,v,tail,i,cut,prior,dec,on,anchor,regs,_,stays,_⟩ := Row.holds_of_regs r closed
    (by simp [plain.1]) plain.2.1 dead inv (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ here live
  rcases anchor with ⟨_,p,mem,pos⟩ | ⟨p,bad,_⟩
  · refine ⟨g,e,v,i,prior,src_at src cut,on,dec ▸ step_at inv cut,⟨p,mem,pos⟩,regs,?_⟩
    intro old
    apply after_anchor (C := fun hist _ => CloseBeforeRecord hist) inv cut
      (keep_close_before old (by intro c found; simp [Edge.call,dec] at found))
    intro pre x post split prev
    have atX : h = (g ++ e :: pre) ++ x :: post := by simp [cut,split]
    obtain ⟨_,ix⟩ := inv_at inv atX
    exact keep_close_before prev (no_close_here ix (src_at src atX) rfl safe (stays pre x post split))
  · rw [plain.2.2] at bad
    cases bad

set_option quotPrecheck false
private abbrev parseRow : Row := privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RecordInput ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parse

private theorem at_request {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400e89) : CloseBeforeRecord h := by
  have live : ∃ p ∈ parseRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e7a,0x400e89,[]⟩,by decide,by change 0x400e7a ≤ s.RIP.toNat; omega,Nat.le_of_eq pc,List.nil_prefix⟩
  obtain ⟨_,_,_,_,prior,_,sel,_,⟨p,mem,lo,hi,_⟩,_,keep⟩ := close_row
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RecordInput ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parseClosed)
    ⟨rfl,rfl,rfl⟩ (by intro p mem; change p ∈ ([] : List Span) at mem; cases mem) (by decide +kernel) inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400b5d := List.mem_singleton.mp mem
  exact keep (at_record prior sel (Nat.le_antisymm hi lo))

private def toLaunch : Row := {Pid1Entries.Serving.launchServe with regs := [], bytes := [], byHand := []}
private theorem toLaunch_closed : toLaunch.closed = true := by kept_closed toLaunch

private theorem at_rep_move (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w} (inv : Invariant installed h s w) (on : Control.selected s) (pc : s.RIP = 0x400ec3) :
    CloseBeforeRecord h := by
  have live : ∃ p ∈ toLaunch.live, onSpan h (ThreadContext.capture s) p := by
    refine ⟨⟨0x400e90,0x400ec8,[]⟩,by decide,?_,?_,List.nil_prefix⟩
    · change 0x400e90 ≤ s.RIP.toNat; rw [pc]; decide
    · change s.RIP.toNat ≤ 0x400ec8; rw [pc]; decide
  have cover : GateTransferCoverage := by
    intro hist u x target old step live noNetwork noTrigger lo hi arrived
    have facts := sources old
    exact Coverage.transferAt_of_run old facts.machine (fun d selected live lo hi arrived =>
      Census.selectedRunTransfer_local Coverage.retTransfer_of_machineStack Receive.pid1VisibleKept_closed old
        facts.machine facts.prefixMachine step facts.extra.transfers d selected live lo hi arrived)
      step live noNetwork noTrigger lo hi arrived
  obtain ⟨_,_,_,_,old,facts,sel,_,⟨p,mem,lo,hi,_⟩,_,keep⟩ := close_row toLaunch_closed
    ⟨rfl,rfl,rfl⟩ (Pid1Entries.State.dead_never cover (fun old => Pid1FdSources.parts_of_src (sources old)))
    (by decide +kernel) inv (sources inv) (here_capture on) live
  obtain rfl : p = Span.at 0x400e89 := List.mem_singleton.mp mem
  exact keep (at_request old facts sel (Nat.le_antisymm hi lo))

local notation "prev" => privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots.previous
private abbrev phaseTagRow : Row := privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots.phaseTag

private theorem entry_tag {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x402bdf) : (s.regValue .rdx).setWidth 32 = 0x82 := by
  obtain ⟨_,a,_,_,ia,sa,oa,pa,ra,ca,first⟩ := prev inv src sel 0x4012b3
    (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel)
  obtain ⟨_,ext,_,jump⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) ia.endpoint.refined.machine oa
    (by rw [pa]; decide) (by rw [pa]; decide) (by rw [pa]; decide +kernel) ra
  have ac := ca (Receive.selected_of_tables oa (by unfold CryptoBridge.KernelTables; rw [ext]))
  have dest : a.after.RIP = 0x402bdf := (congrArg ThreadContext.RIP ac).trans ip
  change a.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS a.before.RFLAGS)
    then (JumpForm.jcc32 4 0x1926).target a.before.RIP else BitVec.add a.before.RIP (BitVec.ofNat 64 6)) at jump
  have z : (StatusFlags.ofRFLAGS a.before.RFLAGS).ZF = true := by
    cases eq : (StatusFlags.ofRFLAGS a.before.RFLAGS).ZF with
    | true => rfl
    | false => rw [condHolds_4,eq,pa,dest] at jump; contradiction
  obtain ⟨g,b,v,_,ib,sb,ob,pb,rb,cb,last⟩ := prev ia sa oa 0x4012ad
    (by rw [pa]; decide +kernel) (by rw [pa]; decide +kernel)
  have eff := (F4011a0P00.row4012ad.step ib.endpoint.refined.machine ob pb rb).1
  have cap := cb (Receive.selected_of_tables ob (CryptoBridge.kernelTables_of_effect eff))
  have bz : (StatusFlags.ofRFLAGS b.after.RFLAGS).ZF = (cmpSpec ((b.before.regValue .rdx).setWidth 32) 0x82).ZF :=
    eff.flags.2.2.2.1
  have flags : b.after.RFLAGS = a.before.RFLAGS := congrArg ThreadContext.RFLAGS cap
  rw [← flags,bz,cmpSpec_zf'] at z
  have raKeep := reg_kept (pc := 0x4012b3) (reg := .rdx) (by decide +kernel) ia oa (congrArg BitVec.toNat pa) ra
  have rbKeep := reg_kept (pc := 0x4012ad) (reg := .rdx) (by decide +kernel) ib ob (congrArg BitVec.toNat pb) rb
  have eq1 : a.after.regValue .rdx = s.regValue .rdx := congrArg (fun ctx : ThreadContext => ctx.get .rdx) ac
  have eq2 : b.after.regValue .rdx = a.before.regValue .rdx := congrArg (fun ctx : ThreadContext => ctx.get .rdx) cap
  rw [←eq1,raKeep,←eq2,rbKeep]
  exact beq_iff_eq.mp z

private def toEntry : Row := {phaseTagRow with live := phaseTagRow.live ++ [Span.at 0x4012b3,Span.at 0x402bdf]}
private theorem toEntry_closed : toEntry.closed = true := by kept_closed toEntry

private theorem at_entry (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = 0x402bdf) :
    CloseBeforeRecord h := by
  have live : ∃ p ∈ toEntry.live, onSpan h (ThreadContext.capture s) p := by
    exact ⟨Span.at 0x402bdf,by decide,by change 0x402bdf ≤ s.RIP.toNat; rw [ip]; decide,
      by change s.RIP.toNat ≤ 0x402bdf; rw [ip]; decide,List.nil_prefix⟩
  obtain ⟨_,e,_,_,before,old,on,step,⟨p,mem,lo,hi,_⟩,regs,keep⟩ :=
    close_row toEntry_closed ⟨rfl,rfl,rfl⟩ (by intro p mem; change p ∈ ([] : List Span) at mem; cases mem) (by decide +kernel)
      inv (sources inv) (here_capture sel) live
  have tag := entry_tag inv (sources inv) sel ip
  have rdx : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
  rw [rdx] at tag
  have issued : e.before.RIP = 0x400ec3 := by
    change p ∈ [Span.at 0x400d40,Span.at 0x400db6,Span.at 0x400e3e,Span.at 0x400e97,Span.at 0x400ec3,Span.at 0x400fc6] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have rid {n : Nat} (le : e.before.RIP.toNat ≤ n) (ge : n ≤ e.before.RIP.toNat) :
        e.before.RIP = BitVec.ofNat 64 n := by rw [← Nat.le_antisymm le ge]; simp
    all_goals have rip := rid hi lo
    · have write : e.after.regValue .rdx = 1 := (F400980P1.row400d40.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
    · have write : e.after.regValue .rdx = 3 := (F400980P1.row400db6.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
    · have write : e.after.regValue .rdx = 0x85 := (F400980P1.row400e3e.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
    · have write : e.after.regValue .rdx = ((e.before.regValue .r12).setWidth 32).setWidth 64 :=
        (F400980P1.row400e97.step before.endpoint.refined.machine on rip step).1.writes
      apply False.elim ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LaunchHeader ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSlots.r12_at_move) before old on rip _)
      simpa [write] using tag
    · exact rip
    · have write : e.after.regValue .rdx = 4 := (F400980P2.row400fc6.step before.endpoint.refined.machine on rip step).1.writes
      rw [write] at tag; contradiction
  exact keep (at_rep_move @sources before on issued)

private def toPipe : Row where
  anchors := [Span.at 0x402bdf]
  live := [⟨0x402be7,0x402c3f,[]⟩,⟨0x4066d0,0x406714,[0x402bfc]⟩,
    ⟨0x400100,0x400117,[0x402c16]⟩,⟨0x400100,0x400117,[0x402c2e]⟩,⟨0x400100,0x400115,[0x402c3f]⟩]
private theorem toPipe_closed : toPipe.closed = true := by kept_closed toPipe

/-- All three pipe allocations occur after the latest record header and before any
PID-1 close belonging to the new attempt. -/
theorem pending_pipe_before_close (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w} (inv : Invariant installed h s w) (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 293) : CloseBeforeRecord h := by
  obtain ⟨pc,which,chain,_⟩ := PipeSlots.pending_allocation inv (sources inv) call nr
  have live : ∃ p ∈ toPipe.live, onSpan h (Pid1Prov.savedIssueContext call.entry) p := by
    cases which with
    | first => exact ⟨⟨0x400100,0x400117,[0x402c16]⟩,by decide,by change 0x400100 ≤ _; omega,
        by change _ ≤ 0x400117; omega,chain⟩
    | second => exact ⟨⟨0x400100,0x400117,[0x402c2e]⟩,by decide,by change 0x400100 ≤ _; omega,
        by change _ ≤ 0x400117; omega,chain⟩
    | third => exact ⟨⟨0x400100,0x400115,[0x402c3f]⟩,by decide,by change 0x400100 ≤ _; omega,Nat.le_of_eq pc,chain⟩
  obtain ⟨_,_,_,_,before,_,on,_,⟨p,mem,lo,hi,_⟩,_,keep⟩ := close_row toPipe_closed
    ⟨rfl,rfl,rfl⟩ (by simp [toPipe]) (by decide +kernel) inv (sources inv) (here_pending call) live
  obtain rfl : p = Span.at 0x402bdf := List.mem_singleton.mp mem
  exact keep (at_entry @sources before on (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)))

end ProvableZdr.Gate.Proof.Sub.KfProvenance
