import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Resources
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sampled
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerHistory
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteDomain
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineReply

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Kept Pid1OpenSites.Launch

set_option maxRecDepth 100000

private theorem descriptorFrame : Pid1OpenSites.Pid1FdsFrame := fun inv mi =>
  (privconst% ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
    ProvableZdr.Gate.Proof.Sub.PostForkRows.descriptorFrame) inv mi

private def wrappers : Row where
  anchors := [Span.at 0x4038d7, Span.at 0x403954, Span.at 0x405781]
  live := [⟨0x4000c0,0x4000ce,[0x4038d7]⟩,⟨0x4000c0,0x4000ce,[0x403954]⟩,⟨0x4000c0,0x4000ce,[0x405781]⟩]

private def afterKill : Row where
  anchors := [Span.at 0x403860]
  live := [⟨0x400280,0x400297,[0x403860]⟩,⟨0x403865,0x40398b,[]⟩,
    ⟨0x400260,0x400272,[0x403895]⟩,⟨0x4000c0,0x4000d0,[0x4038d7]⟩,
    ⟨0x4066d0,0x406714,[0x40390a]⟩,⟨0x4000c0,0x4000d0,[0x403954]⟩,
    ⟨0x405734,0x4057ce,[]⟩,⟨0x4000c0,0x4000d0,[0x405781]⟩]

private theorem wrappersClosed : wrappers.closed = true := by kept_closed wrappers
private theorem killClosed : afterKill.closed = true := by kept_closed afterKill

theorem sinceRead {r : Row} {h s w t en} (closed : r.closed = true)
    (shape : r.byHand = [] ∧ r.bytes = [] ∧ r.dead = [])
    (reach : ∀ z ∈ [0x4038d7,0x403954,0x405781], covers r.live 0x4000ce [z] = true)
    (inv : Invariant installed h s w) (saved : SavedCall h s t en 0) :
    ∃ pre e v tail, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ r.Anchored pre e ∧
      ∀ p x more, tail = p ++ x :: more → ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
        ∃ span ∈ r.live ++ r.anchors, onSpan (pre ++ e :: p) ctx span := by
  obtain ⟨caller,mem,top⟩ := launchReadCallers inv saved
  obtain ⟨sp,m,lo,hi,chain⟩ := covers_sound (reach caller mem) top
  have carries : Coverage.Carries t.phase en := saved.saved.imp_right Or.inl
  have ri := Pid1Entries.Phase.saved_row inv.sourceFacts.machine saved.found carries
  have num : ∀ z ∈ Coverage.syscallRows, z.2 = 0 → z.1 = 0x4000ce := by decide
  have pc : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x4000ce := num _ ri saved.number
  obtain ⟨pre,e,v,tail,i,split,prior,d,on,a,_,_,stay,_⟩ := Row.holds_regs_src r closed
    (by simp [shape.1]) shape.2.1 (by simp [shape.2.2]) inv inv.sourceFacts _
      (.inr ⟨_,_,saved.found,carries,rfl⟩) ⟨sp,m,pc ▸ lo,pc ▸ hi,chain⟩
  exact ⟨pre,e,v,tail,split,prior,⟨_,d⟩,on,a,stay⟩

theorem row_no_number {r : Row} {h s w pre e tail n} (inv : Invariant installed h s w)
    (cut : h = pre ++ e :: tail) (own : ∃ i, e.decision = .run i)
    (stay : ∀ p x more, tail = p ++ x :: more → ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
       ∃ span ∈ r.live ++ r.anchors, onSpan (pre ++ e :: p) ctx span)
    (away : ∀ z ∈ Coverage.syscallRows, z.2 = n →
      (r.live ++ r.anchors).all (fun sp => !sp.has z.1) = true) :
    ∀ x ∈ e :: tail, ∀ c, x.call = some c → c.tid = pid1 → c.nr ≠ n := by
  intro x member c seen pid nr
  rcases List.mem_cons.mp member with rfl | mem
  · obtain ⟨i,d⟩ := own
    simp [Edge.call,d] at seen
  obtain ⟨p,more,split⟩ := List.append_of_mem mem
  obtain ⟨_,prior⟩ := Pid1FdSources.inv_at inv (pre := pre ++ e :: p) (x := x) (tail := more) (by simp [cut,split])
  obtain ⟨_,_,_,_,num,here,row⟩ := ChildAssembly.LaunchActiveProof.saved_site prior seen pid
  have reached := ChildAssembly.LaunchActiveProof.syscall_reached _ row
  obtain ⟨sp,m,a⟩ := stay p x more split _ here reached
  have skip := List.all_eq_true.mp (away _ row nr) sp m
  simp only [has_of_on a,Bool.not_true] at skip
  contradiction

/-- The three launch read callers lie beyond the permitted live-child PCs. -/
theorem noChildAtSavedRead {h s w t en} (inv : Invariant installed h s w)
    (saved : SavedCall h s t en 0) : outstandingChild h = none := by
  obtain ⟨pre,e,v,tail,cut,prior,own,sel,anchor,stay⟩ := sinceRead wrappersClosed
    ⟨rfl,rfl,rfl⟩ (by decide +kernel) inv saved
  have outside : ¬ChildWindow e.before.RIP.toNat := by
    rcases anchor with ⟨_,p,mem,low,high,_⟩ | ⟨p,never,_⟩
    · simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at mem
      change ¬ ChildWindow (ThreadContext.capture e.before).RIP.toNat
      rcases mem with rfl | rfl | rfl <;> rw [Nat.le_antisymm high low] <;> decide
    · cases never
  have empty : outstandingChild pre = none := by
    cases eq : outstandingChild pre with
    | none => rfl
    | some tid => exact (outside (prior.endpoint.refined.lifetime.parent tid eq sel.1 sel.2)).elim
  have away := row_no_number (n := 57) inv cut own stay (by decide +kernel)
  rw [cut,outstandingChild,List.foldl_append]
  change (e :: tail).foldl childAfter (outstandingChild pre) = none
  rw [empty]
  exact (MTruncate.fold_noFork _ _ (fun x mem c n seen who nr _ => away x mem c seen who nr)).elim id id

private def RecordedChild (h : List Edge) : Prop :=
  ∃ i q tid, Active h i q ∧ q.child = some tid

private theorem keepRecordedChild {h s w e} (target : Invariant installed (h ++ [e]) s w)
    (quiet : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 1)
    (previous : RecordedChild h) : RecordedChild (h ++ [e]) := by
  obtain ⟨i,q,tid,⟨active,found⟩,child⟩ := previous
  obtain ⟨next,row,_,_,keep,_⟩ := (Pid1OpenSites.Marker.historyStep target).active_evo i q active found
  have live := Extra.EngineReplay.observe_active' _ e i active quiet
  refine ⟨i,next,tid,?_,(keep (by simp [child])).trans child⟩
  unfold Active
  rw [ChildAssembly.ActiveKeep.monAt_snoc]
  exact ⟨live,row⟩

/-- A saved launch read belongs to the child named by the earlier SIGKILL call. -/
theorem childAtSavedRead {h s w task entry} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry 0) : ∃ i q tid, Active h i q ∧ q.child = some tid := by
  obtain ⟨pre,e,v,tail,cut,prior,own,sel,anchor,stay⟩ := sinceRead killClosed
    ⟨rfl,rfl,rfl⟩ (by decide +kernel) inv saved
  have pc : e.before.RIP.toNat = 0x403860 := by
    rcases anchor with ⟨_,p,hit,low,high,_⟩ | ⟨p,never,_⟩
    · cases List.mem_singleton.mp hit
      exact Nat.le_antisymm high low
    · cases never
  obtain ⟨i,q,tid,active,record,_,child,_⟩ := prior.endpoint.refined.kill.call sel (by rw [pc]; decide)
  have start : RecordedChild pre := ⟨i,q,tid,⟨active,record⟩,child⟩
  have away := row_no_number (n := 1) inv cut own stay (by decide +kernel)
  have advance {p x rest} (split : h = p ++ x :: rest) (old : RecordedChild p)
      (noWrite : ∀ c, x.call = some c → c.tid = pid1 → c.nr ≠ 1) : RecordedChild (p ++ [x]) := by
    obtain ⟨_,target,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv inv.sourceFacts split
    exact keepRecordedChild target noWrite old
  apply Pid1FdSources.after_anchor (C := fun g _ => RecordedChild g) inv cut
    (advance cut start (away e List.mem_cons_self))
  intro p x rest split old
  apply advance (rest := rest) (by simp [cut,split]) old
  exact away _ (by simp [split])

/-- The active child has been reaped by the time PID 1 has saved any of its three launch reads. -/
theorem waitedAtSavedRead {h s w task entry i q} (inv : Invariant installed h s w)
    (saved : SavedCall h s task entry 0) (active : Active h i q) : ∃ status, q.waited = some status := by
  obtain ⟨j,row,tid,live,child⟩ := childAtSavedRead inv saved
  cases Option.some.inj (active.1.symm.trans live.1)
  cases Option.some.inj (active.2.symm.trans live.2)
  cases wait : q.waited with
  | some status => exact ⟨_,rfl⟩
  | none =>
    have empty := noChildAtSavedRead inv saved
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at empty
    simp [Launch.activeChild,active.1,active.2,wait,child] at empty

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Kept Pid1OpenSites Pid1FdSources PipeSlots

private def PipeEnd (L : Nat → Option OpenFile) (fd : Nat) (id : PipeId) : Prop :=
  ∃ f, L fd = some f ∧ f.target = .pipe id

private def Paired (h : List Edge) : Prop :=
  (∃ id, PipeEnd (pid1FdLedger h) 4 id ∧ PipeEnd (pid1FdLedger h) 5 id) ∧
  (∃ id, PipeEnd (pid1FdLedger h) 6 id ∧ PipeEnd (pid1FdLedger h) 7 id)

private theorem installedPair {which h s n} (ret : PipeReturn which h s)
    (pair : Pid1Prov.ForkPairReply ret.before ret.after_ which.fildes.toNat n (n+1)) :
    PipeEnd (pid1FdLedger h) n ret.before.external.freshPipe ∧
    PipeEnd (pid1FdLedger h) (n+1) ret.before.external.freshPipe := by
  refine ⟨⟨Llama2c.pipeFile _ 0,?_,rfl⟩,⟨Llama2c.pipeFile _ 1,?_,rfl⟩⟩
  · simpa only [Nat.ne_add_one, ↓reduceIte] using (ret.ledgerFile n).trans (pair.files n)
  · simpa only [↓reduceIte] using (ret.ledgerFile (n+1)).trans (pair.files (n+1))

private theorem pairs_at_return (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s}
    (last : PipeReturn .third h s) (ok : s.regValue .rax = 0) : Paired h := by
  obtain ⟨_,_,⟨out⟩,okO,sameO,_⟩ := previousPipeReturn bss true
    last.prior last.source (here_pending last.call) last.issue last.caller
  obtain ⟨_,_,⟨input⟩,okI,sameI,_⟩ := previousPipeReturn bss false
    out.prior out.source (here_pending out.call) out.issue out.caller
  obtain ⟨ri,wi,i⟩ := input.chosen okI
  obtain ⟨ro,wo,o⟩ := out.chosen okO
  obtain ⟨rs,ws,k⟩ := last.chosen ok
  have io := input.ordered frame out i o sameI
  have os := out.ordered frame last o k sameO
  obtain ⟨_,_,_,_,ti⟩ := i.tables
  obtain ⟨_,_,_,_,to_⟩ := o.tables
  obtain ⟨_,_,_,_,ts⟩ := k.tables
  have sorted := And.intro ti.choice.ordered (And.intro to_.choice.ordered ts.choice.ordered)
  have lo := i.range.1
  have hi := k.range.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : ri = 2 ∧ wi = 3 ∧ ro = 4 ∧ wo = 5 ∧ rs = 6 ∧ ws = 7 := by omega
  obtain ⟨rd,wr⟩ := installedPair out o
  have keep {n} (old : PipeEnd (pid1FdLedger last.history) n out.before.external.freshPipe) :
      PipeEnd (pid1FdLedger h) n out.before.external.freshPipe := by
    obtain ⟨f,slot,tar⟩ := old
    obtain ⟨f',slot',tar',_⟩ := last.keepEnd frame slot tar
    exact ⟨f',slot',tar'⟩
  exact ⟨⟨_,keep (sameO.symm ▸ rd),keep (sameO.symm ▸ wr)⟩,⟨_,installedPair last k⟩⟩

private theorem pipeEnd_keep {S L M id n} (same : Same S L M) (away : ¬ S n) (old : PipeEnd L n id) :
    PipeEnd M n id := by
  obtain ⟨f,look,tar⟩ := old
  obtain ⟨f',found,_,eq⟩ := (same n away).2 f look
  exact ⟨f',found,(eq.eq ⟨by rw [tar]; nofun,by rw [tar]; nofun,by rw [tar]; nofun⟩).trans tar⟩

private theorem pairs_survive : SurvivesInputClose (fun h _ => Paired h) := by
  intro g h t s old _ table
  obtain ⟨⟨out,rd,wr⟩,⟨st,rs,ws⟩⟩ := old
  exact ⟨⟨out,pipeEnd_keep table (by decide) rd,pipeEnd_keep table (by decide) wr⟩,
    ⟨st,pipeEnd_keep table (by decide) rs,pipeEnd_keep table (by decide) ws⟩⟩

set_option maxRecDepth 100000

private theorem pairs_at_fall (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x402c4d) : Paired h := by
  have live : ∃ p ∈ (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.statusTest).live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,⟨by change 0x402c44 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x402c4d; rw [pc]; decide,List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,stack⟩,regs,ledger,kept⟩ :=
    wordRow_anchor bss (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.statusClosed) (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x400117 [0x402c3f] := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x400117 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  obtain ⟨ret⟩ := pipeReturn_at (which := .third) bss prev past selected ip stack
  have rax : s.regValue .rax = e.before.regValue .rax := (regs .rax (by decide)).trans
    (reg_kept (pc := 0x400117) (reg := .rax) (by decide +kernel) prev selected (congrArg BitVec.toNat ip) step)
  have sign := pipeFall_nonnegative .third inv src on (congrArg BitVec.toNat pc)
  have ok := ret.result.resolve_left (by rw [← rax,sign]; decide)
  unfold Paired
  rw [ledger]
  exact pairs_at_return frame bss ret ok

private theorem pairs_at_load (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4033ef) : Paired h := by
  have live : ∃ p ∈ (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.afterTest).live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4032c7,0x4033ef,[]⟩, by decide, ⟨by change 0x4032c7 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x4033ef; rw [pc]; decide, List.nil_prefix⟩⟩
  obtain ⟨g,e,_,_,prev,past,_,selected,step,⟨p,mem,lo,hi,_⟩,_,ledger,kept⟩ :=
    wordRow_anchor bss (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ForkWords ProvableZdr.Gate.Proof.Sub.Pid1FdSources.afterClosed) (by decide +kernel) (by decide +kernel)
      ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture on) live
  obtain rfl : p = Span.at 0x402c4d := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x402c4d := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
  unfold Paired
  rw [ledger]
  exact pairs_at_fall frame bss prev past selected ip

private theorem pairs_in_fork (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (lo : 0x400200 ≤ ctx.RIP.toNat) (hi : ctx.RIP.toNat ≤ 0x400214) : Paired h := by
  have atLoad : AtInputLoad (fun h _ => Paired h) := by
    intro g t v before past on pc
    exact ⟨pairs_at_load frame bss before past on pc,(inputCloseMaterial_of frame bss before past on pc).2⟩
  have copy : CopyFdClaim (fun h _ => Paired h) := by
    intro g h t s old eq _
    simpa only [Paired,eq] using old
  exact claim_in_fork_wrapper bss copy
    (fun prev past => after_input_close_of_load frame bss pairs_survive atLoad prev past) inv src here lo hi

private theorem pipeEnd_actual {h s n id} (agrees : Agrees (pid1FdLedger h) s)
    (old : PipeEnd (pid1FdLedger h) n id) :
    ∃ f, descriptorFile? s pid1 n = some f ∧ f.target = .pipe id := by
  obtain ⟨g,look,tar⟩ := old
  obtain ⟨f,found,_,eq⟩ := agrees.held n g look
  exact ⟨f,found,(eq.eq ⟨by rw [tar]; nofun,by rw [tar]; nofun,by rw [tar]; nofun⟩).trans tar⟩

private structure ReadChannels (h : List Edge) : Prop where
  recorded : ∃ i q output marker, (monAt installed h).active = some i ∧
    (monAt installed h).attempts[i]? = some q ∧ q.pipes[1]? = some output ∧
    q.pipes[2]? = some marker ∧ PipeEnd (pid1FdLedger h) 4 output ∧
    PipeEnd (pid1FdLedger h) 6 marker

/-- PID 1's two read ends and the child's two write ends came from the same
allocations. The post-fork monitor identifies both allocated pipes. -/
private theorem channels_at_fork (frame : Pid1FdsFrame) (bss : BssFdStepSrc)
    {h s w ans u es args} {tid : Tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : SourceFacts (h ++ [⟨s,.reply ans,u,es⟩]) u)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57) (step : Engine.step P s (.reply ans) = .next u es)
    (seen : (Edge.mk s (.reply ans) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (pos : 0 < tid.val) : ReadChannels (h ++ [⟨s,.reply ans,u,es⟩]) := by
  let e := Edge.mk s (.reply ans) u es
  have empty := Extra.ChildTrack.empty_at_pending_fork inv src.machine src.extra.transfers src.prefixMachine call nr
  obtain ⟨p,born⟩ := Extra.ChildTrack.birth_at_fork target.extra.childTrack empty seen rfl rfl rfl pos
  obtain ⟨_,bound,_,_,⟨q,active,atQ,_,_,out,st⟩,_,_,_,_,_,_,ow,sw,word,_⟩ := born
  have copy := Extra.ChildTrack.forkCopies_of_reply inv src.machine pending nr step seen
  have oldO := (copy.descriptors 5).1.symm.trans ow
  have oldS := (copy.descriptors p.statusFd).1.symm.trans sw
  have pc : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400214 := by
    obtain ⟨ip,back,row,_⟩ := Sub.Pid1Stack.measured_of_carries src.machine
      (Option.get_mem call.present) (.inl (Cleanup.phase_of_pending call))
    have eq : (Pid1Prov.savedIssueContext call.entry).RIP = ip := by
      change call.entry.returnPoint.rip - 2 = ip
      rw [back]; exact BitVec.add_sub_cancel ip 2
    have num : ∀ z ∈ Coverage.syscallRows, z.2 = 57 → z.1 = 0x400214 := by decide
    rw [eq]; exact num _ row.row (nr ▸ rfl)
  have here := here_pending call
  have low : 0x400200 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat := by omega
  obtain ⟨⟨output,or_,ow'⟩,⟨marker,sr,sw'⟩⟩ := pairs_in_fork frame bss inv src here low (Nat.le_of_eq pc)
  have «ends» := parentEnds_in_fork_wrapper frame bss inv src here low (Nat.le_of_eq pc)
  have upper : p.statusFd < 8 := by
    apply Nat.lt_of_not_ge
    intro high
    have vacant := src.machine.fds.1.2.2.2.2.2.2.2.2 _ high
    rw [oldS] at vacant
    contradiction
  have eqFd : p.statusFd = 7 := by
    have a := KernelFrame.fork_child_bytes_of_mapping inv src.machine src.extra.prefixRest.bssValid step seen bound
      0x451094 4 (by decide) 0 (by decide)
    have v := (word 0 (by simp [Extra.leBytes])).symm.trans (a.trans (ends.writer.word 0 (by decide)))
    have eq := congrArg UInt8.toNat (Option.some.inj v)
    simp only [Extra.leBytes, List.getElem_map, List.getElem_range, Nat.pow_zero, Nat.div_one] at eq
    change p.statusFd % 256 = 7 at eq
    omega
  rw [eqFd] at oldS
  have agrees := agreesAt frame inv src
  obtain ⟨f,fo,tarO⟩ := pipeEnd_actual agrees ow'
  obtain ⟨g,fs,tarS⟩ := pipeEnd_actual agrees sw'
  cases Option.some.inj (fo.symm.trans oldO)
  cases Option.some.inj (fs.symm.trans oldS)
  have outEq : p.output = output := OpenTarget.pipe.inj tarO
  have stEq : p.status = marker := OpenTarget.pipe.inj tarS
  have same : pid1FdLedger (h ++ [e]) = pid1FdLedger h := by
    apply pid1FdLedger_snoc_other
    simp [e,fdReply,pending,nr]
  exact ⟨_,_,output,marker,active,atQ,out.trans (congrArg some outEq),st.trans (congrArg some stEq),
    same ▸ or_,same ▸ sr⟩

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Pid1OpenSites.Launch

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Kept Pid1OpenSites Pid1OpenSites.Launch Pid1FdSources

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def forkToRead : Row where
  anchors := [Span.at 0x40379f]
  live := [⟨0x400200,0x400216,[0x4037a5]⟩,⟨0x4037a5,0x40398b,[]⟩,
    ⟨0x400220,0x400234,[0x4037d9]⟩,⟨0x400220,0x400234,[0x4037fd]⟩,
    ⟨0x400220,0x400234,[0x403821]⟩,⟨0x400330,0x40034b,[0x403849]⟩,
    ⟨0x400280,0x400297,[0x403860]⟩,⟨0x400260,0x400272,[0x403895]⟩,
    ⟨0x4000c0,0x4000d0,[0x4038d7]⟩,⟨0x4066d0,0x406714,[0x40390a]⟩,
    ⟨0x4000c0,0x4000d0,[0x403954]⟩,⟨0x405734,0x4057ce,[]⟩,
    ⟨0x4000c0,0x4000d0,[0x405781]⟩]

private theorem forkToReadClosed : forkToRead.closed = true := by kept_closed forkToRead

private def OnlyPipe (h : List Edge) (q : Attempt) (fd index : Nat) : Prop :=
  ∀ f id, pid1FdLedger h fd = some f → f.target = .pipe id → q.pipes[index]? = some id

private def ReadersAgree (h : List Edge) : Prop :=
  ∀ i q tid, Active h i q → q.child = some tid → OnlyPipe h q 4 1 ∧ OnlyPipe h q 6 2

private theorem forkMatch {h s w d u es w' c n} (inv : Invariant installed h s w)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 57)
    (result : c.result = some n) (pos : 0 < n) : ReadersAgree (h ++ [⟨s,d,u,es⟩]) := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,hd,_⟩ | ⟨a,hd⟩
  · obtain rfl : d = .reply a := hd
    obtain ⟨ref,pending,num,args,_⟩ := Contracts.Attempt.call_reply rfl seen
    cases c with
    | mk tid number raw ret =>
      dsimp only at *
      subst tid; subst number; subst ret
      have value : n = Int.ofNat n.toNat := (Int.toNat_of_nonneg (Int.le_of_lt pos)).symm
      have observed : (Edge.mk s (.reply a) u es).call = some ⟨pid1,57,raw,some (Int.ofNat n.toNat)⟩ := by
        rw [← value]; exact seen
      obtain ⟨⟨j,row,out,mark,act,found,outAt,markAt,⟨f,fo,to_⟩,⟨g,gm,tm⟩⟩⟩ :=
        channels_at_fork
          descriptorFrame
          (SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill) (tid := ⟨n.toNat⟩)
          inv inv.sourceFacts next.sourceFacts pending (BitVec.eq_of_toNat_eq num.symm) step observed (by dsimp; omega)
      intro i q child active _
      cases Option.some.inj (act.symm.trans active.1)
      cases Option.some.inj (found.symm.trans active.2)
      constructor
      · intro x id look kind
        cases Option.some.inj (fo.symm.trans look)
        cases OpenTarget.pipe.inj (to_.symm.trans kind)
        exact outAt
      · intro x id look kind
        cases Option.some.inj (gm.symm.trans look)
        cases OpenTarget.pipe.inj (tm.symm.trans kind)
        exact markAt
  · obtain ⟨pid,t,en,wait,found,phase,num,_⟩ := Contracts.Attempt.call_resume hd seen
    exact (inv.sourceFacts.machine.pid1Ctx.blocked_number ((pid.symm.trans who) ▸ found) phase (num.symm.trans nr)).elim

private def LedgerBack (h g : List Edge) : Prop :=
  ∀ n f id, pid1FdLedger g n = some f → f.target = .pipe id →
    ∃ old, pid1FdLedger h n = some old ∧ old.target = .pipe id

private theorem closeBack {h s w a u es} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply a) = .next u es) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 3) :
    LedgerBack h (h ++ [⟨s,.reply a,u,es⟩]) := by
  obtain ⟨_,_,_,_,effect⟩ := ledger_close inv inv.sourceFacts.machine step pending nr
    (agreesAt descriptorFrame inv inv.sourceFacts)
  intro n f id now pipe
  have transport (kept : SlotKept (pid1FdLedger h n) (pid1FdLedger (h ++ [⟨s,.reply a,u,es⟩]) n)) :
      ∃ old, pid1FdLedger h n = some old ∧ old.target = .pipe id := by
    rw [now] at kept
    cases before : pid1FdLedger h n with
    | none => rw [before] at kept; exact kept.elim
    | some old =>
      rw [before] at kept
      exact ⟨old,rfl,ChildReadEnds.pipe_of_targetKept_back kept.2 pipe⟩
  rcases effect with ⟨_,_,all⟩ | ⟨_,_,empty,others⟩
  · exact transport (all n)
  · by_cases named : n = ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
    · rw [named,empty] at now; contradiction
    · exact transport (others _ named)

private theorem keepAgree {h s w d u es w'} (inv : Invariant installed h s w)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (step : Engine.step P s d = .next u es)
    (back : LedgerBack h (h ++ [⟨s,d,u,es⟩])) (old : ReadersAgree h) :
    ReadersAgree (h ++ [⟨s,d,u,es⟩]) := by
  let e := Edge.mk s d u es
  intro i q tid active child
  have evo := Pid1OpenSites.Marker.historyStep next
  have live := active.1
  have here := active.2
  rw [ChildAssembly.ActiveKeep.monAt_snoc] at live here
  rcases evo.active_new i live with prev | pushed
  · cases record : (monAt installed h).attempts[i]? with
    | none =>
      have bound : (monAt installed h).attempts.size ≤ i := by
        simpa only [Array.getElem?_eq_none_iff] using record
      rw [(evo.pushed i q bound here).2.1] at child; contradiction
    | some last =>
      obtain ⟨q',hit,_,_,keep,birth,_,_,_,_,pipes⟩ := evo.active_evo i last prev record
      cases Option.some.inj (hit.symm.trans here)
      cases prior : last.child with
      | none =>
        obtain ⟨c,n,call,who,nr,res,pos,_⟩ := birth prior (by simp [child])
        exact forkMatch inv next step call who nr res pos i _ tid active child
      | some id =>
        have pEq := pipes.resolve_right (fun change => by rw [prior] at change; cases change.1)
        have one {fd index} (holds : OnlyPipe h last fd index) : OnlyPipe (h ++ [e]) q fd index := by
          intro f pid look kind
          obtain ⟨g,found,tar⟩ := back fd f pid look kind
          simpa only [pEq] using holds g pid found tar
        obtain ⟨out,mark⟩ := old i last id ⟨prev,record⟩ prior
        exact ⟨one out,one mark⟩
  · rw [(evo.pushed i q pushed here).2.1] at child; contradiction


private theorem rowBack {h s w d u es} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es)
    (window : ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true →
      ∃ span ∈ forkToRead.live ++ forkToRead.anchors, onSpan h ctx span) :
    LedgerBack h (h ++ [⟨s,d,u,es⟩]) := by
  cases fd : fdReply ⟨s,d,u,es⟩ with
  | none =>
    intro n f id look kind
    exact ⟨f,pid1FdLedger_snoc_other fd ▸ look,kind⟩
  | some pair =>
    obtain ⟨⟨ans,rfl⟩,_⟩ := fdReply_facts inv inv.sourceFacts.machine step fd
    simp only [fdReply] at fd
    split at fd
    · obtain ⟨call,pending,atFd⟩ := Option.bind_eq_some_iff.mp fd
      split at atFd
      · rename_i member
        obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
        have row := Pid1Entries.Phase.saved_row inv.sourceFacts.machine found (.inl phase)
        let z : Nat × Nat := ((Pid1Prov.savedIssueContext call.entry).RIP.toNat,(Engine.syscallNumber call.entry.context).toNat)
        have reached := ChildAssembly.LaunchActiveProof.syscall_reached z row
        obtain ⟨sp,hit,on⟩ := window (Pid1Prov.savedIssueContext call.entry) (here_pending (s := s) call) reached
        have only : ∀ z ∈ Coverage.syscallRows, z.2 ∈ [2,3,41,293] →
            ∀ p ∈ forkToRead.live ++ forkToRead.anchors, p.has z.1 = true → z.2 = 3 := by decide +kernel
        exact closeBack inv step pending (BitVec.eq_of_toNat_eq (only z row member sp hit (has_of_on on)))
      · contradiction
    · contradiction

/-- Any pipe present in the saved read's numbered slot belongs to its active attempt. -/
theorem savedReadSlots {h s w t en i q} (inv : Invariant installed h s w)
    (saved : SavedCall h s t en 0) (active : Active h i q) :
    (∀ f id, pid1FdLedger h 4 = some f → f.target = .pipe id → q.pipes[1]? = some id) ∧
    (∀ f id, pid1FdLedger h 6 = some f → f.target = .pipe id → q.pipes[2]? = some id) := by
  obtain ⟨pre,e,v,tail,cut,prior,⟨j,run⟩,on,anchor,stay⟩ :=
    sinceRead
      forkToReadClosed ⟨rfl,rfl,rfl⟩ (by decide +kernel) inv saved
  have pc : e.before.RIP = 0x40379f := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,never,_⟩
    · cases List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases never
  obtain ⟨idx,row,act,_,empty⟩ := sampledBeforeFork prior on pc
  have initial : ReadersAgree pre := by
    intro i q tid active child
    cases Option.some.inj (act.1.symm.trans active.1)
    cases Option.some.inj (act.2.symm.trans active.2)
    rw [empty] at child
    contradiction
  have extend {g : List Edge} {x : Edge} {rest} (split : h = g ++ x :: rest)
      (prev : ReadersAgree g) (back : LedgerBack g (g ++ [x])) : ReadersAgree (g ++ [x]) := by
    obtain ⟨_,old⟩ := inv_at inv split
    obtain ⟨_,next,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv inv.sourceFacts split
    exact keepAgree old next (step_at inv split) back prev
  have start : ReadersAgree (pre ++ [e]) := by
    apply extend cut initial
    intro n f id look tar
    rw [pid1FdLedger_snoc_other (show fdReply e = none by simp [fdReply,run])] at look
    exact ⟨_,look,tar⟩
  have all : ReadersAgree h := by
    apply after_anchor (C := fun g _ => ReadersAgree g) inv cut start
    intro p x rest split old
    have full : h = (pre ++ e :: p) ++ x :: rest := by simp [cut,split]
    obtain ⟨_,before⟩ := inv_at inv full
    exact extend full old (rowBack before (step_at inv full) (stay p x rest split))
  obtain ⟨idx,record,tid,act,child⟩ := childAtSavedRead inv saved
  cases Option.some.inj (active.1.symm.trans act.1)
  cases Option.some.inj (active.2.symm.trans act.2)
  exact all _ _ _ active child

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Kept CallSetup Census Census.Prov Pid1OpenSites Pid1OpenSites.Launch Pid1FdSources HandlerWalks

private theorem loadedNumber {r : Row} {h s w} {ctx : ThreadContext} {pc : BitVec 64} {fd : Nat}
    (inv : Invariant installed h s w) (range : r.Since h s ctx.get)
    (anch : r.anchors = [Span.at pc.toNat]) (no : r.returns = []) (watched : X86.Syntax.Reg.r15 ∈ r.regs)
    (at_ : pc = 0x4038b9 ∧ fd = 6 ∨ pc = 0x403910 ∧ fd = 4) :
    ((ctx.get .r15).setWidth 32).toNat = fd := by
  obtain ⟨pre,e,_,rest,i,split,before,run,sel,anchor,regs,_,_,_⟩ := range
  have ip : e.before.RIP = pc := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
    · rw [anch] at mem
      cases List.mem_singleton.mp mem
      exact BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    · rw [no] at mem; cases mem
  have step := step_at inv split
  rw [run] at step
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have on : e.before.RIP = 0x4038b9 ∨ e.before.RIP = 0x403910 := ip ▸ at_.imp And.left And.left
  have value := readerWord_loaded before (Kept.parts_of_src before.sourceFacts)
    (fun cut => Kept.parts_of_src (src_at before.sourceFacts cut)) sel on step
  obtain ⟨out, marker⟩ : StoredEnd pre e.before 0x451088 4 0 ∧ StoredEnd pre e.before 0x451090 6 0 := by
    apply (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.readers_at_load) (bss := bss) (inv := before)
      (src := before.sourceFacts) (on := sel) (site := on) <;> exact descriptorFrame
  rw [regs _ watched,value]
  rcases at_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [ite_eq_left ip,WordAt.load32 (addr := 0x451090) sel (by decide) (by decide) marker.word]
    rfl
  · rw [ite_eq_right (by rw [ip]; decide),WordAt.load32 (addr := 0x451088) sel (by decide) (by decide) out.word]
    rfl

/-- The saved scalar read names slot six in the marker wrapper and slot four in both output wrappers. -/
theorem savedReadFd {h s w t en caller} (inv : Invariant installed h s w) (saved : SavedCall h s t en 0)
    (member : caller ∈ [0x4038d7,0x403954,0x405781]) (stack : [caller] <+: callSites h) :
    ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat = if caller = 0x4038d7 then 6 else 4 := by
  let ctx := Pid1Prov.savedIssueContext en
  obtain ⟨here,pc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
    ProvableZdr.Gate.Proof.Sub.PostForkRows.savedReadPC) inv saved
  have parts := Kept.parts_of_src inv.sourceFacts
  have past : ∀ {pre x rest}, h = pre ++ x :: rest → Parts pre x.before :=
    fun sp => Kept.parts_of_src (src_at inv.sourceFacts sp)
  change ((ctx.get .rdi).setWidth 32).toNat = _
  rw [armRead_arg1 inv parts past here pc ⟨_,member,stack⟩]
  have span : onSpan h ctx ⟨0x4000c0,0x4000d0,[caller]⟩ :=
    ⟨by change 0x4000c0 ≤ (Pid1Prov.savedIssueContext en).RIP.toNat; rw [pc]; decide,
     by change (Pid1Prov.savedIssueContext en).RIP.toNat ≤ 0x4000d0; rw [pc]; decide,stack⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact loadedNumber (pc := 0x4038b9) (fd := 6) inv (markerFd_since inv parts past ctx here ⟨_,by decide,span⟩)
      rfl rfl (by decide) (.inl ⟨rfl,rfl⟩)
  all_goals
    exact loadedNumber (pc := 0x403910) (fd := 4) inv (outputFd_since inv parts past ctx here ⟨_,by decide,span⟩)
      rfl rfl (by decide) (.inr ⟨rfl,rfl⟩)

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Pid1OpenSites Pid1OpenSites.Launch ForkHistory Contracts.Attempt

private theorem slotForward {s u : KernelState} {n id} (eq : Pid1FdsEq s.external u.external)
    (before : descriptorId s pid1 n = some id) : descriptorId u pid1 n = some id := by
  simp only [descriptorId,Option.bind_eq_bind,Option.bind_eq_some_iff] at before
  obtain ⟨t,row,table,tableAt,desc,slot,name⟩ := before
  obtain ⟨next,found,ft,_⟩ := eq.task t row
  obtain ⟨tbl,after,same,_⟩ := eq.table t table row tableAt
  simpa only [descriptorId,found,Option.bind_eq_bind,Option.bind_some,ft,after,same,slot] using name

private theorem blockedSlot {h s w a u es c t en wait} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply a) = .next u es) (call : (Edge.mk s (.reply a) u es).call = some c)
    (who : c.tid = pid1) (zero : c.nr = 0) (found : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked en wait) :
    ∃ ofd, wait.references.head? = some ofd ∧
      descriptorId u pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat = some ofd := by
  have mi := inv.sourceFacts.machine
  obtain ⟨r,ran,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call who
  obtain ⟨ref,_,_,args,_⟩ := Contracts.Attempt.call_reply rfl call
  have parent : KernelData.PendingSyscall s.external pid1 := who ▸ ref
  have args' : c.args = Engine.syscallArguments parent.entry.context := by
    cases c with
    | mk tid nr raw ret =>
      dsimp only at who
      subst tid
      exact args
  obtain ⟨selected,foundP,phaseP⟩ := pendingSyscall_lookup parent
  rw [zero] at ran
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨handled,restore,exec⟩ := Handlers.read ready mi.sockets (ChildCases.callerTargets mi parent) ran
  obtain ⟨old,row,ph⟩ := (KernelFrame.completion (handled.ready ready) restore finish).rows.waits
    pid1 en wait ⟨_,found,phase⟩
  have blocked : r.outcome = .blocked := by
    cases out : r.outcome with
    | blocked => rfl
    | returns v =>
      have none : r.kernel.pendingSyscall? pid1 = none := by
        cases pending : r.kernel.pendingSyscall? pid1 with
        | none => rfl
        | some ref =>
          obtain ⟨_,atTask,pendingPhase⟩ := pendingSyscall_lookup ref
          cases Option.some.inj (atTask.symm.trans row)
          rw [ph] at pendingPhase
          contradiction
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,none] at finish
      split at finish <;> try contradiction
      -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap).
      split at finish <;> first
        | contradiction
        | (exfalso; revert finish; (repeat' split) <;> simp; done)
    | exits =>
      simp [Engine.completeSyscall,Rseq.guardTransition,out,row,ph,Task.exitWork] at finish
      split at finish <;> contradiction
    | restores ctx fp => exact (restore ctx fp out).elim
    | executes ep sp => exact (exec ep sp out).elim
  obtain ⟨ctx,table,desc,tables,tabled,slot,effect⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst ProvableZdr.Gate.Proof.read_dispatch_parks)
      (ChildCases.callerTargets mi parent) mi.sockets ran blocked
  have cur := tables.current.trans selected
  have task : ctx.kernel.task? pid1 = some parent.task := by
    simpa only [KernelData.task?,tables.tasks] using foundP
  have tab : ctx.kernel.fileTable? parent.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,task,Option.bind_some] using tabled
  have forward := (Pid1FdsEq.TablesOpenEq.completeSyscall (handled.ready ready) restore finish).toPid1FdsEq
  have saved {b : Task} {entry : SyscallEntry} {reason : Wait}
      (prior : ctx.kernel.task? pid1 = some b) (oldPhase : b.phase = .syscall entry)
      (held : reason.references.head? = some desc.openFileId)
      (update : r.kernel = ctx.kernel.setTask pid1 {b with phase := .blocked entry reason}) :
      ∃ id, wait.references.head? = some id ∧
        descriptorId u pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat = some id := by
    cases Option.some.inj (prior.symm.trans task)
    cases Task.Phase.syscall.inj (oldPhase.symm.trans phaseP)
    rw [update,task?_setTask,ite_eq_left rfl] at row
    cases row
    cases ph
    refine ⟨_,held,slotForward (s := {s with external := r.kernel}) forward ?_⟩
    simp only [descriptorId,update,task?_setTask,Option.bind_eq_bind]
    change (ctx.kernel.fileTable? parent.task.fileTable).bind _ = _
    rw [tab,← args']
    simp only [Option.bind_some,slot,pure]
  rcases effect with ⟨tid,b,entry,reason,chosen,atB,oldPhase,pipe,update⟩ | ⟨it,name,recv⟩
  · cases Option.some.inj (chosen.symm.trans cur)
    apply saved atB oldPhase _ update
    rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  · cases recv with
    | @blocked tid b entry chosen atB oldPhase update =>
      cases Option.some.inj (chosen.symm.trans cur)
      apply saved atB oldPhase _ update
      exact congrArg some name


open CallSetup Kept Pid1FdSources

private abbrev ReadCaller (h : List Edge) := ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h

private theorem knownPipeWait {h s w t en wait} (inv : Invariant installed h s w)
    (chain : ReadCaller h) (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : Engine.syscallNumber en.context = 0) : ∃ file, ChildFds.PipeReadOf wait file := by
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  apply HandlerWalks.armWait descriptorFrame _ _ inv _ chain found phase nr
  · exact fun cut prior sel pc => markerReader_at_load descriptorFrame bss prior (src_at inv.sourceFacts cut) sel pc
  · exact fun cut prior sel pc => outputReader_at_load descriptorFrame bss prior (src_at inv.sourceFacts cut) sel pc
  · exact fun cut => Kept.parts_of_src (src_at inv.sourceFacts cut)

private theorem readWaitSlot {h s w t en wait} (inv : Invariant installed h s w)
    (chain : ReadCaller h) (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : Engine.syscallNumber en.context = 0) :
    ∃ ofd, wait.references.head? = some ofd ∧
      descriptorId s pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat = some ofd := by
  let waits (g : List Edge) (s : KernelState) := ∀ {t en wait}, ReadCaller g →
    s.external.task? pid1 = some t → t.phase = .blocked en wait → Engine.syscallNumber en.context = 0 →
    ∃ id, wait.references.head? = some id ∧
      descriptorId s pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat = some id
  have trace {g s w} (inv : Invariant installed g s w) : MTruncate.InitSig.InitSignalsEmpty s ∧ waits g s := by
    induction inv.reached generalizing w with
    | boot ok loaded =>
      refine ⟨MTruncate.InitSig.boot ok loaded,?_⟩
      intro t en wait _ found phase _
      obtain ⟨task,lookup,user⟩ := (boot_pid1_process loaded).2
      cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at user
      contradiction
    | @snoc h s d u es reach step ih =>
      let e := Edge.mk s d u es
      obtain ⟨v,arch⟩ := inv.prefix h.length e (by simp [e])
      have before : Invariant installed h s v := by simpa [e] using arch
      obtain ⟨empty,old⟩ := ih before
      have mi := before.sourceFacts.machine
      refine ⟨MTruncate.InitSig.step before mi empty step,?_⟩
      intro t en wait site found ph num
      have back (keep : stackChange e = .keep) : ReadCaller h := by
        change ReadCaller (h ++ [e]) at site
        simpa only [ReadCaller,callSites,callStack_snoc,keep,adjustStack] using site
      by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
      · obtain ⟨c,seen,who,nr⟩ := observed
        cases d with
        | reply a => exact blockedSlot before step seen who nr found ph
        | resume tid a =>
          obtain ⟨pid,task,entry,reason,lookup,blocked,number,_,_⟩ := Contracts.Attempt.call_resume rfl seen
          cases pid.symm.trans who
          have oldSite := back (by simp [e,stackChange])
          have number' : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
          obtain ⟨id,held,slot⟩ := old oldSite lookup blocked number'
          obtain ⟨file,pipe⟩ := knownPipeWait before oldSite lookup blocked number'
          have head : reason.references.head? = some file := by
            rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
          cases Option.some.inj (held.symm.trans head)
          obtain ⟨g,m,task',entry',wait',_,post,got,was,_,retry,_⟩ := (KernelFrame.resume mi step).trace
          cases Option.some.inj (got.symm.trans lookup)
          cases was.symm.trans blocked
          obtain ⟨rfl,newPipe,_,_⟩ := ChildFds.retryTrace_pipe_read pipe retry
            (by simpa only [KernelData.task?,post.tasks] using found) ph
          refine ⟨_,?_,slotForward (fdsEq_of_skip descriptorFrame before mi step rfl) slot⟩
          rcases newPipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
        | _ => cases seen
      · obtain ⟨t',lookup,blocked⟩ := HandlerWalks.armReadPeerWait before mi empty step found ph num
          (fun c seen who nr => observed ⟨c,seen,who,nr⟩)
        have idle : ¬Control.selected s := by
          rintro ⟨_,user⟩
          simp [lookup,blocked,Task.Phase.isUser] at user
        have keep : stackChange e = .keep := by cases d <;> simp [e,stackChange,idle]
        obtain ⟨file,ref,slot⟩ := old (back keep) lookup blocked num
        have missing : s.external.pendingSyscall? pid1 = none := by
          cases pending : s.external.pendingSyscall? pid1 with
          | none => rfl
          | some c =>
            obtain ⟨_,f,ph⟩ := pendingSyscall_lookup c
            cases Option.some.inj (f.symm.trans lookup)
            rw [blocked] at ph
            contradiction
        have skip : fdReply e = none := by cases d <;> simp [e,fdReply,missing]
        exact ⟨file,ref,slotForward (fdsEq_of_skip descriptorFrame before mi step skip) slot⟩
  exact (trace inv).2 chain found phase nr

/-- A blocked launch read retains exactly the open description named by the saved argument. -/
theorem savedReadFile {h s w t en} (inv : Invariant installed h s w) (call : SavedCall h s t en 0) :
    savedFile s t en = descriptorFile? s pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat := by
  rcases call.saved with pending | ⟨wait,phase⟩
  · simp [savedFile,pending]
  · obtain ⟨file,held,slot⟩ := readWaitSlot inv (launchReadCallers inv call) call.found phase (BitVec.eq_of_toNat_eq call.number)
    have same : descriptorFile? s pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat =
        (descriptorId s pid1 ((Engine.syscallArguments en.context).arg1.setWidth 32).toNat).bind s.external.openFiles.openFiles.get? := by
      simp only [descriptorId,descriptorFile?,Option.bind_eq_bind,Option.bind_assoc,pure,Option.bind_some]
    rw [same,slot]
    simp [savedFile,phase,Task.heldWait,held]

end ProvableZdr.Gate.Proof.Sub.PostForkRows

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open CallSetup Kept Pid1OpenSites Pid1OpenSites.Launch Pid1FdSources ForkHistory Contracts.Attempt

/-- Both pending and blocked reads use the pipe recorded for their physical caller. -/
theorem savedReadChannel {h s w t en i q caller} (inv : Invariant installed h s w)
    (saved : SavedCall h s t en 0) (active : Active h i q)
    (mem : caller ∈ [0x4038d7,0x403954,0x405781]) (stack : [caller] <+: callSites h) :
    ∃ f id, savedFile s t en = some f ∧ f.target = .pipe id ∧
      q.pipes[if caller = 0x4038d7 then 2 else 1]? = some id := by
  obtain ⟨f,id,found,kind⟩ := launchReadPipe inv saved
  refine ⟨f,id,found,kind,?_⟩
  rw [savedReadFile inv saved,savedReadFd inv saved mem stack] at found
  have agrees := agreesAt descriptorFrame inv inv.sourceFacts
  have fields := found
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at fields
  obtain ⟨_,init,_,tab,_,_,_⟩ := fields
  obtain ⟨old,prior⟩ := agrees.ledger_of_held init tab found
  obtain ⟨file,lookup,_,same⟩ := agrees.held _ old prior
  cases Option.some.inj (lookup.symm.trans found)
  have pipe := ChildReadEnds.pipe_of_targetKept_back same kind
  have «slots» := savedReadSlots inv saved active
  by_cases marker : caller = 0x4038d7
  · simp only [marker,ite_true] at prior ⊢
    exact «slots».2 _ _ prior pipe
  · simp only [marker,ite_false] at prior ⊢
    exact «slots».1 _ _ prior pipe

end ProvableZdr.Gate.Proof.Sub.PostForkRows
