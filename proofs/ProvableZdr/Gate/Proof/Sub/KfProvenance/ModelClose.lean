import ProvableZdr.Gate.Contracts.Cleanup.SiteOrigin
import ProvableZdr.Gate.Proof.Sub.EmitCuts.C1Assembly
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Contracts.Receive.WeightsControl
import ProvableZdr.Gate.Contracts.Wire.AttestPublicBytes
import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxCryptoParts
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRowFacts
import ProvableZdr.Gate.Proof.Sub.KfProvenance.FinalCounterBranch
import ProvableZdr.Gate.Proof.Sub.KfProvenance.OutboundMarkers
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ClosePaths
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ControlRegion
import ProvableZdr.Gate.Proof.Files.ModelObserve
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteSize
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteFrame
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelResume
import ProvableZdr.Gate.Proof.Sub.KfProvenance.TruncateClose
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Proof.Cleanup ProvableZdr.Gate.Proof.Cleanup.C1

open Sub.Kept

def ModelWrite (e : Edge) : Prop :=
  ∃ c f n, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ e.callFile c = some f ∧
    f.target = .file 7 ∧ c.result = some n ∧ 0 < n

private theorem model_write_frame {h s w pre e tail}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ e :: tail) (write : ModelWrite e) :
    ∃ st a u es c f n fr, e = ⟨st,.reply a,u,es⟩ ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧
      e.callFile c = some f ∧ f.target = .file 7 ∧ c.result = some n ∧ 0 < n ∧
      (CallSetup.callStack pre).head? = some fr ∧ fr.edge.before.RIP.toNat = 0x4031e9 := by
  obtain ⟨c,f,n,seen,pid,nr,file,target,result,pos⟩ := write
  obtain ⟨st,d,u,es⟩ := e
  obtain ⟨_,prior⟩ := Sub.Pid1FdSources.inv_at inv cut
  have old := Sub.Kept.src_prefix src cut
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    have actual := Contracts.Attempt.call_reply rfl seen
    rw [pid] at actual
    obtain ⟨call,_,num,args,_⟩ := actual
    have fd : descriptorFile? st pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some f := by
      change descriptorFile? st c.tid (c.args.arg1.setWidth 32).toNat = some f at file
      simpa only [pid,args] using file
    obtain ⟨fr,head,_,atCall,_⟩ := Pid1Entries.ModelFile.weights_write_frame prior old call
      (BitVec.eq_of_toNat_eq (num.symm.trans nr)) fd target
    exact ⟨st,a,u,es,c,f,n,fr,rfl,seen,pid,nr,file,target,result,pos,head,atCall⟩
  · change d = .resume c.tid a at dec
    rw [pid] at dec
    subst d
    rcases Pid1Entries.ModelFile.resume_target old.machine (Sub.Pid1FdSources.step_at inv cut) seen file with
      ⟨p,pipe⟩ | ⟨id,sock⟩
    · rw [target] at pipe; cases pipe
    · rw [target] at sock; cases sock

open LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Sub.Pid1OpenSites
open Sub.Pid1FdSources Sub.MTruncate


/-- The measured write loop stops at an error return, the nonfinal chunk branch,
or the instruction that clears the model descriptor for the final close. -/
private def writeLoop : ControlRegion where
  spans := [⟨0x4031e0,0x40329e,[]⟩,⟨0x400160,0x400170,[0x4031e9]⟩]
  exits := [(0x4031f7,0x4057dd),(0x403200,0x4057dd),
    (0x403221,0x402bd8),(0x40329e,0x4032a8)]

set_option maxRecDepth 100000 in
private theorem writeLoop_checked : writeLoop.Checked := by constructor <;> decide +kernel

private theorem close_pc {h s} (src : SourceFacts h s)
    (ref : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber ref.entry.context = 3) :
    (Pid1Prov.savedIssueContext ref.entry).RIP.toNat = 0x400232 := by
  have row := (complete_row src.machine (Option.get_mem ref.present) (.inl (Cleanup.phase_of_pending ref)) 0).1
  rw [nr] at row
  exact (by decide +kernel : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232) _ row rfl

private theorem exit_of_model_write {h s w pre e rest}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ e :: rest) (write : ModelWrite e)
    (ref : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber ref.entry.context = 3) :
    ∃ x ∈ rest, writeLoop.Exit x := by
  obtain ⟨st,a,u,es,c,f,n,fr,rfl,seen,pid,number,file,target,result,pos,head,atCall⟩ :=
    model_write_frame inv src cut write
  let e : Edge := ⟨st,.reply a,u,es⟩
  change h = pre ++ e :: rest at cut
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have actual := Contracts.Attempt.call_reply rfl seen
  rw [pid] at actual
  obtain ⟨call,_,num,_⟩ := actual
  have writeNr : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq (num.symm.trans number)
  have ret := Contracts.Reply.measured_write_return old.machine.pid1Ctx
    ⟨call.task,Option.get_mem call.present,.inl (Cleanup.phase_of_pending call)⟩
    (by rw [writeNr]; rfl)
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x40016e := by
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]; rfl
  have chain : [0x4031e9] <+: callSites pre := by
    cases stack : callStack pre with
    | nil => simp [stack] at head
    | cons top tail =>
      obtain rfl := Option.some.inj (by simpa [stack] using head : some top = some fr)
      unfold callSites
      rw [stack]
      exact ⟨tail.map (fun f => f.edge.before.RIP.toNat),by simp [atCall]⟩
  have start : writeLoop.State pre st := by
    intro ctx here
    obtain rfl := Here.unique here (.inr ⟨call.task,call.entry,Option.get_mem call.present,
      .inl (Cleanup.phase_of_pending call),rfl⟩)
    exact ⟨⟨0x400160,0x400170,[0x4031e9]⟩,by decide,by change 0x400160 ≤ _; omega,
      by change _ ≤ 0x400170; omega,chain⟩
  apply Classical.byContradiction
  intro noExit
  have never : ∀ x ∈ rest, ¬ writeLoop.Exit x := fun x member crossed => noExit ⟨x,member,crossed⟩
  have atStart : writeLoop.State (pre ++ [e]) e.after := by
    rcases ControlRegion.step writeLoop_checked prior old start (step_at inv cut) with ok | bad
    · exact ok
    · obtain ⟨⟨i,eq⟩,_⟩ := bad
      cases eq
  have finish : writeLoop.State h s := by
    apply after_anchor inv cut atStart
    intro p x end_ split state
    have atX : h = (pre ++ e :: p) ++ x :: end_ := by simp [cut,split]
    obtain ⟨_,px⟩ := inv_at inv atX
    exact (ControlRegion.step writeLoop_checked px (src_at src atX) state (step_at inv atX)).resolve_right
      (never x (split ▸ List.mem_append_right _ List.mem_cons_self))
  obtain ⟨p,mem,on⟩ := finish _ (.inr ⟨ref.task,ref.entry,Option.get_mem ref.present,
    .inl (Cleanup.phase_of_pending ref),rfl⟩)
  have has := has_of_on on
  rw [close_pc src ref nr] at has
  exact Bool.noConfusion (((by decide : ∀ q ∈ writeLoop.spans, q.has 0x400232 = false) p mem).symm.trans has)

/-- A positive accounted inode size cannot survive a successful exclusive create.
A quiet writer edge also excludes a completed truncating open. -/
private theorem no_new_model {h s w d u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (run : Engine.step P s d = .next u es) (only : OnlyModelFile ⟨s,d,u,es⟩)
    (quiet : Files.QuietWriter ⟨s,d,u,es⟩) {k} (sz : Pid1Entries.ModelFile.KnownSize u.external k)
    (nonempty : k ≠ 0) : ¬ ModelOpen.ModelOpenTwo ⟨s,d,u,es⟩ := by
  rintro ⟨c,call,pid,nr,flags,ret⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
  rcases flags with create | truncate
  · rcases Contracts.Attempt.call_cases call with ⟨ans,dec,_⟩ | ⟨ans,dec⟩
    · change d = .reply ans at dec
      subst d
      obtain ⟨fs,par,name,md,tree⟩ := Files.good_create_effect src.machine.pid1.pid1Process
        src.machine.pid1.pid1Quiet run call pid nr (BitVec.eq_of_toNat_eq create) ret (by decide) only
      obtain ⟨ps,known⟩ := sz
      rw [tree] at known
      change ((fs.contents.insert 7 (.known 0 {})).get? 7) = some (.known k ps) at known
      simp at known
      omega
    · obtain ⟨_,task,entry,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec call
      rw [pid] at found
      exact (fdCallsAt inv src).notBlocked _ _ _ found blocked (by rw [← num,nr]; decide)
  · have empty := (quiet c call pid).1 nr (BitVec.eq_of_toNat_eq truncate)
    rw [ret] at empty
    cases empty

/-- The final inode length identifies a positive write after which every model
write is silent or interrupted, and slot 2 is never reacquired by open. -/
private theorem last_accounted_write
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s) {h s w}
    (inv : Invariant installed h s w)
    (tracked : Files.Tracked (Contracts.Reply.cls (monAt installed h).session.phase))
    (nonempty : (Files.stored (monAt installed h)).length ≠ 0) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ ModelWrite e ∧
      ∀ x ∈ tail, Files.QuietWriter x ∧ ¬ ModelOpen.ModelOpenTwo x := by
  let X := fun h (_ : KernelState) => Files.Tracked (Contracts.Reply.cls (monAt installed h).session.phase) →
    (Files.stored (monAt installed h)).length ≠ 0 →
    ∃ pre e tail, h = pre ++ e :: tail ∧ ModelWrite e ∧
      ∀ x ∈ tail, Files.QuietWriter x ∧ ¬ ModelOpen.ModelOpenTwo x
  refine SourceFacts.carried (X := fun h s => ∀ w, Invariant installed h s w → X h s)
    ?_ ?_ inv (sources inv) w inv tracked nonempty
  · intro b s _ _ w _ _ never
    exact (never rfl).elim
  · intro h s w d u es prior old ih run w' after track positive
    let e : Edge := ⟨s,d,u,es⟩
    let mon := monAt installed h
    have snoc : monAt installed (h ++ [e]) = {observe installed mon e with pos := mon.pos + 1} := by
      simp [monAt,mon,monitor,List.foldl_append]
    have known := (Pid1Entries.ModelFile.tracked_size after (sources after)).2 track
    have valid := after.endpoint.monitor
    change (monAt installed (h ++ [e])).valid = true at valid
    change Files.Tracked (Contracts.Reply.cls (monAt installed (h ++ [e])).session.phase) at track
    change (Files.stored (monAt installed (h ++ [e]))).length ≠ 0 at positive
    have keep : Files.stored (monAt installed (h ++ [e])) = Files.stored (observe installed mon e) := by
      rw [snoc]; rfl
    rw [snoc] at valid track
    have acct := (Pid1Entries.ModelFile.tracked_size prior old).1
    rcases (Pid1Entries.ModelAccounting.observe_stored acct valid).2 track with same | ⟨_,empty⟩ | append
    · obtain ⟨was,bytes,quiet⟩ := same
      obtain ⟨pre,x,rest,cut,write,tail⟩ := ih w prior was (fun zero => positive (by rw [keep,bytes]; exact zero))
      have only := (after.edges e (List.mem_append_right _ List.mem_cons_self)).files
      have no := no_new_model prior old run only quiet known positive
      refine ⟨pre,x,rest ++ [e],by simp [cut,e],write,fun y mem => ?_⟩
      rcases List.mem_append.mp mem with earlier | last
      · exact tail y earlier
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨quiet,no⟩
    · exact (positive (by rw [keep,empty]; rfl)).elim
    · obtain ⟨_,c,f,n,_,call,pid,nr,file,target,result,pos,_⟩ := append
      exact ⟨h,e,[],rfl,⟨c,f,n,call,pid,nr,file,target,result,pos⟩,by simp⟩

private def weightsHandoff : ControlRegion where
  spans := [⟨0x4032a8,0x4032ad,[]⟩,⟨0x400220,0x400234,[0x4032ad]⟩]
  exits := [(0x4032ab,0x4032bb),(0x400234,0x4032b2)]

set_option maxRecDepth 100000 in
private theorem handoff_checked : weightsHandoff.Checked := by constructor <;> decide +kernel

/-- Once the final-arm store clears the model word, a still-live descriptor
can only be waiting for the weights close. The proof follows the measured
handoff until the kernel consumes the descriptor, allowing scheduler edges. -/
theorem clear_forces_weights_close (frame : Pid1FdsFrame) (bss : BssFdStepSrc)
    {h s w pre x tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ x :: tail) (ran : ∃ i, x.decision = .run i)
    (sel : Control.selected x.before) (clear : x.before.RIP.toNat = 0x40329e)
    (next : Control.selected x.after) (fall : x.after.RIP.toNat = 0x4032a8)
    (closed : ∀ y ∈ tail, ¬ ModelOpen.ModelOpenTwo y)
    (held : ModelOpen.SlotModel (pid1FdLedger h)) {ctx}
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232) : [0x4032ad] <+: callSites h := by
  let C := fun g t => ModelOpen.SlotModel (pid1FdLedger g) →
    ModelOpen.ModelTransfer t ∧ weightsHandoff.State g t
  have outside {t : KernelState} {a : Nat} (active : Control.selected t) (ip : t.RIP.toNat = a)
      (away : ∀ p : ModelOpen.TransferPoint, p.pc.toNat ≠ a) : ¬ ModelOpen.ModelTransfer t := by
    intro tr
    obtain ⟨p,hit,_,_⟩ := tr _ (here_capture active)
    exact away p ((congrArg BitVec.toNat hit).symm.trans ip)
  have start : C (pre ++ [x]) x.after := by
    intro hold
    obtain ⟨i,dx⟩ := ran
    have fd : fdReply x = none := by cases x; simp_all [fdReply]
    have was := pid1FdLedger_snoc_other fd ▸ hold
    obtain ⟨_,prior⟩ := inv_at inv cut
    obtain ⟨_,after⟩ := Cleanup.archived_edge_successor (pre := pre) (e := x) (tail := tail) (cut ▸ inv)
    have facts := src_at src cut
    have owned := ModelOpen.model_ownership frame bss prior facts
      (before_wipe prior facts sel (by rw [clear]; decide)) was
    obtain ⟨bytes,_⟩ := owned.resolve_right (outside sel clear (by intro p; cases p <;> decide))
    have transfer := (ModelOpen.model_clear bss prior facts sel (dx ▸ step_at inv cut)
      (.inr (BitVec.eq_of_toNat_eq clear)) after.endpoint.refined.machine).2 bytes
    refine ⟨transfer,fun c shown => ?_⟩
    obtain rfl := here_selected next shown
    exact ⟨⟨0x4032a8,0x4032ad,[]⟩,by decide,by change 0x4032a8 ≤ x.after.RIP.toNat; omega,
      by change x.after.RIP.toNat ≤ 0x4032ad; omega,List.nil_prefix⟩
  have endAt : C h s := by
    apply after_anchor inv cut start
    intro p y t split prev fresh
    have sp : h = (pre ++ x :: p) ++ y :: t := by simp [cut,split]
    obtain ⟨_,prior⟩ := inv_at inv sp
    obtain ⟨_,after⟩ := Cleanup.archived_edge_successor (pre := pre ++ x :: p) (e := y) (tail := t) (sp ▸ inv)
    have facts := src_at src sp
    have step := step_at inv sp
    have oldSlot := (ModelOpen.slotModel_step frame prior facts step fresh).resolve_right
      (closed y (split ▸ List.mem_append_right _ List.mem_cons_self))
    obtain ⟨transfer,region⟩ := prev oldSlot
    have current : ModelOpen.ModelTransfer y.after := by
      by_cases own : ∃ i, y.decision = .run i ∧ Control.selected y.before
      · obtain ⟨i,dx,on⟩ := own
        apply (ModelOpen.transfer_run frame prior facts transfer on (dx ▸ step) after.endpoint.refined.machine).resolve_left
        rintro ⟨store,_⟩
        obtain ⟨p,mem,onSpan⟩ := region _ (here_capture on)
        have hit := has_of_on onSpan
        change p.has y.before.RIP.toNat = true at hit
        rw [store] at hit
        exact Bool.noConfusion (((by decide : ∀ q ∈ weightsHandoff.spans, q.has 0x400ff3 = false) p mem).symm.trans hit)
      · exact ModelOpen.transfer_idle frame prior facts transfer step (fun i dx on => own ⟨i,dx,on⟩) fresh
    refine ⟨current,(ControlRegion.step handoff_checked prior facts region step).resolve_right ?_⟩
    rintro ⟨_,on,sel',exit_⟩
    change (_,_) ∈ [(_,_),(_,_)] at exit_
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at exit_
    rcases exit_ with ⟨_,ip⟩ | ⟨ip,_⟩
    · exact outside sel' ip (by intro q; cases q <;> decide) current
    · exact outside on ip (by intro q; cases q <;> decide) transfer
  obtain ⟨p,mem,lo,hi,chain⟩ := (endAt held).2 _ here
  simp only [weightsHandoff,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · change 0x4032a8 ≤ ctx.RIP.toNat at lo; omega
  · exact chain

/-- Trace the chunk counter back through the write loop, header check and
authenticated open to the record call which supplied the dispatch tag. -/
private def indexPath : Row where
  anchors := [Span.at 0x400d32, Span.at 0x400da8, Span.at 0x400e30, Span.at 0x400e89,
    Span.at 0x400eb5, Span.at 0x400fb8]
  live := [⟨0x400d39,0x400d48,[]⟩, ⟨0x400daf,0x400dbe,[]⟩, ⟨0x400e37,0x400e45,[]⟩,
    ⟨0x400e90,0x400e9d,[]⟩, ⟨0x400ebc,0x400eca,[]⟩, ⟨0x400fbf,0x400fce,[]⟩,
    ⟨0x400014,0x400020,[]⟩, ⟨0x4011a0,0x4011c0,[]⟩, ⟨0x40133a,0x4013a2,[]⟩,
    ⟨0x403111,0x40320e,[]⟩, ⟨0x4066d0,0x406714,[0x40313f]⟩,
    ⟨0x406720,0x4067ef,[0x4031bd]⟩, ⟨0x406820,0x40698e,[0x406789,0x4031bd]⟩,
    ⟨0x400160,0x400170,[0x4031e9]⟩]
  bytes := [(0x5510d8,0x5510dc)]
  byHand := [0x406704,0x406709,0x40670f]

set_option maxRecDepth 100000 in
private theorem indexPath_closed : indexPath.closed = true := by kept_closed indexPath

private theorem index_bounds {a} (q : indexPath.Q a) : 0x5510d8 ≤ a ∧ a < 0x5510dc := by
  obtain ⟨p,pm,lo,hi⟩ := q
  obtain rfl := List.mem_singleton.mp pm
  exact ⟨lo,hi⟩

private theorem file_write_only {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    {p h} (member : p ∈ indexPath.live ++ indexPath.anchors)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    (Engine.syscallNumber entry.context).toNat = 1 := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp (by decide +kernel :
    (indexPath.live ++ indexPath.anchors).all (fun span => Coverage.syscallRows.all
      (fun row => !span.has row.1 || decide (row.2 = 1))) = true) p member) _ (Pid1Entries.Phase.saved_row mi found carries)
  rw [Bool.or_eq_true] at yes
  rcases yes with off | nr
  · simp only [Bool.not_eq_true'] at off
    exact (Pid1Entries.Phase.not_has off on.1 on.2.1).elim
  · exact of_decide_eq_true nr

private theorem open_misses_index {h w im e ret p}
    (inv : Invariant installed h e.before w) (parts : Parts h e.before)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (call : CryptoCall im e ret) (pm : p ∈ indexPath.live)
    (atCall : onSpan h (ThreadContext.capture e.before) p) {a} (q : indexPath.Q a) :
    ¬ CryptoBridge.inRange (im.output e.after) a := by
  obtain ⟨s,d,u,es⟩ := e
  have listed := call.call
  have hit := has_of_on atCall
  have table := List.all_eq_true.mp (List.all_eq_true.mp (by decide +kernel :
    indexPath.live.all (fun sp => ReleasePC.cryptoCalls.all
      (fun row => !sp.has row.1 || decide (row.1 = 0x401398 ∧ row.2.1 = 0x30001240))) = true) _ pm) _ listed
  rw [show p.has s.RIP.toNat = true from hit] at table
  obtain ⟨pc,target⟩ : s.RIP.toNat = 0x401398 ∧ u.RIP.toNat = 0x30001240 := by simpa using table
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  change Sub.Pid1Stack.ClaimsJCopy.imageOf u.RIP.toNat = some im at img
  rw [target] at img
  obtain rfl : im = .aesGcm := (Option.some.inj img).symm
  obtain ⟨i,decision,ordinary⟩ := call.run
  change d = .run i at decision
  subst d
  have nil : es = [] := call.events
  subst es
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have on := Sub.Kept.cryptoCall_selected call
  change Control.selected s at on
  have transfers : PriorTransfers h := priorTransfers_of_machines inv (fun x mem => by
    obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
    exact (past cut).machine)
  let archive : KfSigkill.CryptoParts h s := ⟨parts,past,transfers⟩
  have rbx : KfSigkill.CryptoRegs.RbxAnchorsFor KfSigkill.CryptoParts :=
    fun prior facts active ip => KfSigkill.SessionRbxParts.rbx_at prior facts.current facts.past active ip
  obtain ⟨ptr,len⟩ := KfSigkill.CryptoRegs.regs_401398 rbx inv archive on (BitVec.eq_of_toNat_eq pc)
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have ptr' := (push.registers .r8 (by decide)).trans ptr
  have len' : reg u .r9 ≤ 0x100010 := by rw [push.registers .r9 (by decide)]; exact len
  have bounds := index_bounds q
  change ¬ CryptoBridge.inRange (CryptoImage.aesGcm.output u) a
  simp only [CryptoImage.output, target, Nat.reduceEqDiff, ite_false, CryptoBridge.inRange]
  change (u.regValue .r8).toNat = 0x4510c0 at ptr'
  change (u.regValue .r9).toNat ≤ 0x100010 at len'
  rcases bounds with ⟨lo,hi⟩
  omega

private theorem index_history
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    indexPath.Holds h s := by
  refine Row.holds_srcP indexPath indexPath_closed ?_ ?_ (by simp [indexPath]) inv src
  · intro pc mem g t v i u es prior parts _ sel ip site run a q
    have set : LibStores.repTableOK pc 0x402bfc = true :=
      (by decide +kernel : ∀ n ∈ indexPath.byHand, LibStores.repTableOK n 0x402bfc = true) pc mem
    have bounds := index_bounds q
    rcases LibStores.table_split set prior parts sel ip run with keep | top
    · exact keep a (.inr (by omega))
    · obtain ⟨span,pm,on⟩ := site
      have contains : span.has pc = true := ip ▸ has_of_on on
      have start := (by decide +kernel : ∀ sp ∈ indexPath.live, ∀ n ∈ indexPath.byHand,
        sp.has n = true → sp.chain = [0x40313f]) span pm pc mem contains
      have chain := start ▸ on.2.2
      obtain ⟨rest,eq⟩ := LibStores.chain_of_top top
      rw [← eq] at chain
      have ne := (List.cons_prefix_cons.mp chain).1
      contradiction
  · intro p pm
    have mem := List.mem_append_left indexPath.anchors pm
    have number {t : KernelState} {task entry g} (mi : MachineInv t)
        (found : t.external.task? pid1 = some task) (kind : Coverage.Carries task.phase entry)
        (on : onSpan g (Pid1Prov.savedIssueContext entry) p) :
        Extra.CallWriteBounds indexPath.Q t entry := by
      have nr := file_write_only mi found kind mem on
      simp [Extra.CallWriteBounds,AvoidRel.SyscallWriteDisjoint,nr]
    exact {
      pending := fun _ parts _ call on => by
        obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
        exact number parts.machine found (.inl phase) on
      blocked := fun _ parts _ _ _ _ found phase on =>
        parts.stop.pid1_blocked_write_disjoint found phase (number parts.machine found (.inr (.inl ⟨_,phase⟩)) on)
      crypto := fun prior parts past call on _ q => open_misses_index prior parts past call pm on q }

private abbrev recordMarkers : List Nat := [0x400d32,0x400da8,0x400e30,0x400e89,0x400eb5,0x400fb8]

/-- The index at the post-write load is unchanged since the observed record
marker. Only PID 1's scalar write can occur between that marker and the load. -/
theorem counter_record_path_at_load {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x40320e ∨ s.RIP = 0x403115) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ Control.selected e.before ∧
      e.before.RIP.toNat ∈ recordMarkers ∧
      (∀ k < 4, Control.gateByte s (0x5510d8+k) = Control.gateByte e.before (0x5510d8+k)) ∧
      (∀ x ∈ e :: tail, ∀ c, x.call = some c → c.tid = pid1 → c.nr = 1) ∧
      ∀ x ∈ e :: tail, Control.selected x.before → x.before.RIP.toNat ≠ 0x4012ad := by
  have on : ∃ p ∈ indexPath.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x403111,0x40320e,[]⟩,by decide,by change 0x403111 ≤ s.RIP.toNat; rcases pc with h | h <;> rw [h] <;> decide,
      by change s.RIP.toNat ≤ 0x40320e; rcases pc with h | h <;> rw [h] <;> decide,List.nil_prefix⟩
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,sel,anch,_,bytes,stay,_⟩ :=
    index_history inv src _ (here_capture active) on
  rcases anch with ⟨_,sp,mem,pos⟩ | ⟨_,bad,_⟩
  · have listed : e.before.RIP.toNat ∈ recordMarkers := by
      have tag := has_of_on pos
      change sp.has e.before.RIP.toNat = true at tag
      have exactPc := (by decide +kernel : ∀ p ∈ indexPath.anchors, p.lo ∈ recordMarkers ∧ p.lo = p.hi) sp mem
      have ip : e.before.RIP.toNat = sp.lo := Nat.le_antisymm (exactPc.2.symm ▸ pos.2.1) pos.1
      exact ip ▸ exactPc.1
    refine ⟨pre,e,tail,cut,sel,listed,?_,?_,?_⟩
    · intro k bound
      have after := bytes (0x5510d8+k) ⟨_,List.mem_singleton_self _,
        show 0x5510d8 ≤ 0x5510d8+k by omega,show 0x5510d8+k < 0x5510dc by omega⟩
      apply after.trans
      have run := Pid1Entries.Phase.anchor_step inv cut dec
      simp only [recordMarkers,List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with n | n | n | n | n | n
      all_goals first
        | exact (WriteCensus.W400980P1.write400d32 prior sel (BitVec.eq_of_toNat_eq n) run).1 _ (fun no => no)
        | exact (WriteCensus.W400980P1.write400da8 prior sel (BitVec.eq_of_toNat_eq n) run).1 _ (fun no => no)
        | exact (WriteCensus.W400980P1.write400e30 prior sel (BitVec.eq_of_toNat_eq n) run).1 _ (fun no => no)
        | exact (WriteCensus.W400980P1.write400e89 prior sel (BitVec.eq_of_toNat_eq n) run).1 _ (fun no => no)
        | exact (WriteCensus.W400980P1.write400eb5 prior sel (BitVec.eq_of_toNat_eq n) run).1 _ (fun no => no)
        | exact (WriteCensus.W400980P2.write400fb8 prior sel (BitVec.eq_of_toNat_eq n) run).1 _ (fun no => no)
    · intro x mem c call pid
      rcases List.mem_cons.mp mem with eq | later
      · subst x
        cases e; simp_all [Edge.call]
      · obtain ⟨p,t,split⟩ := List.append_of_mem later
        have full : h = (pre ++ e :: p) ++ x :: t := by simp [cut,split]
        have mi := (src_at src full).machine
        obtain ⟨task,entry,pc,found,carries,_,row,here,point⟩ := Sub.SealSite.call_site_of_machine mi call pid
        have reached := (by decide +kernel : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true)
          (pc.toNat,c.nr) row
        obtain ⟨sp,mem,pos⟩ := stay p x t split _ here (by rw [point]; exact reached)
        have has := has_of_on pos
        rw [point] at has
        have all := List.all_eq_true.mp (List.all_eq_true.mp (by decide +kernel :
          (indexPath.live ++ indexPath.anchors).all (fun span => Coverage.syscallRows.all
            (fun r => !span.has r.1 || decide (r.2 = 1))) = true) sp mem) _ row
        simpa only [has,Bool.not_true,Bool.false_or,decide_eq_true_eq] using all
    · intro x mem visible ip
      rcases List.mem_cons.mp mem with eq | later
      · subst x
        rw [ip] at listed
        exact absurd listed (by decide)
      · obtain ⟨p,t,split⟩ := List.append_of_mem later
        have rip : (ThreadContext.capture x.before).RIP.toNat = 0x4012ad := ip
        obtain ⟨sp,member,pos⟩ := stay p x t split _ (here_capture visible)
          (by rw [rip]; decide +kernel)
        exact not_on_of_all (L := indexPath.live ++ indexPath.anchors) (pc := 0x4012ad)
          (by decide +kernel) rip ⟨sp,member,pos⟩
  · cases bad

set_option quotPrecheck false

local notation "AdvanceSession" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

open Contracts.Reply

/-- Without any received wire bytes, a short buffer remains short until the session
ends, and an input cannot introduce a new writing class. -/
private def WritingOrigin (origin : Cls) (s : Session) : Prop :=
  cls s.phase = .done ∨ (s.pending.size < 8 ∧
    ∀ kw keys j, cls s.phase = .writing kw keys j → origin = .writing kw keys j)

private theorem no_wire_step {origin s i} (old : WritingOrigin origin s)
    (empty : (wireOf i).size = 0) : WritingOrigin origin (Spec.Gate.step s i) := by
  rcases old with done_ | ⟨short,from_⟩
  · exact .inl (session_done_step done_)
  let a := AdvanceSession s i
  have move : ClsStep (cls s.phase) (cls a.phase) := advance_cls s i
  rcases (advance_ok s i).1 with buf | done_
  · have small : a.pending.size < 8 := by
      change (AdvanceSession s i).pending.size < 8
      rw [buf,ByteArray.size_append,empty,Nat.add_zero]
      exact short
    have eq : Spec.Gate.step s i = a := Receive.drain_short _ small
    rw [eq]
    refine .inr ⟨small,?_⟩
    intro kw keys j writing
    rw [writing] at move
    have back {c : Cls} (m : ClsStep c (.writing kw keys j)) : c = .writing kw keys j := by
      cases m; rfl
    exact from_ _ _ _ (back move)
  · left
    rcases step_cases s i with eq | eq | ⟨f,r,reads,eq⟩
    · rw [eq]; exact done_
    · rw [eq]; rfl
    · rw [not_reading_done done_] at reads; contradiction

private theorem no_wire_inputs {origin s} (xs : List Input) (old : WritingOrigin origin s)
    (empty : (wiresOf xs).size = 0) : WritingOrigin origin (xs.foldl Spec.Gate.step s) := by
  induction xs generalizing s with
  | nil => exact old
  | cons x rest ih =>
    simp only [wiresOf,ByteArray.size_append] at empty
    exact ih (no_wire_step old (by omega)) (by omega)

/-- On a suffix where PID 1 issues only scalar writes, any writing class seen at
the end was present at the start if the initial parser buffer was short. -/
theorem writing_class_of_write_suffix {pre : List Edge} (tail : List Edge)
    (short : (monAt installed pre).session.pending.size < 8)
    (only : ∀ e ∈ tail, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 1)
    {kw keys j} (writing : (monAt installed (pre ++ tail)).session.phase = .writing kw keys j) :
    cls (monAt installed pre).session.phase = .writing kw keys j := by
  let origin := cls (monAt installed pre).session.phase
  have carry {h} (rest : List Edge) (old : WritingOrigin origin (monAt installed h).session)
      (calls : ∀ e ∈ rest, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 1) :
      WritingOrigin origin (monAt installed (h ++ rest)).session := by
    induction rest generalizing h with
    | nil => simpa using old
    | cons e tail ih =>
      have rx := rxc_empty_of (e := e) (by
        intro c found pid nr
        have one := calls e (by simp) c found pid
        omega)
      obtain ⟨xs,session,_,wire,_,_⟩ := observe_shape (monAt installed h) e
      have eq : (monAt installed (h ++ [e])).session = xs.foldl Spec.Gate.step (monAt installed h).session :=
        (Contracts.Reply.monAt_snoc h e).1.trans session
      have next : WritingOrigin origin (monAt installed (h ++ [e])).session := by
        rw [eq]
        apply no_wire_inputs xs old
        rw [wire,rx]; rfl
      simpa only [List.append_assoc,List.singleton_append] using
        ih next (fun z mz => calls z (List.mem_cons_of_mem _ mz))
  have out := carry tail (.inr ⟨short,fun _ _ _ h => h⟩) only
  rcases out with ended | ⟨_,back⟩
  · rw [writing] at ended; cases ended
  · exact back _ _ _ (writing ▸ rfl)

/-- The authenticated marker and the measured byte frame identify the end-of-loop
counter with the monitor index. -/
theorem final_index_from_weights_marker {h s w pre e tail kw keys j}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: tail) (sel : Control.selected s) (atMarker : Control.selected e.before)
    (marker : e.before.RIP = 0x400da8)
    (same : ∀ k < 4, Control.gateByte s (0x5510d8+k) = Control.gateByte e.before (0x5510d8+k))
    (only : ∀ x ∈ e :: tail, ∀ c, x.call = some c → c.tid = pid1 → c.nr = 1)
    (writing : (monAt installed h).session.phase = .writing kw keys j) :
    bytesAt s 0x5510d8 (littleBytes 4 j) ∧ memLoad s.external 0x5510d8 32 = BitVec.ofNat 32 j := by
  obtain ⟨_,prior⟩ := inv_at inv cut
  obtain ⟨kw0,keys0,n,chunk,_,bounded,_,_,_,_,bytes,_,_,short,out⟩ :=
    weights_marker_outcome prior (src_at src cut) atMarker marker
  have start := writing_class_of_write_suffix (e :: tail) short only (cut ▸ writing)
  rcases out with ⟨p,_,phase,_⟩ | ⟨_,phase⟩
  · rw [phase] at start
    change Cls.writing kw0 keys0 n = .writing kw keys j at start
    cases start
    obtain ⟨task,found⟩ : ∃ t, s.external.task? pid1 = some t := by
      cases found : s.external.task? pid1 with
      | some t => exact ⟨t,rfl⟩
      | none => have user := sel.2; simp [found] at user
    have carried := Receive.bytesAt_of_gateByte inv.endpoint.refined.machine found bytes
      (fun k lt => same k (by simpa only [Receive.littleBytes4_size] using lt))
    exact ⟨carried,Receive.weights_index_memLoad inv.endpoint.refined.machine sel bounded carried⟩
  · rw [phase] at start; cases start

theorem writes_keep_ledger {pre : List Edge} (rest : List Edge)
    (only : ∀ x ∈ rest, ∀ c, x.call = some c → c.tid = pid1 → c.nr = 1) :
    pid1FdLedger (pre ++ rest) = pid1FdLedger pre := by
  induction rest generalizing pre with
  | nil => simp
  | cons e rest ih =>
    have none_ : fdReply e = none := by
      obtain ⟨s,d,u,es⟩ := e
      cases d with
      | reply a =>
        simp only [fdReply]
        split <;> try rfl
        rename_i cur
        cases pending : s.external.pendingSyscall? pid1 with
        | none => rfl
        | some call =>
          have actual : ∃ c, (Edge.mk s (.reply a) u es).call = some c ∧ c.tid = pid1 ∧
              c.nr = (Engine.syscallNumber call.entry.context).toNat := by simp [Edge.call,cur,pending]
          obtain ⟨c,found,pid,nr⟩ := actual
          have one := nr.symm.trans (only _ (by simp) c found pid)
          simp [one]
      | _ => rfl
    rw [show pre ++ e :: rest = (pre ++ [e]) ++ rest by simp,
      ih (fun x mem => only x (List.mem_cons_of_mem _ mem)),pid1FdLedger_snoc_other none_]

theorem slot_of_descriptor (frame : Pid1FdsFrame) {h s w fdNum f}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (fd : descriptorFile? s pid1 fdNum = some f) (target : f.target = .file 7) :
    ModelOpen.SlotModel (pid1FdLedger h) := by
  have two := Pid1Entries.ModelFile.slot_of_model src.machine.fds.1 fd target
  rw [two] at fd
  have agrees := agreesAt frame inv src
  have table := fd
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at table
  obtain ⟨_,task,_,tbl,_⟩ := table
  obtain ⟨g,held⟩ := agrees.ledger_of_held task tbl fd
  obtain ⟨_,found,_,kept⟩ := agrees.held 2 g held
  cases Option.some.inj (found.symm.trans fd)
  have tg : g.target = .file 7 := by
    rw [target] at kept
    rcases kept with eq | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩
    · exact eq.symm
    all_goals cases bad
  exact ⟨g,held,tg⟩

local notation "LastState" => privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
  ProvableZdr.Gate.Proof.Receive.AfterWriteLastState
local notation "ChunkParameters" => privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
  ProvableZdr.Gate.Proof.Receive.WeightsParams
local notation "chunkIndex" => privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
  ProvableZdr.Gate.Proof.Receive.WeightsParams.j

open Lean Parser.Tactic in
local macro "unfold_last_state" loc:location : tactic =>
  `(tactic| unfold $(mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Receive.WeightsControl
    `ProvableZdr.Gate.Proof.Receive.AfterWriteLastState)) $loc:location)

/-- The physical marker on this particular write-only suffix is the WEIGHTS
record. The read markers have different monitor classes, the launch marker is
post-launch, and READY must visit a PC outside the measured suffix. -/
theorem writing_counter_origin_at_load {h s w kw keys j} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = 0x40320e ∨ s.RIP = 0x403115)
    (writing : (monAt installed h).session.phase = .writing kw keys j) :
    ∃ pre e tail, h = pre ++ e :: tail ∧ Control.selected e.before ∧ e.before.RIP = 0x400da8 ∧
      (∀ k < 4, Control.gateByte s (0x5510d8+k) = Control.gateByte e.before (0x5510d8+k)) ∧
      ∀ x ∈ e :: tail, ∀ c, x.call = some c → c.tid = pid1 → c.nr = 1 := by
  obtain ⟨pre,e,tail,cut,on,marker,bytes,only,avoids⟩ := counter_record_path_at_load inv src sel pc
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have endpoint : (monAt installed (pre ++ e :: tail)).session.phase = .writing kw keys j := cut ▸ writing
  have choice : e.before.RIP = 0x400da8 := by
    by_cases m : e.before.RIP.toNat ∈ [0x400d32,0x400e89,0x400fb8]
    · obtain ⟨short,wrong⟩ := nonweights_read_marker prior old on m
      exact (wrong _ _ _ (writing_class_of_write_suffix _ short only endpoint)).elim
    by_cases endReq : e.before.RIP.toNat = 0x400eb5
    · have late := Files.post_launch_append installed pre (e :: tail) (launch_marker_post prior old on endReq)
      rw [endpoint] at late; exact late.elim
    by_cases sendReady : e.before.RIP.toNat = 0x400e30
    · obtain ⟨x,mem,active,ip⟩ := ready_marker_crossing_at_load inv src cut on sendReady sel pc
      exact (avoids x mem active ip).elim
    apply BitVec.eq_of_toNat_eq
    simp only [recordMarkers,List.mem_cons,List.not_mem_nil,or_false] at marker m
    change e.before.RIP.toNat = 0x400da8
    rcases marker with eq | eq | eq | eq | eq | eq <;> simp_all
  exact ⟨pre,e,tail,cut,on,choice,bytes,only⟩

/-- The index operand of a reached writing session, using only that source's archive. -/
theorem weights_index_at_counter_load {h s w kw keys j} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = 0x40320e ∨ s.RIP = 0x403115)
    (writing : (monAt installed h).session.phase = .writing kw keys j) :
    bytesAt s 0x5510d8 (littleBytes 4 j) ∧ memLoad s.external 0x5510d8 32 = BitVec.ofNat 32 j := by
  obtain ⟨pre,e,tail,cut,on,marker,bytes,only⟩ := writing_counter_origin_at_load inv src sel pc writing
  exact final_index_from_weights_marker inv src cut sel on marker bytes only writing

private def closePath : Row where
  anchors := indexPath.anchors
  live := ⟨0x403214,0x4032ad,[]⟩ :: ⟨0x400220,0x400232,[0x4032ad]⟩ :: indexPath.live

set_option maxRecDepth 100000 in
private theorem closePath_closed : closePath.closed = true := by kept_closed closePath

private abbrev cleanupMarkers : List Nat := [ReleasePC.cleanup,ReleasePC.overflowCleanup,ReleasePC.launchReturn]

private theorem not_cleanup_of_row {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232)
    (caller : [0x4032ad] <+: callSites h) (kernel : ¬Control.selected s) : siteAt h s ≠ .cleanup := by
  have on : ∃ p ∈ closePath.live, onSpan h ctx p :=
    ⟨⟨0x400220,0x400232,[0x4032ad]⟩,by decide,by rw [pc]; decide,by rw [pc]; decide,caller⟩
  obtain ⟨pre,e,_,tail,_,cut,_,_,active,anch,_,_,stay,_⟩ :=
    Row.holds_regs_src closePath closePath_closed (by simp [closePath]) rfl (by simp [closePath]) inv src _ here on
  rcases anch with ⟨_,sp,mem,pos⟩ | ⟨_,bad,_⟩
  · have tag := (by decide +kernel : ∀ sp ∈ closePath.anchors, sp.lo ∈ recordMarkers ∧ sp.lo = sp.hi) sp mem
    have ip : e.before.RIP.toNat = sp.lo := Nat.le_antisymm (tag.2.symm ▸ pos.2.1) pos.1
    have resets (z : Site) : (enterSite e.before).getD z ≠ .cleanup := by
      have listed : e.before.RIP.toNat ∈ recordMarkers := ip ▸ tag.1
      unfold enterSite
      rw [active.1,active.2]
      simp only [bne, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
      simp only [recordMarkers,List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with eq | eq | eq | eq | eq | eq
      all_goals rw [eq]
      all_goals first | (intro contra; contradiction) | (change (if (e.before.regValue .r12 == 6) then Site.finish else Site.request) ≠ .cleanup; split <;> decide)
    have absent (x : Edge) (mem : x ∈ tail) : enterSite x.before ≠ some .cleanup := by
      intro hit
      have marker := (privconst% ProvableZdr.Gate.Contracts.Cleanup.SiteOrigin ProvableZdr.Gate.Proof.Cleanup.of_marker) hit
      have kind : x.before.RIP.toNat ∈ cleanupMarkers := by
        rcases marker.2 with q | q | ⟨q,_⟩ <;> simp [cleanupMarkers,q]
      obtain ⟨l,r,sp⟩ := List.append_of_mem mem
      have reached : ∀ n ∈ cleanupMarkers, ReleasePC.reached n = true := by decide +kernel
      obtain ⟨p,member,pos⟩ := stay l x r sp _ (here_capture marker.1) (reached _ kind)
      have exclude := (by decide +kernel : ∀ n ∈ cleanupMarkers, ∀ p ∈ closePath.live ++ closePath.anchors,
        p.has n = false) _ kind p member
      exact Bool.noConfusion (exclude.symm.trans (has_of_on pos))
    have fold (rest : List Edge) (z : Site) (ne : z ≠ .cleanup)
        (none_ : ∀ x ∈ rest, enterSite x.before ≠ some .cleanup) :
        rest.foldl (fun site e => (enterSite e.before).getD site) z ≠ .cleanup := by
      induction rest generalizing z with
      | nil => exact ne
      | cons x tail ih =>
        apply ih _ _ (fun y mem => none_ y (List.mem_cons_of_mem _ mem))
        change (enterSite x.before).getD z ≠ .cleanup
        cases val : enterSite x.before with
        | none => exact ne
        | some tag => exact fun eq => none_ _ List.mem_cons_self (eq ▸ val)
    have end_ : enterSite s = none := by
      have inactive : (s.external.current != some pid1 || !(s.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
        by_cases cur : s.external.current = some pid1
        · have no : (s.external.task? pid1).any (fun t => t.phase.isUser) = false := by
            cases a : (s.external.task? pid1).any (fun t => t.phase.isUser) with
            | false => rfl
            | true => exact (kernel ⟨cur,a⟩).elim
          simp [cur,no]
        · simp [cur]
      simp [enterSite,inactive]
    simpa only [siteAt,end_,Option.getD_none,cut,List.foldl_append,List.foldl_cons] using
      fold tail _ (resets (pre.foldl (fun site e => (enterSite e.before).getD site) .boot)) absent
  · cases bad

/-- At an alleged cleanup close the final-arm descriptor clear is impossible.
The remaining branch must follow a positive inode-7 write, with no further
completed write or model open between that write and this close. -/
private theorem cleanup_write_exit
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w u es c answers f kw keys j}
    (inv : Invariant installed h s w) (site : gateSite h s (.reply answers) = .cleanup)
    (issued : IssuedCall h ⟨s,.reply answers,u,es⟩ c) (nr : c.nr = 3)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (last : j + 1 = chunkCount) (full : (monAt installed h).fileBytes = chunkSize j) :
    ∃ pre e between x tail, h = pre ++ e :: (between ++ x :: tail) ∧ ModelWrite e ∧
      (∀ y ∈ between ++ x :: tail, Files.QuietWriter y ∧ ¬ ModelOpen.ModelOpenTwo y) ∧
      (∃ i, x.decision = .run i) ∧ Control.selected x.before ∧ Control.selected x.after ∧
      (x.before.RIP.toNat,x.after.RIP.toNat) ∈
        [(0x4031f7,0x4057dd),(0x403200,0x4057dd),(0x403221,0x402bd8)] := by
  have src := sources inv
  have frame : Pid1FdsFrame := fun prior mi => KernelFrame.pid1Fds_frame_at prior mi
    (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior (sources prior).prefixMachine)
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have seen := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl issued.observed
  rw [issued.parent] at seen
  obtain ⟨ref,_,number,_⟩ := seen
  have closeNr : Engine.syscallNumber ref.entry.context = 3 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  obtain ⟨_,_,_,_,_,_,_,_,_,len⟩ := Files.stored_writing (Pid1Entries.ModelFile.tracked_size inv src).1 phase
  have nonempty : (Files.stored (monAt installed h)).length ≠ 0 := by
    rw [len,full]; have positive : 0 < chunkSize j := by simp [chunkSize,last]
    omega
  obtain ⟨pre,e,rest,cut,model,quiet⟩ := last_accounted_write sources inv (by rw [phase]; trivial) nonempty
  obtain ⟨x,member,ran,on,next,edge⟩ := exit_of_model_write inv src cut model ref closeNr
  obtain ⟨between,tail,split⟩ := List.append_of_mem member
  subst rest
  refine ⟨pre,e,between,x,tail,cut,model,quiet,ran,on,next,?_⟩
  change (_,_) ∈ [(_,_),(_,_),(_,_),(_,_)] at edge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at edge ⊢
  rcases edge with err | oversize | nonfinal | clear
  · exact .inl err
  · exact .inr (.inl oversize)
  · exact .inr (.inr nonfinal)
  · have lookup : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := by
      change descriptorFile? s c.tid _ = some f at file
      simpa only [issued.parent] using file
    have ip := close_pc src ref closeNr
    have here := here_pending ref
    have chain := clear_forces_weights_close frame bss inv src (pre := pre ++ e :: between)
      (by simp [cut]) ran on (Prod.mk.inj clear).1 next (Prod.mk.inj clear).2
      (fun y mem => (quiet y (List.mem_append_right _ (List.mem_cons_of_mem _ mem))).2)
      (slot_of_descriptor frame inv src lookup target) here ip
    have inactive : ¬Control.selected s := by
      rintro ⟨_,user⟩
      have found : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
      rw [found] at user
      change ref.task.phase.isUser = true at user
      rw [Cleanup.phase_of_pending ref] at user
      cases user
    exact (not_cleanup_of_row inv src here ip chain inactive (gateSite_parent_of_ne_launch site (by decide))).elim

section WritingPhase
open Contracts.Attempt
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "AdvSession" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "DispatchRecord" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "ReadingPhase" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

private def SendDestination : Phase → Prop
  | .attest | .load .. | .weights .. | .ready .. | .paused => True
  | _ => False

private def GoodDestination : Phase → Prop
  | .sending _ dst => SendDestination dst
  | _ => True

private theorem dispatch_destination {s : Session} (f : Frame) (reading : ReadingPhase s.phase = true) :
    GoodDestination (DispatchRecord s f).phase := by
  cases hp : s.phase with
  | attest => rw [dispatch_attest hp]; split <;> trivial
  | load sk => rw [dispatch_load hp]; repeat' first | exact True.intro | split
  | weights kw keys j => rw [dispatch_weights hp]; repeat' first | exact True.intro | split
  | ready keys i => rw [dispatch_ready hp]; repeat' first | exact True.intro | split
  | _ => rw [hp] at reading; contradiction

private theorem advance_destination (s : Session) (i : Input) (old : GoodDestination s.phase) :
    GoodDestination (AdvSession s i).phase := by
  by_cases sent : ∃ frame dst, s.phase = .sending frame dst
  · obtain ⟨f,d,hp⟩ := sent
    rcases adv_sending_cases (input := i) hp with same | next | done_
    · exact same ▸ old
    · rw [next]; rw [hp] at old
      cases d <;> first | trivial | exact old.elim
    · rw [done_]; trivial
  rw [advance_def]
  split
  all_goals try exact old
  all_goals try exact True.intro
  all_goals try (exfalso; exact sent ⟨_,_,by assumption⟩)
  all_goals simp only [emit_def,pause_def,sendFrame_def,rejectLoad_eqn,sealBeforeSleep_def,noChild_def]
  all_goals (repeat' first | exact old | exact True.intro | split)

private theorem observed_destination (h : List Edge) : GoodDestination (monAt installed h).session.phase := by
  have one (s : Session) (i : Input) (old : GoodDestination s.phase) :
      GoodDestination (Spec.Gate.step s i).phase := by
    rcases step_cases s i with same | done_ | ⟨f,rest,rd,eq⟩
    · rw [same]; exact advance_destination _ _ old
    · rw [done_]; trivial
    · rw [eq]; exact dispatch_destination _ rd
  have more (xs : List Input) (s : Session) (old : GoodDestination s.phase) :
      GoodDestination (xs.foldl Spec.Gate.step s).phase := by
    induction xs generalizing s with
    | nil => exact old
    | cons i xs ih => exact ih _ (one _ _ old)
  generalize len : h.length = n
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih =>
    rcases Sub.Kept.nil_or_snoc h with rfl | ⟨pre,e,rfl⟩
    · trivial
    obtain ⟨xs,session,_⟩ := observe_shape (monAt installed pre) e
    rw [(monAt_snoc pre e).1,session]
    exact more _ _ (ih pre.length (by simp at len; omega) pre rfl)

private theorem actual_writing {h : List Edge} {kw keys j}
    (phase : cls (monAt installed h).session.phase = .writing kw keys j) :
    (monAt installed h).session.phase = .writing kw keys j := by
  have ok := observed_destination h
  cases hp : (monAt installed h).session.phase <;> rw [hp] at phase
  all_goals first | contradiction | (injection phase; congr) | skip
  case sending f dst =>
    rw [hp] at ok
    cases dst <;> first | contradiction | exact ok.elim

end WritingPhase

/-- On a quiet suffix ending with accounted, nonempty contents, the contents
and their tracked phase extend back to its source. -/
private theorem quiet_account {h s w pre suffix}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ suffix)
    (quiet : ∀ e ∈ suffix, Files.QuietWriter e)
    (tracked : Files.Tracked (cls (monAt installed h).session.phase))
    (pos : (Files.stored (monAt installed h)).length ≠ 0) :
    Files.Tracked (cls (monAt installed pre).session.phase) ∧
      Files.stored (monAt installed pre) = Files.stored (monAt installed h) := by
  generalize len : suffix.length = n
  induction n using Nat.strongRecOn generalizing h s w suffix with
  | ind n ih =>
    rcases nil_or_snoc suffix with rfl | ⟨xs,e,rfl⟩
    · simp only [List.append_nil] at cut
      subst h
      exact ⟨tracked,rfl⟩
    have sp : h = (pre ++ xs) ++ e :: [] := by simp [cut]
    obtain ⟨_,old⟩ := inv_at inv sp
    have facts := src_at src sp
    let a := monAt installed (pre ++ xs)
    have after : monAt installed h = {observe installed a e with pos := a.pos+1} := by
      rw [sp]; simp [a,monAt,monitor,List.foldl_append]
    have keep : Files.stored (monAt installed h) = Files.stored (observe installed a e) := by rw [after]; rfl
    have valid := inv.endpoint.monitor
    rw [after] at valid tracked
    have acct := (Pid1Entries.ModelFile.tracked_size old facts).1
    rcases (Pid1Entries.ModelAccounting.observe_stored acct valid).2 tracked with same | ⟨_,empty⟩ | grown
    · obtain ⟨was,bytes,_⟩ := same
      have eq := keep.trans bytes
      obtain ⟨tr,st⟩ := ih xs.length (by simp at len; omega) old facts rfl
        (fun x mem => quiet x (List.mem_append_left _ mem)) was (fun z => pos (eq ▸ z)) rfl
      exact ⟨tr,st.trans eq.symm⟩
    · exact (pos (by rw [keep,empty]; rfl)).elim
    · obtain ⟨_,c,f,v,_,call,pid,nr,fd,target,result,positive,_⟩ := grown
      rcases ((quiet e (by simp) c call pid).2 nr f fd target) with no | interrupted
      · rw [result] at no; cases no
      · have eq := Option.some.inj (result.symm.trans interrupted)
        omega

private theorem loaded_post {p : Phase} (loaded : Files.Stage.of (cls p) = .loaded) :
    Files.PostLaunch p := by
  induction p <;> first | exact True.intro | contradiction | skip
  case sending f dst ih => exact ih loaded

private theorem writing_stage_at_cut {h s w pre x tail kw keys j}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ x :: tail)
    (quiet : ∀ e ∈ x :: tail, Files.QuietWriter e)
    (writing : (monAt installed h).session.phase = .writing kw keys j)
    (last : j + 1 = chunkCount) (full : (monAt installed h).fileBytes = chunkSize j) :
    ∃ kw' keys', cls (monAt installed pre).session.phase = .writing kw' keys' j := by
  obtain rfl : j = 6828 := by unfold chunkCount at last; omega
  obtain ⟨_,_,_,_,_,_,_,_,_,endLen⟩ := Files.stored_writing (Pid1Entries.ModelFile.tracked_size inv src).1 writing
  have size : (Files.stored (monAt installed h)).length = 6828*1048576 + 672000 := by rw [endLen,full]; rfl
  obtain ⟨tr,eq⟩ := quiet_account inv src cut quiet (by rw [writing]; trivial) (by rw [size]; decide)
  obtain ⟨_,prior⟩ := inv_at inv cut
  have acct := (Pid1Entries.ModelFile.tracked_size prior (src_at src cut)).1
  have len := (congrArg List.length eq).trans size
  rcases (Files.tracked_iff _).mp tr with ⟨k,weights⟩ | ⟨k,wr⟩ | loaded
  · obtain ⟨multiple,_,_⟩ := acct.weights k weights
    rw [Files.stored_eq,show Files.stage (monAt installed pre).session = .weights k from weights] at len
    change ((Files.writtenChunks _).flatMap (·.toList)).length = _ at len
    change _ = k * 1048576 at multiple
    omega
  · obtain ⟨xs,b,split,multiple,sz,le,_⟩ := acct.writing k wr
    rw [Files.stored_eq,show Files.stage (monAt installed pre).session = .writing k from wr,split] at len
    simp [Files.storedOf,List.length_take,Files.bytes_length] at len
    change _ = k * 1048576 at multiple
    have maxSize : chunkSize k ≤ 1048576 := by unfold chunkSize; split <;> decide
    simp [Files.bytes_length] at multiple
    rw [multiple,Nat.min_eq_left le] at len
    have kj : k = 6828 := by omega
    subst k
    cases cl : cls (monAt installed pre).session.phase <;> rw [cl] at wr
    all_goals first | contradiction | (injection wr; subst_vars; exact ⟨_,_,rfl⟩)
  · have later := Files.post_launch_append installed pre (x :: tail) (loaded_post loaded)
    rw [← cut,writing] at later
    exact later.elim

/-- The nonfinal branch cannot leave the write loop after the last positive
model write in an active final chunk. This leaves the two write-error guards. -/
theorem cleanup_write_error
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w u es c answers f kw keys j}
    (inv : Invariant installed h s w) (site : gateSite h s (.reply answers) = .cleanup)
    (issued : IssuedCall h ⟨s,.reply answers,u,es⟩ c) (nr : c.nr = 3)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (last : j + 1 = chunkCount) (full : (monAt installed h).fileBytes = chunkSize j) :
    ∃ pre e between x tail, h = pre ++ e :: (between ++ x :: tail) ∧ ModelWrite e ∧
      (∀ y ∈ between ++ x :: tail, Files.QuietWriter y ∧ ¬ ModelOpen.ModelOpenTwo y) ∧
      (∃ i, x.decision = .run i) ∧ Control.selected x.before ∧ Control.selected x.after ∧
      (x.before.RIP.toNat = 0x4031f7 ∨ x.before.RIP.toNat = 0x403200) ∧ x.after.RIP.toNat = 0x4057dd := by
  obtain ⟨pre,e,between,x,tail,cut,model,quiet,ran,on,next,alts⟩ :=
    cleanup_write_exit sources inv site issued nr file target phase last full
  refine ⟨pre,e,between,x,tail,cut,model,quiet,ran,on,next,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at alts
  rcases alts with ⟨ip,dst⟩ | ⟨ip,dst⟩ | ⟨ip,dst⟩
  · exact ⟨.inl ip,dst⟩
  · exact ⟨.inr ip,dst⟩
  · have cut' : h = (pre ++ e :: between) ++ x :: tail := by simp [cut]
    obtain ⟨_,prior⟩ := inv_at inv cut'
    have facts := src_at (sources inv) cut'
    obtain ⟨key,ks,clsEq⟩ := writing_stage_at_cut inv (sources inv) cut'
      (fun y mem => (quiet y (List.mem_append_right _ mem)).1) phase last full
    obtain ⟨i,run⟩ := ran
    have fall := final_counter_fallthrough (fun old src sel hit wr =>
      (weights_index_at_counter_load old src sel hit wr).2) prior facts on (BitVec.eq_of_toNat_eq ip)
      (actual_writing clsEq) last (run ▸ step_at inv cut')
    rw [fall] at dst
    cases dst

private def fdLoadRow : Row where
  anchors := [.at 0x4031cb]
  live := [⟨0x4031d2,0x40320c,[]⟩,⟨0x400160,0x400170,[0x4031e9]⟩]
  regs := [.r12]

private def fdArgRow : Row where
  anchors := [.at 0x4031e0]
  live := [⟨0x4031e3,0x4031e9,[]⟩,⟨0x400160,0x400170,[0x4031e9]⟩]
  regs := [.rdi]

private def sizeArgRow : Row where
  anchors := [.at 0x4031e6]
  live := [.at 0x4031e9,⟨0x400160,0x400170,[0x4031e9]⟩]
  regs := [.rdx,.r15]

def resultRow : Row where
  anchors := [.at 0x400170 [0x4031e9]]
  live := [⟨0x4031ee,0x403200,[]⟩]
  regs := [.rax,.r15]

set_option maxRecDepth 100000 in
private theorem fdLoad_closed : fdLoadRow.closed = true := by kept_closed fdLoadRow
set_option maxRecDepth 100000 in
private theorem fdArg_closed : fdArgRow.closed = true := by kept_closed fdArgRow
set_option maxRecDepth 100000 in
private theorem sizeArg_closed : sizeArgRow.closed = true := by kept_closed sizeArgRow
set_option maxRecDepth 100000 in
theorem result_closed : resultRow.closed = true := by kept_closed resultRow

private theorem ledger_of_write_path (r : Row) {h s w pre e i tail}
    (_inv : Invariant installed h s w) (src : SourceFacts h s) (cut : h = pre ++ e :: tail)
    (run : e.decision = .run i)
    (stay : ∀ l x t, tail = l ++ x :: t → ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (pre ++ e :: l) ctx p)
    (sites : (r.live ++ r.anchors).all (fun span => Coverage.syscallRows.all
      (fun row => !span.has row.1 || decide (row.2 = 1))) = true) :
    pid1FdLedger h = pid1FdLedger pre := by
  rw [cut]; apply writes_keep_ledger
  intro x member c call pid
  rcases List.mem_cons.mp member with same | later
  · subst x; cases e; simp_all [Edge.call]
  obtain ⟨p,t,split⟩ := List.append_of_mem later
  have sp : h = (pre ++ e :: p) ++ x :: t := by simp [cut,split]
  obtain ⟨_,_,pc,_,_,_,row,here,point⟩ := Sub.SealSite.call_site_of_machine (src_at src sp).machine call pid
  have reached := (by decide +kernel : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true) (pc.toNat,c.nr) row
  obtain ⟨q,mem,pos⟩ := stay p x t split _ here (by rw [point]; exact reached)
  have has := has_of_on pos
  rw [point] at has
  have one := List.all_eq_true.mp (List.all_eq_true.mp sites _ mem) _ row
  simpa only [has,Bool.not_true,Bool.false_or,decide_eq_true_eq] using one

private theorem model_r12 (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (here : Here s ctx)
    (on : ∃ p ∈ fdLoadRow.live, onSpan h ctx p) (held : ModelOpen.SlotModel (pid1FdLedger h)) :
    ctx.get .r12 = 2 := by
  obtain ⟨pre,e,_,tail,i,cut,prior,run,active,anchor,regs,_,stay,_⟩ :=
    Row.holds_regs_src fdLoadRow fdLoad_closed (by simp [fdLoadRow]) rfl (by simp [fdLoadRow]) inv src _ here on
  rcases anchor with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x4031cb := BitVec.eq_of_toNat_eq (Nat.le_antisymm pos.2.1 pos.1)
    have old := src_at src cut
    have same := ledger_of_write_path fdLoadRow inv src cut run stay (by decide +kernel)
    have word := (ModelOpen.model_at_word frame bss prior old active
      (by intro p eq; have v := ip.symm.trans eq; cases p <;> contradiction) (by rw [ip]; decide) (same ▸ held)).2
    have rbx : e.before.regValue .rbx = 0x44e040 :=
      Session.Src.rbx_at _ (Nat.le_refl _) prior old _ (here_capture active)
        ⟨⟨0x403111,0x4032bb,[]⟩,by decide +kernel,by change 0x403111 ≤ e.before.RIP.toNat; rw [ip]; decide,
          by change e.before.RIP.toNat ≤ 0x4032bb; rw [ip]; decide,List.nil_prefix⟩
    have value : e.after.regValue .r12 =
        (memLoad e.before.external (e.before.regValue .rbx + (0x10309c : BitVec 32).signExtend 64) 32).signExtend 64 :=
      (F4011a0P08.row4031cb.step prior.endpoint.refined.machine active ip (run ▸ step_at inv cut)).1.writes
    rw [regs .r12 (by decide),value,rbx]
    change (memLoad e.before.external 0x5510dc 32).signExtend 64 = 2
    rw [word]; rfl
  · cases bad

/-- At the return instruction of the WEIGHTS writer, RDI still identifies the
live model descriptor and RDX is the R15 value against which the result is compared. -/
theorem weights_writer_operands (frame : Pid1FdsFrame) (bss : BssFdStepSrc) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400170) (chain : [0x4031e9] <+: callSites h) (slot : ModelOpen.SlotModel (pid1FdLedger h)) :
    s.regValue .rdi = 2 ∧ s.regValue .rdx = s.regValue .r15 := by
  let wrapper : Span := ⟨0x400160,0x400170,[0x4031e9]⟩
  have pos : onSpan h (ThreadContext.capture s) wrapper := by
    refine ⟨?_,?_,chain⟩ <;> change _ ≤ _ <;> simp [wrapper,ThreadContext.capture,pc]
  constructor
  · obtain ⟨pre,e,_,tail,i,cut,prior,run,active,anchor,regs,_,stay,_⟩ :=
      Row.holds_regs_src fdArgRow fdArg_closed (by simp [fdArgRow]) rfl (by simp [fdArgRow]) inv src _
        (here_capture on) ⟨wrapper,by decide,pos⟩
    rcases anchor with ⟨_,p,mem,sp⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      have ip : e.before.RIP = 0x4031e0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2.1 sp.1)
      have same := ledger_of_write_path fdArgRow inv src cut run stay (by decide +kernel)
      have fd := model_r12 frame bss prior (src_at src cut) (here_capture active)
        ⟨⟨0x4031d2,0x40320c,[]⟩,by decide,by change 0x4031d2 ≤ e.before.RIP.toNat; rw [ip]; decide,
          by change e.before.RIP.toNat ≤ 0x40320c; rw [ip]; decide,List.nil_prefix⟩ (same ▸ slot)
      have move : e.after.regValue .rdi = e.before.regValue .r12 :=
        (F4011a0P08.row4031e0.step prior.endpoint.refined.machine active ip (run ▸ step_at inv cut)).1.writes
      exact (regs .rdi (by decide)).trans (move.trans fd)
    · cases bad
  · obtain ⟨pre,e,_,tail,i,cut,prior,run,active,anchor,regs,_,_,_⟩ :=
      Row.holds_regs_src sizeArgRow sizeArg_closed (by simp [sizeArgRow]) rfl (by simp [sizeArgRow]) inv src _
        (here_capture on) ⟨wrapper,by decide,pos⟩
    rcases anchor with ⟨_,p,mem,sp⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      have ip : e.before.RIP = 0x4031e6 := BitVec.eq_of_toNat_eq (Nat.le_antisymm sp.2.1 sp.1)
      have step := run ▸ step_at inv cut
      have move : e.after.regValue .rdx = e.before.regValue .r15 :=
        (F4011a0P08.row4031e6.step prior.endpoint.refined.machine active ip step).1.writes
      have keep := reg_kept (reg := .r15) (pc := 0x4031e6) (by decide +kernel) prior active (congrArg BitVec.toNat ip) step
      exact (regs .rdx (by decide)).trans (move.trans (keep.symm.trans (regs .r15 (by decide)).symm))
    · cases bad

end ProvableZdr.Gate.Proof.Sub.KfProvenance
