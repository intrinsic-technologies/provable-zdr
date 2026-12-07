import ProvableZdr.Gate.Proof.Sub.KfProvenance.ModelClose
import ProvableZdr.Gate.Proof.Sub.KfProvenance.WriteErrorGuard
import ProvableZdr.Gate.Proof.Sub.KfProvenance.ModelWriteFailure
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Edges
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue

/-! # The two write-error exits of the WEIGHTS write loop

At either error jump of the write loop, RAX and R15 are those at the RET of the
write wrapper. That RET follows the last positive model write, so the wrapper's
value is the reply to a write on the model descriptor: a failed write ends the
writing phase, and a positive count is at most the requested size in R15.
A write on the model file is never blocked: its reply always returns a value. -/

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Cleanup ProvableZdr.Gate.Proof.Cleanup.C1
open Sub.Kept LinuxUser.Machine X86Proofs CallSetup Census Sub.Pid1OpenSites
open Sub.Pid1FdSources Sub.MTruncate

/-- The ledger's model slot is the live descriptor 2. -/
theorem model_descriptor (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (slot : ModelOpen.SlotModel (pid1FdLedger h)) :
    ∃ f, descriptorFile? s pid1 2 = some f ∧ f.target = .file 7 := by
  obtain ⟨g,held,model⟩ := slot
  obtain ⟨f,found,_,kept⟩ := (agreesAt frame inv src).held 2 g held
  refine ⟨f,found,?_⟩
  rw [model] at kept
  rcases kept with eq | ⟨_,_,_,bad⟩ | ⟨_,_,_,bad⟩ | ⟨_,_,_,bad⟩
  · exact eq
  all_goals cases bad

/-- A model slot at the end of a history without a model open was already there. -/
theorem slot_back (frame : Pid1FdsFrame)
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w pre rest} (inv : Invariant installed h s w) (cut : h = pre ++ rest)
    (none_ : ∀ y ∈ rest, ¬ ModelOpen.ModelOpenTwo y) (model : ModelOpen.SlotModel (pid1FdLedger h)) :
    ModelOpen.SlotModel (pid1FdLedger pre) := by
  generalize len : rest.length = n
  induction n using Nat.strongRecOn generalizing h s w rest with
  | ind n ih =>
    rcases nil_or_snoc rest with rfl | ⟨xs,⟨b,d,a,ev⟩,rfl⟩
    · simpa [cut] using model
    have sp : h = (pre ++ xs) ++ ⟨b,d,a,ev⟩ :: [] := by simp [cut]
    obtain ⟨_,prior⟩ := inv_at inv sp
    have model' : ModelOpen.SlotModel (pid1FdLedger ((pre ++ xs) ++ [⟨b,d,a,ev⟩])) := by
      rw [← sp]; exact model
    rcases ModelOpen.slotModel_step frame prior (sources prior) (step_at inv sp) model' with old | opened
    · exact ih xs.length (by simp at len; omega) prior rfl
        (fun z mem => none_ z (List.mem_append_left _ mem)) old rfl
    · exact (none_ _ (by simp) opened).elim

private theorem carries_of_saved {s : KernelState} {entry : SyscallEntry}
    (saved : Contracts.Reply.SavedEntry s entry) :
    ∃ t, s.external.task? pid1 = some t ∧ Coverage.Carries t.phase entry := by
  obtain ⟨t,found,ph⟩ := saved
  rcases ph with p | ⟨wt,p⟩
  · exact ⟨t,found,.inl p⟩
  · exact ⟨t,found,.inr (.inl ⟨wt,p⟩)⟩

/-- After an edge that leaves PID 1 outside any syscall, PID 1 cannot be blocked in a
write on its model descriptor: every reply to such a write returns a value. -/
theorem blocked_not_model (frame : Pid1FdsFrame)
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w pre e rest t entry wait} (inv : Invariant installed h s w) (cut : h = pre ++ e :: rest)
    (value : ∃ v, Contracts.Attempt.callValue e.after pid1 = some v)
    («slots» : ∀ g x tail, h = (pre ++ e :: g) ++ x :: tail →
      ModelOpen.SlotModel (pid1FdLedger (pre ++ e :: g)))
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (nr : (Engine.syscallNumber entry.context).toNat = 1)
    (fd : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 2) : False := by
  obtain ⟨pre1,first,rest1,span⟩ := Contracts.Reply.entry_interval inv.reached ⟨t,found,.inr ⟨wait,phase⟩⟩
  have clear : ¬ Contracts.Reply.SavedEntry e.after entry := by
    intro saved
    obtain ⟨v,cv⟩ := value
    obtain ⟨_,found',carries⟩ := carries_of_saved saved
    exact value_not_carries cv found' carries
  obtain ⟨g,rfl⟩ : ∃ g, pre1 = pre ++ e :: g := by
    rcases List.append_eq_append_iff.mp (cut.symm.trans span.split) with ⟨a,ha,tl⟩ | ⟨c,_,tl⟩
    · cases a with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at tl
        obtain ⟨rfl,_⟩ := tl
        exact (clear span.after).elim
      | cons z g =>
        simp only [List.cons_append,List.cons.injEq] at tl
        obtain ⟨rfl,_⟩ := tl
        exact ⟨g,ha⟩
    · exfalso
      cases c with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at tl
        obtain ⟨rfl,_⟩ := tl
        exact clear span.after
      | cons z g =>
        simp only [List.cons_append,List.cons.injEq] at tl
        obtain ⟨_,later⟩ := tl
        exact clear (span.continuous e (by rw [later]; simp)).2
  obtain ⟨_,prior1⟩ := inv_at inv span.split
  obtain ⟨pc,record,_⟩ := span.issuedSaved prior1 (sources prior1).machine
  obtain ⟨i,dec,sel,_⟩ := parentInstruction_source record
  have ran := span.step
  rw [dec] at ran
  have start : ∃ t, first.after.external.task? pid1 = some t ∧ t.phase = .syscall entry := by
    rcases Census.pid1_run_row_or_syscall prior1 sel ran with row | ⟨t1,_,found1,ph1,_⟩
    · obtain ⟨t',found',ph'⟩ := span.after
      exact (span.before ⟨t',row.task ▸ found',ph'⟩).elim
    · obtain ⟨t',found',same | ⟨_,blocked⟩⟩ := span.after
      · exact ⟨t',found',same⟩
      · cases Option.some.inj (found'.symm.trans found1)
        rw [ph1] at blocked
        cases blocked
  have final : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .syscall entry := by
    refine after_anchor (C := fun _ st => ∃ t, st.external.task? pid1 = some t ∧ t.phase = .syscall entry)
      inv span.split start ?_
    intro p x tail split pend
    obtain ⟨tx,foundx,phx⟩ := pend
    have atX : h = (pre ++ e :: (g ++ first :: p)) ++ x :: tail := by
      rw [span.split,split]; simp
    obtain ⟨_,px⟩ := inv_at inv atX
    have srcx := sources px
    have cur := KfFields.PendingCurrent.of_prefix px srcx.prefixMachine foundx phx
    have stepx := step_at inv atX
    have later := (span.continuous x (by rw [split]; simp)).2
    have slot := «slots» _ _ _ atX
    obtain ⟨b,d,a,ev⟩ := x
    dsimp only at foundx cur stepx later
    by_cases rep : ∃ ans, d = .reply ans
    · exfalso
      obtain ⟨ans,rfl⟩ := rep
      obtain ⟨ref,lookup,_,entryEq⟩ := pendingSyscall?_of cur foundx phx
      obtain ⟨c,seen,pid,num,args⟩ : ∃ c, (Edge.mk b (.reply ans) a ev).call = some c ∧
          c.tid = pid1 ∧ c.nr = 1 ∧ c.args = Engine.syscallArguments entry.context := by
        simp [Edge.call,cur,lookup,entryEq,nr]
      obtain ⟨f,fdFile,model⟩ := model_descriptor frame px srcx slot
      have file : (Edge.mk b (.reply ans) a ev).callFile c = some f := by
        change descriptorFile? b c.tid (c.args.arg1.setWidth 32).toNat = some f
        rw [pid,args,fd]; exact fdFile
      obtain ⟨v,_,_,result,_⟩ := Pid1Entries.ModelFile.write_out srcx.machine stepx seen pid num file model
      obtain ⟨_,_,_,_,back⟩ := Contracts.Attempt.call_reply rfl seen
      rw [result,pid] at back
      cases cv : Contracts.Attempt.callValue a pid1 with
      | none =>
        have none_ : Contracts.Attempt.callValue (Edge.mk b (.reply ans) a ev).after pid1 = none := cv
        rw [none_] at back
        cases back
      | some v' =>
        obtain ⟨_,found',carries⟩ := carries_of_saved later
        exact value_not_carries cv found' carries
    · obtain ⟨_,found',_⟩ := CallSetup.pending_nonreply_frame cur foundx phx (fun ans eq => rep ⟨ans,eq⟩) stepx
      exact ⟨tx,found',phx⟩
  obtain ⟨_,found2,ph2⟩ := final
  cases Option.some.inj (found.symm.trans found2)
  rw [phase] at ph2
  cases ph2

/-- At the RET of the WEIGHTS write wrapper after a completed PID-1 call, RAX is the
value of a reply to a model-file write whose requested size is R15, and is at most it. -/
theorem wrapper_return (frame : Pid1FdsFrame) (bss : BssFdStepSrc)
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w pre e rest} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400170) (chain : [0x4031e9] <+: callSites h) (cut : h = pre ++ e :: rest)
    (busy : ∃ t en, e.before.external.task? pid1 = some t ∧ t.phase = .syscall en)
    (value : ∃ v, Contracts.Attempt.callValue e.after pid1 = some v)
    («slots» : ∀ g x tail, h = (pre ++ g) ++ x :: tail → ModelOpen.SlotModel (pid1FdLedger (pre ++ g)))
    (here : ModelOpen.SlotModel (pid1FdLedger h)) :
    ∃ py y post c f, h = py ++ y :: post ∧ y.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧
      y.callFile c = some f ∧ f.target = .file 7 ∧ c.result = some (s.regValue .rax).toInt ∧
      (s.regValue .rax).toInt ≤ ((s.regValue .r15).toNat : Int) := by
  have src := sources inv
  obtain ⟨rdi,rdx⟩ := weights_writer_operands frame bss inv src on pc chain here
  obtain ⟨py,y,post,old,entry,v,split,_,was,carries,cap,set,idle⟩ :=
    setter_return inv src on (by rw [pc]; decide +kernel)
  obtain ⟨g,rfl⟩ : ∃ g, py = pre ++ g := by
    rcases List.append_eq_append_iff.mp (cut.symm.trans split) with ⟨a,ha,_⟩ | ⟨c,hc,tl⟩
    · exact ⟨a,ha⟩
    · cases c with
      | nil => exact ⟨[],by simp [hc]⟩
      | cons z c =>
        simp only [List.cons_append,List.cons.injEq] at tl
        obtain ⟨_,later⟩ := tl
        obtain ⟨t,en,found,ph⟩ := busy
        exact (scrub_not_carries (idle e (by rw [later]; simp)).1 found (.inl ph)).elim
  obtain ⟨_,priorY⟩ := inv_at inv split
  have srcY := sources priorY
  obtain ⟨row,back⟩ := complete_row srcY.machine was carries v
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e := by
    have add : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by rw [← back,← cap]; rfl
    rw [pc] at add
    change _ + 2 = 0x400170 at add
    omega
  rw [ip] at row
  have num := row_number row (m := 1) (by decide +kernel)
  have arg1 : (Engine.syscallArguments entry.context).arg1 = 2 := by
    have same := complete_regs entry v .rdi (by decide)
    rw [← cap] at same
    exact same.symm.trans rdi
  have arg3 : (Engine.syscallArguments entry.context).arg3 = s.regValue .r15 := by
    have same := complete_regs entry v .rdx (by decide)
    rw [← cap] at same
    exact same.symm.trans rdx
  have fd : ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = 2 := by rw [arg1]; rfl
  rcases carries with ph | ⟨wt,ph⟩ | ⟨code,ph⟩
  · have cur := KfFields.PendingCurrent.of_prefix priorY srcY.prefixMachine was ph
    have stepY := step_at inv split
    have slot := «slots» g y post split
    obtain ⟨b,d,a,ev⟩ := y
    dsimp only at was cur stepY set
    by_cases rep : ∃ ans, d = .reply ans
    · obtain ⟨ans,rfl⟩ := rep
      obtain ⟨ref,lookup,_,entryEq⟩ := pendingSyscall?_of cur was ph
      obtain ⟨c,seen,pid,cnr,cargs⟩ : ∃ c, (Edge.mk b (.reply ans) a ev).call = some c ∧
          c.tid = pid1 ∧ c.nr = 1 ∧ c.args = Engine.syscallArguments entry.context := by
        simp [Edge.call,cur,lookup,entryEq,num]
      obtain ⟨f,fdFile,model⟩ := model_descriptor frame priorY srcY slot
      have file : (Edge.mk b (.reply ans) a ev).callFile c = some f := by
        change descriptorFile? b c.tid (c.args.arg1.setWidth 32).toNat = some f
        rw [pid,cargs,fd]; exact fdFile
      obtain ⟨v',_,_,result,bound,_⟩ := Pid1Entries.ModelFile.write_out srcY.machine stepY seen pid cnr file model
      obtain ⟨_,_,_,_,value'⟩ := Contracts.Attempt.call_reply rfl seen
      dsimp only at value'
      rw [pid,scrub_callValue set] at value'
      refine ⟨pre ++ g,_,post,c,f,split,seen,pid,cnr,file,model,value',?_⟩
      have eq : v'.toInt = (s.regValue .rax).toInt := Option.some.inj (result.symm.trans value')
      rw [← eq,← arg3,← cargs]
      exact bound
    · obtain ⟨_,found',_⟩ := CallSetup.pending_nonreply_frame cur was ph (fun ans eq => rep ⟨ans,eq⟩) stepY
      exact (scrub_not_carries set found' (.inl ph)).elim
  · exfalso
    cases g with
    | nil =>
      have eqs : pre ++ e :: rest = pre ++ y :: post := by rw [← cut,split]; simp
      obtain ⟨rfl,_⟩ := List.cons.inj (List.append_cancel_left eqs)
      obtain ⟨t,en,found,php⟩ := busy
      cases Option.some.inj (was.symm.trans found)
      rw [ph] at php
      cases php
    | cons z g =>
      have eqs : pre ++ e :: rest = pre ++ z :: (g ++ y :: post) := by rw [← cut,split]; simp
      obtain ⟨rfl,_⟩ := List.cons.inj (List.append_cancel_left eqs)
      exact blocked_not_model frame sources priorY rfl value
        (fun g' x tail sp => «slots» (e :: g') x (tail ++ y :: post) (by rw [split,sp]; simp))
        was ph num fd
  · exact (srcY.machine.pid1Ctx.not_interrupted was ph).elim

private theorem no_syscall_on_result {r : Nat × Nat} (row : r ∈ Coverage.syscallRows)
    {q : Span} (mem : q ∈ resultRow.live ++ resultRow.anchors) : q.has r.1 = false :=
  (by decide +kernel : ∀ r ∈ Coverage.syscallRows, ∀ q ∈ resultRow.live ++ resultRow.anchors,
    q.has r.1 = false) r row q mem

/-- A cleanup close of inode 7 cannot complete the final WEIGHTS chunk while the
monitor is still waiting for that chunk's close. -/
theorem no_model_completion
    (sources : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    {h s w u es c answers f kw keys j}
    (inv : Invariant installed h s w) (_mi : MachineInv s) (_mu : MachineInv u)
    (site : gateSite h s (.reply answers) = .cleanup)
    (_step : Engine.step P s (.reply answers) = .next u es)
    (issued : IssuedCall h ⟨s,.reply answers,u,es⟩ c) (nr : c.nr = 3)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7)
    (_inactive : (monAt installed h).active.bind ((monAt installed h).attempts[·]?) = none)
    (phase : (monAt installed h).session.phase = .writing kw keys j)
    (last : j + 1 = chunkCount) (full : (monAt installed h).fileBytes = chunkSize j) : False := by
  have frame : Pid1FdsFrame := fun prior mi => KernelFrame.pid1Fds_frame_at prior mi
    (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior (sources prior).prefixMachine)
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have src := sources inv
  obtain ⟨pre,e,between,x,tail,cut,write,quiet,⟨i,run⟩,on,_,guardPc,dst⟩ :=
    cleanup_write_error sources inv site issued nr file target phase last full
  have fdClose : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := by
    change descriptorFile? s c.tid _ = some f at file
    simpa only [issued.parent] using file
  have slotH := slot_of_descriptor frame inv src fdClose target
  obtain ⟨st,a,ue,ese,cw,fw,n,_,rfl,seen,pidw,nrw,_,_,resultw,_,_,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.KfProvenance.ModelClose
      ProvableZdr.Gate.Proof.Sub.KfProvenance.model_write_frame) inv src cut write
  obtain ⟨ref,_,_,_,valw⟩ := Contracts.Attempt.call_reply rfl seen
  have busy : ∃ t en, st.external.task? pid1 = some t ∧ t.phase = .syscall en := by
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task ref
    exact ⟨ref.task,ref.entry,pidw ▸ found,ph⟩
  have value : ∃ v, Contracts.Attempt.callValue ue pid1 = some v := by
    rw [resultw,pidw] at valw
    cases cv : Contracts.Attempt.callValue ue pid1 with
    | none =>
      have none_ : Contracts.Attempt.callValue (Edge.mk st (.reply a) ue ese).after pid1 = none := cv
      rw [none_] at valw
      cases valw
    | some v => exact ⟨v,rfl⟩
  have noOpen : ∀ y ∈ (Edge.mk st (.reply a) ue ese) :: (between ++ x :: tail), ¬ ModelOpen.ModelOpenTwo y := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | later
    · rintro ⟨c',seen',_,nr',_⟩
      cases Option.some.inj (seen.symm.trans seen')
      rw [nrw] at nr'
      cases nr'
    · exact (quiet y later).2
  have «slots» : ∀ g y t, h = (pre ++ g) ++ y :: t → ModelOpen.SlotModel (pid1FdLedger (pre ++ g)) := by
    intro g y t sp
    have tails : (Edge.mk st (.reply a) ue ese) :: (between ++ x :: tail) = g ++ y :: t :=
      List.append_cancel_left (show pre ++ _ = pre ++ (g ++ y :: t) by rw [← List.append_assoc,← sp,cut])
    exact slot_back frame sources inv sp
      (fun z mem => noOpen z (tails ▸ List.mem_append_right g mem)) slotH
  have cutX : h = (pre ++ Edge.mk st (.reply a) ue ese :: between) ++ x :: tail := by rw [cut]; simp
  obtain ⟨_,priorX⟩ := inv_at inv cutX
  have srcX := sources priorX
  have guardIp : x.before.RIP = 0x4031f7 ∨ x.before.RIP = 0x403200 := by
    rcases guardPc with p | p
    · exact .inl (BitVec.eq_of_toNat_eq p)
    · exact .inr (BitVec.eq_of_toNat_eq p)
  have values := write_error_guard_values priorX srcX on guardIp (run ▸ step_at inv cutX)
    (BitVec.eq_of_toNat_eq dst)
  have onX : ∃ p ∈ resultRow.live,
      onSpan (pre ++ Edge.mk st (.reply a) ue ese :: between) (ThreadContext.capture x.before) p := by
    refine ⟨⟨0x4031ee,0x403200,[]⟩,by decide,?_,?_,List.nil_prefix⟩ <;> change _ ≤ _ <;>
      rcases guardIp with p | p <;> simp [ThreadContext.capture,p]
  obtain ⟨h0,e0,_,t0,i0,cut0,prior0,run0,active0,anchor,regs,_,stay,_⟩ :=
    Row.holds_regs_src resultRow result_closed (by simp [resultRow]) rfl (by simp [resultRow]) priorX srcX _
      (here_capture on) onX
  rcases anchor with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  rotate_left
  · cases bad
  obtain rfl := List.mem_singleton.mp mem
  have ip0 : e0.before.RIP = 0x400170 := BitVec.eq_of_toNat_eq (Nat.le_antisymm pos.2.1 pos.1)
  obtain ⟨g0,rfl⟩ : ∃ g0, h0 = pre ++ Edge.mk st (.reply a) ue ese :: g0 := by
    rcases List.append_eq_append_iff.mp cut0 with ⟨a',ha,tl⟩ | ⟨c',_,tl⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at tl
        obtain ⟨rfl,_⟩ := tl
        cases run0
      | cons z g0 =>
        simp only [List.cons_append,List.cons.injEq] at tl
        obtain ⟨rfl,_⟩ := tl
        exact ⟨g0,ha⟩
    · exfalso
      cases c' with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at tl
        obtain ⟨rfl,_⟩ := tl
        cases run0
      | cons z g0 =>
        simp only [List.cons_append,List.cons.injEq] at tl
        obtain ⟨_,later⟩ := tl
        obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task ref
        have carried : Coverage.Carries ref.task.phase ref.entry := .inl ph
        have foundP : st.external.task? pid1 = some ref.task := pidw ▸ found
        obtain ⟨_,priorE⟩ := inv_at inv cut
        obtain ⟨row,_⟩ := complete_row (sources priorE).machine foundP carried 0
        have reach := (by decide +kernel : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true) _ row
        obtain ⟨q,memq,posq⟩ := stay g0 _ between later _ (.inr ⟨ref.task,ref.entry,foundP,carried,rfl⟩) reach
        exact Bool.noConfusion ((has_of_on posq).symm.trans (no_syscall_on_result row memq))
  have stepE0 := step_at priorX cut0
  rw [run0] at stepE0
  have keepRax := reg_kept (reg := .rax) (pc := 0x400170) (by decide +kernel) prior0 active0
    (congrArg BitVec.toNat ip0) stepE0
  have keepR15 := reg_kept (reg := .r15) (pc := 0x400170) (by decide +kernel) prior0 active0
    (congrArg BitVec.toNat ip0) stepE0
  have raxEq : x.before.regValue .rax = e0.before.regValue .rax := (regs .rax (by decide)).trans keepRax
  have r15Eq : x.before.regValue .r15 = e0.before.regValue .r15 := (regs .r15 (by decide)).trans keepR15
  have slots0 : ∀ g y t, pre ++ Edge.mk st (.reply a) ue ese :: g0 = (pre ++ g) ++ y :: t →
      ModelOpen.SlotModel (pid1FdLedger (pre ++ g)) := fun g y t sp =>
    «slots» g y (t ++ e0 :: (t0 ++ x :: tail)) (by rw [cutX,cut0,sp]; simp)
  have here0 : ModelOpen.SlotModel (pid1FdLedger (pre ++ Edge.mk st (.reply a) ue ese :: g0)) :=
    «slots» (Edge.mk st (.reply a) ue ese :: g0) e0 (t0 ++ x :: tail) (by rw [cutX,cut0]; simp)
  obtain ⟨py,y,post,cy,fy,split,seenY,pidY,nrY,fileY,targetY,resultY,boundY⟩ :=
    wrapper_return frame bss sources prior0 active0 ip0 pos.2.2 rfl busy value slots0 here0
  have whole : h = py ++ y :: (post ++ e0 :: (t0 ++ x :: tail)) := by rw [cutX,cut0,split]; simp
  rw [← raxEq] at resultY boundY
  rw [← r15Eq] at boundY
  have valid := inv.endpoint.monitor
  rw [whole] at valid phase
  rcases values with ⟨nonpos,ne4⟩ | ⟨posv,over⟩
  · refine no_writing_after_failed_model_write seenY pidY nrY fileY targetY resultY nonpos ?_ valid phase
    intro eq
    apply ne4
    apply BitVec.eq_of_toInt_eq
    rw [eq]; decide
  · have cond := BitVec.toInt_eq_toNat_cond (x.before.regValue .rax)
    have lt := (x.before.regValue .rax).isLt
    split at cond <;> omega

end ProvableZdr.Gate.Proof.Sub.KfProvenance
