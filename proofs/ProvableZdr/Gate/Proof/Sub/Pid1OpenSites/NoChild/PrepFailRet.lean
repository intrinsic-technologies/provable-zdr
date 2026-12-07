import ProvableZdr.Gate.Proof.Pid1Prov.PrepReturnFrame
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseReturn
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeClose
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Tail

/-! # F1, part 1: the preparation calls' replies, seen from their continuations

`Failed h`: the session is starting a request and the active attempt has recorded a preparation
error. It survives silent edges (`Failed.silent`) and a PID-1 instruction followed by passive edges
(`Failed.after_jump`).

At a wrapper RET of the request preparation, the reply of that very call is in the history, as in
The main proof's `Pid1Prov.closedInput_at_ret_of_table` (induction along the history; the frame stage at the
previous state is the wrapper's own: before, pending or returned):
* `pipeRet_field` (`pipe2`, RET 0x400117): a negative result means `Failed`;
* `writeRet_field` (input `write`, RET 0x400170): a negative result means `Failed`;
* `closeRet_rax` (input `close`, RET 0x400234): the result is 0.

The `…Cont…` forms move these to the continuation of the CALL (`Pid1Prov.lastPrepReturn_of_table`
finds the RET; `Launch.wrapper_ret_step` keeps the registers). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov X86 X86Proofs

/-- The session is starting a request and its attempt has recorded a preparation error. -/
def Failed (h : List Edge) : Prop :=
  ∃ keys i q, (monAt installed h).session.phase = .starting keys i ∧
    (monAt installed h).attempts[i]? = some q ∧ q.setupFailed = true

theorem Failed.of_same {a b : List Edge} (session : (monAt installed b).session = (monAt installed a).session)
    (attempts : (monAt installed b).attempts = (monAt installed a).attempts) (old : Failed a) : Failed b := by
  obtain ⟨keys,i,q,phase,atQ,flag⟩ := old
  exact ⟨keys,i,q,by rw [session]; exact phase,by rw [attempts]; exact atQ,flag⟩

theorem Failed.silent {h e s w} (inv : Invariant installed (h ++ [e]) s w) (nc : e.call = none)
    (ns : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) (old : Failed h) :
    Failed (h ++ [e]) := by
  obtain ⟨session,attempts⟩ := Launch.monAt_silent_fields inv nc ns
  exact old.of_same session attempts

theorem Failed.after_jump {h s w pre e idle} (inv : Invariant installed h s w)
    (split : h = pre ++ e :: idle) {i : StepInputs} (run : e.decision = .run i)
    (nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (solo : Solo pid1 e.after) (passive : ∀ x ∈ idle, parentInstruction x = none) (old : Failed pre) :
    Failed h := by
  obtain ⟨session,attempts,_⟩ := session_after_jump inv split run nsm solo passive
  exact old.of_same session attempts

/-- The flag of the active attempt. -/
theorem Failed.flag {h s w} (inv : Invariant installed h s w) (failed : Failed h) {i q}
    (active : (monAt installed h).active = some i) (atQ : (monAt installed h).attempts[i]? = some q) :
    q.setupFailed = true := by
  obtain ⟨keys,j,q',phase,atQ',flag⟩ := failed
  obtain ⟨_,active',_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  obtain rfl := Option.some.inj (active.symm.trans active')
  obtain rfl := Option.some.inj (atQ.symm.trans atQ')
  exact flag

/-- Copy of the private `beforeSource` (`Pid1Prov/PrepCloseGuard.lean`). -/
theorem beforeSource {h s pre e tail} (src : SourceFacts h s) (cut : h = pre ++ e :: tail) :
    SourceFacts pre e.before := by
  obtain ⟨⟨mi,extra⟩,_⟩ := src.past cut
  exact ⟨mi,extra,fun {front x rest} split => src.past (pre := front) (tail := rest ++ e :: tail) (by simp [cut,split])⟩

/-- The result a reply edge reports is PID 1's `rax` after it. -/
theorem reply_result {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event} {c : Call}
    (solo : Solo pid1 u) (cur : s.external.current = some pid1)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) : c.result = some (u.regValue .rax).toInt := by
  obtain ⟨t,found,user⟩ := solo.user
  cases pending : s.external.pendingSyscall? pid1 with
  | none => simp [Edge.call,cur,pending] at seen
  | some caller =>
    simp [Edge.call,cur,pending,found,user] at seen
    rw [← seen]
    rfl

/-! ## The input write's frame -/

/-- A live input-write frame occurs before issue, while the kernel holds that invocation, or after
its reply at the wrapper RET. -/
inductive WriteFrameStage (h : List Edge) (s : KernelState) : Prop where
  | before (solo : Solo pid1 s)
      (pc : s.RIP ∈ ([0x400160, 0x400163, 0x400166, 0x400169, 0x40016e] : List (BitVec 64)))
  | pending (id0 : PipeId) (fd0 : Nat) (count : BitVec 64) (pipes : Launch.PipesState h 3 id0)
      (call : Launch.PendingPipeWrite id0 fd0 count s)
  | returned (solo : Solo pid1 s) (ret : s.RIP = 0x400170) (sp : s.regValue .rsp = 0x4479c8)
      (slot : Launch.SlotWord s 0x40337e)

theorem writeFrameStage_of_table {h s f} (prep : Launch.PrepInv h s) (head : (callStack h).head? = some f)
    (cont : f.continuation = 0x40337e) : WriteFrameStage h s := by
  have live : ¬ Launch.NoPrepFrames h := fun nf => nf f (List.mem_of_head? head) (cont ▸ (by decide))
  have same {ret} (fr : Launch.HasPrepFrame h ret) : ret = 0x40337e := by
    obtain ⟨g,_,stack,ip,_⟩ := fr
    rw [stack,List.head?_cons,Option.some.injEq] at head
    exact ip.symm.trans (head ▸ cont)
  cases prep with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ => exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact (live nf).elim
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ =>
        have eq := same fr; contradiction
      | inPipe2Pre w _ fr _ _ _ | inPipe2Ret w _ fr _ _ _ _ _ _ | inPipe2Pending w fr _ _ =>
        have eq := same fr; cases w <;> contradiction
    | format st => cases st with | f1 st | f2 st => exact (live st.nf).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (live st.nf).elim
    | inWritePre solo _ ex =>
      obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ex
      exact .before solo st.pc
    | inWritePending _ ex =>
      obtain ⟨id0,fd0,count,pipes,pend⟩ := ex
      exact .pending id0 fd0 count pipes pend
    | inWriteRet _ solo _ ret _ rsp slot _ _ _ => exact .returned solo ret rsp slot
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => have eq := same fr; contradiction

/-! ## The three wrapper RETs -/

/-- At the live `pipe2` RET, a negative result means the attempt recorded the error. -/
theorem pipeRet_field {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : Pid1Prov.PreparationHistory h) (top : (callStack h).head? = some f)
    (cont : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44]) (on : Control.selected s)
    (atRet : s.RIP = 0x400117) : (s.regValue .rax).msb = true → Failed h := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := h) (x := e) (tail := []) rfl
    have earlier : SourceFacts h s := ⟨mi,extra,fun {p x tail} cut =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [e,cut])⟩
    have chain : Pid1Prov.PreparationHistory h := fun {p x tail} cut =>
      stages (pre := p) (tail := tail ++ [e]) (by simp [e,cut])
    have idle : parentInstruction e = none := by
      cases record : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨i,decision,selected,_⟩ := parentInstruction_source record
        change d = .run i at decision
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior extra selected (decision ▸ step) on (by rw [atRet]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) : SameProcessView s u ∧ (Failed h → Failed (h ++ [e])) := by
      have no : ∀ i, d ≠ .run i := by
        intro i eq
        have selected := Launch.selected_of_solo_prep solo
        simp [e,parentInstruction,eq,selected.1,selected.2] at idle
      obtain ⟨qv,nc,_⟩ := Launch.nonrun_solo_silent_prep mi solo no step
      exact ⟨qv.view,Failed.silent inv nc qv.nsm⟩
    cases Pid1Prov.pipeFrameStage_of_table (stages (pre := h) (e := e) (tail := []) rfl) head cont with
    | before w _ solo st _ _ =>
      have pc := (congrArg (·.RIP) (silent solo).1.cpu).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
      rw [pc] at mem
      exact ((by decide : (0x400117 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      obtain ⟨view,carry⟩ := silent solo
      intro msb
      rw [Receive.register_view view] at msb
      exact carry (ih prior earlier chain head (Launch.selected_of_solo_prep solo) pc msb)
    | pending which _ pend =>
      obtain ⟨call,_⟩ := pend.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ answers, d = .reply answers
      · obtain ⟨answers,rfl⟩ := reply
        obtain ⟨_,_,_,_,_,_,_,_,keys,i,_,_,_,_,phase',res⟩ :=
          Launch.pipe2_reply_step prior mi inv src.machine which.fildes_cases pend step
        intro msb
        rcases res with ⟨_,q',atQ',flag⟩ | ⟨zero,_⟩
        · exact ⟨keys,i,q',phase',atQ',flag⟩
        · rw [zero] at msb; exact absurd msb (by decide)
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep mi call.selected found phase pend.zombies
          (fun a eq => reply ⟨a,eq⟩) step
        have user := on.2
        have found' : u.external.task? pid1 = some call.task := by
          simpa only [KernelData.task?,view.view.tasks] using found
        simp [found',phase,Task.Phase.isUser] at user

/-- At the live input-write RET, a negative result means the attempt recorded the error. -/
theorem writeRet_field {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : Pid1Prov.PreparationHistory h) (top : (callStack h).head? = some f)
    (cont : f.continuation = 0x40337e) (on : Control.selected s)
    (atRet : s.RIP = 0x400170) : (s.regValue .rax).msb = true → Failed h := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := h) (x := e) (tail := []) rfl
    have earlier : SourceFacts h s := ⟨mi,extra,fun {p x tail} cut =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [e,cut])⟩
    have chain : Pid1Prov.PreparationHistory h := fun {p x tail} cut =>
      stages (pre := p) (tail := tail ++ [e]) (by simp [e,cut])
    have idle : parentInstruction e = none := by
      cases record : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨i,decision,selected,_⟩ := parentInstruction_source record
        change d = .run i at decision
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior extra selected (decision ▸ step) on (by rw [atRet]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) : SameProcessView s u ∧ (Failed h → Failed (h ++ [e])) := by
      have no : ∀ i, d ≠ .run i := by
        intro i eq
        have selected := Launch.selected_of_solo_prep solo
        simp [e,parentInstruction,eq,selected.1,selected.2] at idle
      obtain ⟨qv,nc,_⟩ := Launch.nonrun_solo_silent_prep mi solo no step
      exact ⟨qv.view,Failed.silent inv nc qv.nsm⟩
    cases writeFrameStage_of_table (stages (pre := h) (e := e) (tail := []) rfl) head cont with
    | before solo pcs =>
      have pc := (congrArg (·.RIP) (silent solo).1.cpu).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) pcs
      rw [pc] at mem
      exact ((by decide : (0x400170 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      obtain ⟨view,carry⟩ := silent solo
      intro msb
      rw [Receive.register_view view] at msb
      exact carry (ih prior earlier chain head (Launch.selected_of_solo_prep solo) pc msb)
    | pending _ _ count pipes pend =>
      obtain ⟨call,_⟩ := pend.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ answers, d = .reply answers
      · obtain ⟨answers,rfl⟩ := reply
        obtain ⟨keys,i,q,ph,atQ,_,_,full⟩ := pipes
        obtain ⟨_,first⟩ := full rfl
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,phase',res⟩ :=
          Launch.pipe_write_reply_step prior mi inv ph atQ first pend step
        intro msb
        rcases res with ⟨_,_,q',atQ',flag⟩ | ⟨value,_⟩
        · exact ⟨keys,i,q',phase',atQ',flag⟩
        · have small := pend.countPos
          rw [value,BitVec.msb_eq_decide] at msb
          simp at msb
          omega
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep mi call.selected found phase pend.zombies
          (fun a eq => reply ⟨a,eq⟩) step
        have user := on.2
        have found' : u.external.task? pid1 = some call.task := by
          simpa only [KernelData.task?,view.view.tasks] using found
        simp [found',phase,Task.Phase.isUser] at user

/-- At the live input-close RET, the result is 0: the observer saw the close succeed. -/
theorem closeRet_rax {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : Pid1Prov.PreparationHistory h) (top : (callStack h).head? = some f)
    (cont : f.continuation = 0x40340e) (on : Control.selected s)
    (atRet : s.RIP = 0x400234) : s.regValue .rax = 0 := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := h) (x := e) (tail := []) rfl
    have earlier : SourceFacts h s := ⟨mi,extra,fun {p x tail} cut =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [e,cut])⟩
    have chain : Pid1Prov.PreparationHistory h := fun {p x tail} cut =>
      stages (pre := p) (tail := tail ++ [e]) (by simp [e,cut])
    have idle : parentInstruction e = none := by
      cases record : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨i,decision,selected,_⟩ := parentInstruction_source record
        change d = .run i at decision
        exact ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeRet ProvableZdr.Gate.Proof.Pid1Prov.noRun_to_wrapperRet)
          prior extra selected (decision ▸ step) on (by rw [atRet]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) : SameProcessView s u := by
      have no : ∀ i, d ≠ .run i := by
        intro i eq
        have selected := Launch.selected_of_solo_prep solo
        simp [e,parentInstruction,eq,selected.1,selected.2] at idle
      exact (Launch.nonrun_solo_silent_prep mi solo no step).1.view
    cases Pid1Prov.closeFrameStage_of_table (stages (pre := h) (e := e) (tail := []) rfl) head cont with
    | before _ solo st =>
      have pc := (congrArg (·.RIP) (silent solo).cpu).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
      rw [pc] at mem
      exact ((by decide : (0x400234 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      rw [Receive.register_view (silent solo)]
      exact ih prior earlier chain head (Launch.selected_of_solo_prep solo) pc
    | pending _ _ pipes pend =>
      obtain ⟨call,_⟩ := pend.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ answers, d = .reply answers
      · obtain ⟨answers,rfl⟩ := reply
        obtain ⟨keys,i,q,ph,atQ,_,_,full⟩ := pipes
        obtain ⟨_,first⟩ := full rfl
        obtain ⟨soloU,_⟩ := Launch.pipe_close_reply_step prior mi inv ph atQ first pend step
        obtain ⟨_,_,_,_,seen,_,_⟩ := Pid1Prov.inputClose_observed_of_table prior mi pend step
        have result := reply_result soloU call.selected seen
        have zero : (u.regValue .rax).toInt = (0 : BitVec 64).toInt := by
          simp only [Option.some.injEq] at result
          rw [← result]; rfl
        exact BitVec.eq_of_toInt_eq zero
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep mi call.selected found phase pend.zombies
          (fun a eq => reply ⟨a,eq⟩) step
        have user := on.2
        have found' : u.external.task? pid1 = some call.task := by
          simpa only [KernelData.task?,view.view.tasks] using found
        simp [found',phase,Task.Phase.isUser] at user

/-! ## At the CALL continuations -/

/-- After a `pipe2` CALL returns (0x402c1b, 0x402c33, 0x402c44), a negative result means the
attempt recorded the error. -/
theorem pipeCont_field {h s w} {target : BitVec 64} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mem : target.toNat ∈ [0x402c1b,0x402c33,0x402c44]) (sel : Control.selected s) (pc : s.RIP = target) :
    (s.regValue .rax).msb = true → Failed h := by
  have stages : Pid1Prov.PreparationHistory h := Pid1Prov.preparationHistory_of_source inv src
  have valid := (by decide : ∀ n ∈ [0x402c1b,0x402c33,0x402c44], n ∈ Pid1Prov.prepSyscallContinuations) _ mem
  obtain ⟨front,r,idle,_,_,f,older,cut,before,decision,on,ran,_,op,stack,_,cont,quiet⟩ :=
    Pid1Prov.lastPrepReturn_of_table inv src valid ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  have chain : Pid1Prov.PreparationHistory front := fun {p x rest} split =>
    stages (pre := p) (tail := rest ++ r :: idle) (by simp [cut,split])
  have atCaller : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44] := by rw [cont]; exact mem
  cases Pid1Prov.pipeFrameStage_of_table (stages cut) head atCaller with
  | before _ _ _ st _ _ =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400100,0x400105,0x400107,0x40010a,0x40010d,0x400110,0x400115],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) st.pc)
    exact (absent op.2.2).elim
  | pending _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have user := on.2
    rw [show r.before.external.task? pid1 = some c.task from Option.get_mem c.present] at user
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user
  | returned solo ip rsp sw =>
    have old := pipeRet_field before (beforeSource src cut) chain head atCaller on ip
    obtain ⟨su,_,_,regs,ext,_,_⟩ := Launch.wrapper_ret_step before solo (.inl rfl) ip rsp sw ran
    have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
    obtain ⟨_,view,_⟩ := passive_path (last_segment (e := r) (cut ▸ inv.reached)).2 su passive
    have reg : r.after.regValue .rax = r.before.regValue .rax := regs 0 (by decide)
    intro msb
    rw [Receive.register_view view,reg] at msb
    exact Failed.after_jump inv cut decision (congrArg (·.drivers.nsmRequests) ext) su passive (old msb)

/-- After the input-write CALL returns (0x40337e), a negative result means the attempt recorded the
error. -/
theorem writeCont_field {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40337e) : (s.regValue .rax).msb = true → Failed h := by
  have stages : Pid1Prov.PreparationHistory h := Pid1Prov.preparationHistory_of_source inv src
  obtain ⟨front,r,idle,_,_,f,older,cut,before,decision,on,ran,_,op,stack,_,cont,quiet⟩ :=
    Pid1Prov.lastPrepReturn_of_table inv src (target := 0x40337e) (by decide)
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  have chain : Pid1Prov.PreparationHistory front := fun {p x rest} split =>
    stages (pre := p) (tail := rest ++ r :: idle) (by simp [cut,split])
  cases writeFrameStage_of_table (stages cut) head cont with
  | before _ pcs =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400160,0x400163,0x400166,0x400169,0x40016e],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) pcs)
    exact (absent op.2.2).elim
  | pending _ _ _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have user := on.2
    rw [show r.before.external.task? pid1 = some c.task from Option.get_mem c.present] at user
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user
  | returned solo ip rsp sw =>
    have old := writeRet_field before (beforeSource src cut) chain head cont on ip
    obtain ⟨su,_,_,regs,ext,_,_⟩ := Launch.wrapper_ret_step before solo (.inr (.inl rfl)) ip rsp sw ran
    have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
    obtain ⟨_,view,_⟩ := passive_path (last_segment (e := r) (cut ▸ inv.reached)).2 su passive
    have reg : r.after.regValue .rax = r.before.regValue .rax := regs 0 (by decide)
    intro msb
    rw [Receive.register_view view,reg] at msb
    exact Failed.after_jump inv cut decision (congrArg (·.drivers.nsmRequests) ext) su passive (old msb)

/-- After the input-close CALL returns (0x40340e), its result is 0. -/
theorem closeCont_rax {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40340e) : s.regValue .rax = 0 := by
  have stages : Pid1Prov.PreparationHistory h := Pid1Prov.preparationHistory_of_source inv src
  obtain ⟨front,r,idle,_,_,f,older,cut,before,_,on,ran,_,op,stack,_,cont,quiet⟩ :=
    Pid1Prov.lastPrepReturn_of_table inv src (target := 0x40340e) (by decide)
      ⟨_,Control.activeContext sel.1 sel.2,pc⟩
  have head : (callStack front).head? = some f := by rw [stack]; rfl
  have chain : Pid1Prov.PreparationHistory front := fun {p x rest} split =>
    stages (pre := p) (tail := rest ++ r :: idle) (by simp [cut,split])
  cases Pid1Prov.closeFrameStage_of_table (stages cut) head cont with
  | before _ _ st =>
    have absent := (by decide +kernel : ∀ n ∈ [0x400220,0x400222,0x400224,0x400227,0x40022a,0x40022d,0x400232],
      Qemu.image.byte (0x23000+(n-0x400000)) ≠ 0xc3) _ (List.mem_map_of_mem (f := BitVec.toNat) st.pc)
    exact (absent op.2.2).elim
  | pending _ _ _ pend =>
    obtain ⟨c,_⟩ := pend.call
    have user := on.2
    rw [show r.before.external.task? pid1 = some c.task from Option.get_mem c.present] at user
    simp [Cleanup.phase_of_pending c,Task.Phase.isUser] at user
  | returned solo ip rsp sw =>
    have old := closeRet_rax before (beforeSource src cut) chain head cont on ip
    obtain ⟨su,_,_,regs,_,_,_⟩ := Launch.wrapper_ret_step before solo (.inr (.inr rfl)) ip rsp sw ran
    have passive : ∀ x ∈ idle, parentInstruction x = none := fun x m => (quiet x m).1
    obtain ⟨_,view,_⟩ := passive_path (last_segment (e := r) (cut ▸ inv.reached)).2 su passive
    have reg : r.after.regValue .rax = r.before.regValue .rax := regs 0 (by decide)
    rw [Receive.register_view view,reg]
    exact old

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild
