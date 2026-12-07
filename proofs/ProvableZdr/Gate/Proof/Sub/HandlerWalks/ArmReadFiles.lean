import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadDescriptors
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadPeers

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs Sub.Kept Sub.Pid1OpenSites Contracts CallSetup

set_option maxRecDepth 16000

private abbrev ArmCaller (h : List Edge) : Prop :=
  ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h

private theorem read_pc : ∀ z ∈ Coverage.syscallRows, z.2 = 0 → z.1 = 0x4000ce := by decide

private theorem armReplyFile {h : List Edge} (marker : ReaderAtPrefix h 0x4038b9 0x451090)
    (output : ReaderAtPrefix h 0x403910 0x451088) {s w answers u es c} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 0)
    (site : ArmCaller h) : ∃ f id, (Edge.mk s (.reply answers) u es).callFile c = some f ∧ f.target = .pipe id := by
  obtain ⟨ref, _, num, args, _⟩ := Attempt.call_reply rfl call
  obtain ⟨found, pending⟩ := Attempt.ref_task ref
  have got : s.external.task? pid1 = some ref.task := who ▸ found
  have carries : Coverage.Carries ref.task.phase ref.entry := .inl pending.1
  obtain ⟨pc, rip, regs, _⟩ := Sub.Pid1Stack.measured_of_carries parts.machine got carries
  have ip : (Pid1Prov.savedIssueContext ref.entry).RIP = pc := by
    change ref.entry.returnPoint.rip - 2 = pc
    rw [rip]
    exact BitVec.add_sub_cancel pc 2
  have pcRead := read_pc _ regs.row (num.symm.trans nr)
  obtain ⟨f,id,fd,target⟩ := armRead_descriptor_of_archivedLookups marker output inv parts past
    (ctx := Pid1Prov.savedIssueContext ref.entry) (.inr ⟨_,_,got,carries,rfl⟩) (by rw [ip]; exact pcRead) site
  refine ⟨f,id,?_,target⟩
  change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f
  rw [who,args]
  exact fd

/-- A blocked PID-1 read from any of the three measured callers retains a pipe read wait. -/
theorem armWait_of_history {h : List Edge} (marker : ReaderAtPrefix h 0x4038b9 0x451090)
    (output : ReaderAtPrefix h 0x403910 0x451088) {s w} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) {t en wait}
    (site : ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : Engine.syscallNumber en.context = 0) : ∃ file, ChildFds.PipeReadOf wait file := by
  let waits (h : List Edge) (s : KernelState) := ∀ {t en wait}, ArmCaller h →
    s.external.task? pid1 = some t → t.phase = .blocked en wait → Engine.syscallNumber en.context = 0 →
    ∃ file, ChildFds.PipeReadOf wait file
  have trace {h s w} (marker : ReaderAtPrefix h 0x4038b9 0x451090)
      (output : ReaderAtPrefix h 0x403910 0x451088) (inv : Invariant installed h s w)
      (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
      Sub.MTruncate.InitSig.InitSignalsEmpty s ∧ waits h s := by
    induction inv.reached generalizing w with
    | boot ok loaded =>
      refine ⟨Sub.MTruncate.InitSig.boot ok loaded,?_⟩
      intro t en wait site found phase nr
      obtain ⟨task,lookup,user⟩ := (boot_pid1_process loaded).2
      cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at user
      contradiction
    | @snoc h s d u es reach step ih =>
      let e := Edge.mk s d u es
      obtain ⟨cursor, arch⟩ := inv.prefix h.length e (by simp [e])
      have source : Invariant installed h s cursor := by simpa [e] using arch
      have parts := past (pre := h) (x := e) (tail := []) rfl
      have earlier : ∀ {p x t}, h = p ++ x :: t → Parts p x.before := fun {p x t} cut =>
        past (pre := p) (x := x) (tail := t ++ [e]) (by rw [cut]; simp [e])
      have sub : h <+: h ++ [e] := ⟨[e], rfl⟩
      have markerBefore : ReaderAtPrefix h 0x4038b9 0x451090 := marker.prefix sub
      have outputBefore : ReaderAtPrefix h 0x403910 0x451088 := output.prefix sub
      obtain ⟨empty,priorWait⟩ := ih markerBefore outputBefore source earlier
      refine ⟨Sub.MTruncate.InitSig.step source parts.machine empty step,?_⟩
      intro t en wait site found phase nr
      have back (keep : stackChange e = .keep) : ArmCaller h := by
        change ArmCaller (h ++ [e]) at site
        simpa only [ArmCaller,callSites,callStack_snoc,keep,adjustStack] using site
      by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
      · obtain ⟨c,call,pid,zero⟩ := observed
        cases d with
        | reply a =>
          have oldSite := back (by simp [e,stackChange])
          obtain ⟨f,id,file,kind⟩ := armReplyFile markerBefore outputBefore source parts earlier call pid zero oldSite
          exact armReplyWait source parts.machine step call pid zero file kind found phase
        | resume tid a =>
          obtain ⟨who,prior,entry,old,lookup,blocked,num,_,_⟩ := Attempt.call_resume rfl call
          cases who.symm.trans pid
          have oldSite := back (by simp [e,stackChange])
          have read : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans zero)
          obtain ⟨file,pipe⟩ := priorWait oldSite lookup blocked read
          exact ⟨file,armRetryWait parts.machine step lookup blocked pipe found phase⟩
        | _ => cases call
      · obtain ⟨task,lookup,old⟩ := armReadPeerWait source parts.machine empty step found phase nr
            (fun c seen who zero => observed ⟨c,seen,who,zero⟩)
        have idle : ¬Control.selected s := by
          rintro ⟨_,user⟩
          simp [lookup,old,Task.Phase.isUser] at user
        have keep : stackChange e = .keep := by cases d <;> simp [e,stackChange,idle]
        exact priorWait (back keep) lookup old nr

  exact (trace marker output inv past).2 site found phase nr

/-- The three reads use a pipe. A retry resolves the retained open description in the source
kernel. The state and all prefix witnesses come from the caller's archive of `Kept.Parts`. -/
theorem armReadFiles_of_prefixLookups {h : List Edge} (marker : ReaderAtPrefix h 0x4038b9 0x451090)
    (output : ReaderAtPrefix h 0x403910 0x451088) {w c f} {e : Edge} (inv : Invariant installed h e.before w)
    (parts : Parts h e.before) (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 0) (got : e.callFile c = some f)
    (site : ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h) :
    installed.vsock.peer e.before f ≠ some (3,5000) := by
  obtain ⟨s,d,u,es⟩ := e
  cases d with
  | reply a =>
    obtain ⟨g,id,file,kind⟩ := armReplyFile marker output inv parts past call who nr site
    cases Option.some.inj (file.symm.trans got)
    simp [installed, vsockAPI, kind, KernelData.socketForTarget?, bind, Option.bind]
  | resume tid a =>
    obtain ⟨pid,task,entry,wait,found,phase,num,_,_⟩ := Attempt.call_resume rfl call
    cases pid.symm.trans who
    obtain ⟨file,pipe⟩ := armWait_of_history marker output inv past site found phase (BitVec.eq_of_toNat_eq (num.symm.trans nr))
    obtain ⟨_,facts⟩ := parts.machine.procs
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
      (pid1,task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    have valid : s.external.taskWaitValid wait = true := by
      simpa only [phase] using (Bool.and_eq_true_iff.mp row).2
    have retained : wait.references.head?.bind s.external.openFiles.openFiles.get? = some f := by
      simpa only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some] using got
    have tgt : (s.external.openFiles.openFiles.get? file).any
        (fun opened => opened.target.testPipe matches .is _) = true := by
      rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact valid
      · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1
    have hit : s.external.openFiles.openFiles.get? file = some f := by
      rcases pipe with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact retained
    rw [hit] at tgt
    simp only [Option.any_some] at tgt
    cases kind : f.target <;> simp [kind,OpenTarget.testPipe] at tgt
    simp [installed,vsockAPI,kind,KernelData.socketForTarget?,bind,Option.bind]
  | _ => cases call

theorem armWait {h : List Edge} (frame : Pid1FdsFrame) (marker : ReaderAtPrefix h 0x4038b9 0x451090)
    (output : ReaderAtPrefix h 0x403910 0x451088) {s w} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) {t en wait}
    (site : ∃ caller ∈ [0x4038d7,0x403954,0x405781], [caller] <+: callSites h)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked en wait)
    (nr : Engine.syscallNumber en.context = 0) : ∃ file, ChildFds.PipeReadOf wait file :=
  armWait_of_history marker output inv past site found phase nr

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
