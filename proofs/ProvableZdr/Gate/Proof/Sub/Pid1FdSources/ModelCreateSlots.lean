import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenInstall
import ProvableZdr.Gate.Proof.Files.PreLoadCalls
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls

/-! # PID 1's descriptor slots before the model-creating open

Only a completed pipe allocation can introduce a pipe in the descriptor ledger.
The monitor excludes those calls before model creation. The source slot classes then
leave only the model inode as a possible occupant of slot 2 at the creating syscall.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Pid1OpenSites ForkHistory Sub.Kept CallSetup

/-- The given descriptor number is free or names a non-pipe object. -/
def NoPipeAt (L : Ledger) (n : Nat) : Prop :=
  ∀ f p, L n = some f → f.target ≠ .pipe p

private def NoPipe (L : Ledger) : Prop := ∀ n, NoPipeAt L n

private theorem old_pipe {a b : OpenTarget} {p} (kept : TargetKept a b) (pipe : b = .pipe p) : a = .pipe p := by
  subst b
  rcases kept with same | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩
  · exact same.symm
  all_goals cases bad

private abbrev NoPipeKernel (n : Nat) (k : KernelData) := NoPipeAt (kernelDescriptorFile? k pid1) n

variable {n : Nat}

private theorem of_back {k u : KernelData} (back : Pid1OwnSlotsBack k u) (prior : NoPipeKernel n k) :
    NoPipeKernel n u := by
  intro f p held pipe
  obtain ⟨g,slot,_,kept⟩ := back.held held
  exact prior g p slot (old_pipe kept pipe)

private theorem open_choice {k rs req} (choice : Open.Choice k rs req) (prior : NoPipeKernel n k) :
    NoPipeKernel n (Open.effect k rs req choice).kernel := by
  have put {mid : KernelData} (quiet : Quiet k mid) (fd : Nat) (tgt : OpenTarget)
      (nonpipe : ∀ id, tgt ≠ .pipe id) :
      NoPipeKernel n (mid.installOpenFile rs.fileTableId fd
        ⟨tgt,0,Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0)) := by
    intro f p held pipe
    simp only [kernelDescriptorFile?, Option.bind_eq_some_iff] at held
    obtain ⟨t,row,tbl,tab,e,slot,opened⟩ := held
    rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenInstall
      ProvableZdr.Gate.Proof.Extra.ChildTrack.install_source) tab slot opened with
      ⟨old,was,had,got⟩ | ⟨_,_,rfl⟩
    · apply of_back (.of_kept quiet.kept) prior f p _ pipe
      simp only [kernelDescriptorFile?, Option.bind_eq_some_iff]
      exact ⟨t,row,old,was,e,had,got⟩
    · exact nonpipe p pipe
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain ⟨rfl,kind⟩ := Opens.opened_source got
    have np (id) : target ≠ .pipe id := by
      rcases kind with rfl | ⟨_,rfl⟩ <;> nofun
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · exact put (Opens.Quiet.truncate ..) _ _ np
    · exact put (.refl _) _ _ np
  | created res _ _ parent name metadata _ inode _ =>
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    exact put (mid := _) (Quiet.same : Quiet k _) _ (.file _) (fun _ => nofun)
  | failed err why =>
    apply of_back (.of_kept (Quiet.kept ?_)) prior
    cases why <;> first
      | exact Quiet.same
      | exact Quiet.refl _
      | (rename_i stage; cases stage <;> first | exact Quiet.refl _ | exact Opens.Quiet.truncateContents ..)

private theorem open_noPipe {k raw a cpu r} (prior : NoPipeKernel n k)
    (ran : Syscalls.execute k 2 raw a cpu = .ok r) : NoPipeKernel n r.kernel := by
  refine (Walk.dispatch_keeps (Φ := NoPipeKernel n) (post := fun _ => True)
    (handler := Handler.returning fun args => growingStacks (Open.execute (Open.Arguments.decode args)))
    rfl (fun k u handled old => of_back (.of_replied handled.replied) old) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨Installs.retry_fields (P := NoPipeKernel n) (Q := NoPipeKernel n) ?_ ?_ prior inner,trivial⟩
  · intro k sp addr size perm kind old
    exact of_back (.of_kept (Quiet.grow k sp addr size perm kind).kept) old
  · intro ctx l v old one
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect
      (request := (Open.Arguments.decode raw).toRequest) one
    rw [actual]
    exact open_choice choice old

private theorem noPipe_state {L s} (agrees : Agrees L s) (prior : NoPipeAt L n) : NoPipeKernel n s.external := by
  intro f p held pipe
  rw [kernelDescriptorFile?_eq] at held
  cases slot : L n with
  | none => rw [free_descriptor_none (agrees.free n slot)] at held; cases held
  | some g =>
    obtain ⟨f',got,_,kept⟩ := agrees.held n g slot
    obtain rfl := Option.some.inj (got.symm.trans held)
    exact prior g p slot (old_pipe kept pipe)

private theorem slot_nonpipe {L : Ledger} {after : Option OpenFile} {f p}
    (prior : NoPipeAt L n) (same : SlotKept (L n) after) (held : after = some f) :
    f.target ≠ .pipe p := by
  subst after
  cases was : L n with
  | none => rw [was] at same; exact False.elim same
  | some g =>
    rw [was] at same
    exact fun pipe => prior g p was (old_pipe same.2 pipe)

/-- Open, close and socket replies cannot introduce a pipe into an individual slot. -/
theorem noPipeAt_reply {h s w answers u es} {call : KernelData.PendingSyscall s.external pid1}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (pending : s.external.pendingSyscall? pid1 = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,41])
    (agrees : Agrees (pid1FdLedger h) s) (prior : NoPipeAt (pid1FdLedger h) n) :
    NoPipeAt (pid1FdLedger (h ++ [⟨s,.reply answers,u,es⟩])) n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with num | num | num
  · have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq num
    obtain ⟨next,cur,t,tbl,row,tab,r,ran,fin⟩ :=
      fdReply_run inv src.machine step pending (by rw [nr]; decide)
    rw [nr] at ran
    have clean := open_noPipe (noPipe_state agrees prior) ran
    obtain ⟨_,_,_,failed | ⟨fd,f,_,_,installed,exc⟩⟩ :=
      pid1_open_execute cur inv.endpoint.noKvm agrees.noReserved ran
    · rw [next]
      intro f p held pipe
      obtain ⟨g,was,_,tk⟩ := (failed.2.2.trans fin).descriptor_back row tab held
      exact (noPipe_state agrees prior) g p ((kernelDescriptorFile?_eq ..).trans was) (old_pipe tk pipe)
    · obtain ⟨t',row',same,_⟩ := exc.task t row
      obtain ⟨tbl',tab',_⟩ := exc.table t tbl row tab
      rw [next]
      intro g p held pipe
      obtain ⟨before,was,_,tk⟩ := fin.descriptor_back (s := {s with external := r.kernel})
        row' (same.symm ▸ tab') held
      exact clean before p ((kernelDescriptorFile?_eq ..).trans was) (old_pipe tk pipe)
  · obtain ⟨_,_,_,_,failed | freed⟩ :=
      ledger_close inv src.machine step pending (BitVec.eq_of_toNat_eq num) agrees
    · exact fun f p held => slot_nonpipe prior (failed.2.2 n) held
    · intro f p held
      by_cases same : n = ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      · subst n; rw [freed.2.2.1] at held; cases held
      · exact slot_nonpipe prior (freed.2.2.2 n same) held
  · obtain ⟨_,_,_,_,failed | ⟨fd,g,id,_,_,atFd,target,keep⟩⟩ :=
      ledger_socket inv src.machine step pending (BitVec.eq_of_toNat_eq num) agrees
    · exact fun f p held => slot_nonpipe prior (failed.2 n) held
    · intro f p held
      by_cases eq : n = fd
      · subst n
        obtain rfl := Option.some.inj (atFd.symm.trans held)
        rw [target]
        nofun
      · exact slot_nonpipe prior (keep n eq) held

private def NoPipeCall (h : List Edge) : Prop :=
  ∀ e ∈ h, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 293

private theorem ledger_noPipe_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : NoPipeCall h → NoPipe (pid1FdLedger h) := by
  apply SourceFacts.carried (X := fun h _ => NoPipeCall h → NoPipe (pid1FdLedger h)) _ _ inv src
  · intro _ _ _ _ _ n f p held
    cases held
  · intro h s w d u es inv src ih step missing
    let e : Edge := ⟨s,d,u,es⟩
    have prior := ih (fun x mem => missing x (List.mem_append_left [e] mem))
    cases edge : fdReply e with
    | none => rw [pid1FdLedger_snoc_other edge]; exact prior
    | some pair =>
      obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step edge
      change fdReply ⟨s,.reply a,u,es⟩ = some pair at edge
      simp only [fdReply] at edge
      split at edge <;> try contradiction
      rename_i cur
      obtain ⟨call,pending,listed⟩ := Option.bind_eq_some_iff.mp edge
      split at listed <;> try contradiction
      rename_i possible
      have observe : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat := by
        simp [e,Edge.call,cur,pending]
      obtain ⟨c,hit,owner,number⟩ := observe
      have notPipe := missing e (List.mem_append_right _ (List.mem_singleton_self _)) c hit owner
      exact fun n => noPipeAt_reply inv src step pending (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at possible ⊢; omega)
        (agree inv src) (prior n)

private theorem no_pipe2_before_create {h s w} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP = 0x4003b0) :
    ∀ e ∈ h, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 293 := by
  obtain ⟨kw,keys,phase⟩ := inv.endpoint.memory.createOpen on pc
  intro e mem c call parent pipe
  obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
  have priorValid : (monAt installed (pre ++ [e])).valid = true := by
    cases tail with
    | nil => exact cut ▸ inv.endpoint.monitor
    | cons next rest =>
      have path : h = (pre ++ [e]) ++ next :: rest := by simpa using cut
      obtain ⟨v,after⟩ := inv.prefix (pre ++ [e]).length next (by simp [path])
      simpa only [path,List.take_append_length] using after.endpoint.monitor
  have entered := Files.observed_attempt_call_post installed (monAt installed pre) e
    (Contracts.Attempt.monitor_inv installed (history pre)) call parent (.inr (.inl pipe))
    (by simpa [monAt,history,monitor,List.foldl_append] using priorValid)
  have late : Files.PostLaunch (monAt installed (pre ++ [e])).session.phase := by
    simpa [monAt,history,monitor,List.foldl_append,Files.PostLaunchMonitor] using entered
  have last := Files.post_launch_append installed (pre ++ [e]) tail late
  rw [List.append_assoc,List.singleton_append,← cut,phase] at last
  exact last

/-- Before the model-creating open, no PID-1 descriptor can target a pipe. -/
theorem noPipe_at_create_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4003b0) :
    ∀ n f p, descriptorFile? s pid1 n = some f → f.target ≠ .pipe p := by
  intro n f p held
  exact noPipe_state (agree inv src) (ledger_noPipe_of_agreement agree inv src (no_pipe2_before_create inv on pc) n)
    f p ((kernelDescriptorFile?_eq ..).trans held)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
