import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ModelReadStatus
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Syscalls Syscalls.Files Sub.Pid1OpenSites Sub.Pid1FdSources ForkHistory Sub.Kept CallSetup

/-- Status of a model-file description in PID 1's slot 2. -/
def Holds (slot : Option OpenFile) : Prop :=
  ∀ f, slot = some f → f.target = .file 7 → f.status = 0x8001

private theorem previous {a b : OpenTarget} (kept : TargetKept a b) (file : b = .file 7) :
    a = .file 7 :=
  (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelSlotHistory
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.old_model) kept file

theorem carry {a b : Option OpenFile} (old : Holds a) (same : SlotKept a b) : Holds b := by
  rintro f rfl file
  cases was : a with
  | none => rw [was] at same; contradiction
  | some g => rw [was] at same; exact same.1.trans (old _ was (previous same.2 file))

private abbrev Kernel (k : KernelData) := Holds (kernelDescriptorFile? k pid1 2)

private theorem of_back {k u : KernelData} (back : Pid1OwnSlotsBack k u) (old : Kernel k) : Kernel u := by
  intro f held file
  obtain ⟨g,got,st,kt⟩ := back.held held
  exact st.trans (old g got (previous kt file))

private theorem choice_status {k rs req} (choice : Open.Choice k rs req)
    (flags : Open.openStatus req.flags = 0x8001) (old : Kernel k) :
    Kernel (Open.effect k rs req choice).kernel := by
  have put {mid : KernelData} (quiet : Quiet k mid) (fd : Nat) (tgt : OpenTarget) :
      Kernel (mid.installOpenFile rs.fileTableId fd
        ⟨tgt,0,Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0)) := by
    intro f held file
    simp only [kernelDescriptorFile?,Option.bind_eq_some_iff] at held
    obtain ⟨t,row,tbl,tab,e,slot,opened⟩ := held
    rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenInstall
      ProvableZdr.Gate.Proof.Extra.ChildTrack.install_source) tab slot opened with
      ⟨prior,was,had,got⟩ | ⟨_,_,rfl⟩
    · apply of_back (.of_kept quiet.kept) old f _ file
      simp only [kernelDescriptorFile?,Option.bind_eq_some_iff]
      exact ⟨t,row,prior,was,e,had,got⟩
    · exact flags
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain ⟨rfl,_⟩ := Opens.opened_source got
    simp only [Open.effect,Files.truncate_on_open_eq]
    split
    · exact put (Opens.Quiet.truncate ..) _ _
    · exact put (.refl _) _ _
  | created res _ _ parent name metadata _ inode _ =>
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    exact put (mid := _) (Quiet.same : Quiet k _) _ (.file _)
  | failed err why =>
    apply of_back (.of_kept (Quiet.kept ?_)) old
    cases why <;> first
      | exact Quiet.same
      | exact Quiet.refl _
      | (rename_i stage; cases stage <;> first | exact Quiet.refl _ | exact Opens.Quiet.truncateContents ..)

private theorem model_open {k raw a cpu r} (old : Kernel k) (flags : raw.arg2.toNat ∈ [0x800c1,0x80201])
    (ran : Syscalls.execute k 2 raw a cpu = .ok r) : Kernel r.kernel := by
  have st : Open.openStatus (Open.Arguments.decode raw).toRequest.flags = 0x8001 := by
    rcases List.mem_cons.mp flags with first | second
    · change raw.arg2.toNat = (0x800c1 : BitVec 64).toNat at first
      have eq := BitVec.eq_of_toNat_eq first
      rcases raw with ⟨a,b,c,d,e,f⟩
      change b = _ at eq
      subst b
      change Open.openStatus (Open.Arguments.mk 0 0x800c1 0).toRequest.flags = 0x8001
      decide +kernel
    · have eq := BitVec.eq_of_toNat_eq (show raw.arg2.toNat = (0x80201 : BitVec 64).toNat from List.mem_singleton.mp second)
      rcases raw with ⟨a,b,c,d,e,f⟩
      change b = _ at eq
      subst b
      change Open.openStatus (Open.Arguments.mk 0 0x80201 0).toRequest.flags = 0x8001
      decide +kernel
  refine (Walk.dispatch_keeps (Φ := Kernel) (post := fun _ => True)
    (handler := Handler.returning fun args => growingStacks (Open.execute (Open.Arguments.decode args)))
    rfl (fun k u handled prior => of_back (.of_replied handled.replied) prior) (fun body => ?_) ran).1
  obtain ⟨_,inner,_⟩ := Walk.returning_run body
  refine ⟨Installs.retry_fields (P := Kernel) (Q := Kernel) ?_ ?_ old inner,trivial⟩
  · intro k sp addr size perm kind prior
    exact of_back (.of_kept (Quiet.grow k sp addr size perm kind).kept) prior
  · intro ctx l v prior one
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect
      (request := (Open.Arguments.decode raw).toRequest) one
    rw [actual]
    exact choice_status choice st prior


private theorem toKernel {L s} (agree : Agrees L s) (old : Holds (L 2)) : Kernel s.external := by
  intro f held file
  rw [kernelDescriptorFile?_eq] at held
  cases slot : L 2 with
  | none => rw [free_descriptor_none (agree.free 2 slot)] at held; contradiction
  | some g =>
    obtain ⟨f',got,st,tgt⟩ := agree.held 2 g slot
    obtain rfl := Option.some.inj (got.symm.trans held)
    exact st.trans (old g slot (previous tgt file))

private theorem modelOpenEdge {h s w ans u es} {call : KernelData.PendingSyscall s.external pid1}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply ans) = .next u es) (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 2)
    (flags : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1,0x80201])
    (agree : Agrees (pid1FdLedger h) s) (old : Holds (pid1FdLedger h 2)) :
    Holds (pid1FdLedger (h ++ [⟨s,.reply ans,u,es⟩]) 2) := by
  obtain ⟨next,cur,t,tbl,row,tab,r,ran,fin⟩ := fdReply_run inv src.machine step pending (by rw [nr]; decide)
  rw [nr] at ran
  have kept := model_open (toKernel agree old) flags ran
  obtain ⟨_,_,_,failed | ⟨fd,f,_,_,installed,except⟩⟩ := pid1_open_execute cur inv.endpoint.noKvm agree.noReserved ran
  · rw [next]
    intro f held file
    obtain ⟨g,was,st,tk⟩ := (failed.2.2.trans fin).descriptor_back row tab held
    exact st.trans (toKernel agree old g ((kernelDescriptorFile?_eq ..).trans was) (previous tk file))
  · obtain ⟨t',row',table',_⟩ := except.task t row
    obtain ⟨tbl',tab',_⟩ := except.table t tbl row tab
    rw [next]
    intro g held file
    obtain ⟨f',was,st,tk⟩ := fin.descriptor_back (s := {s with external := r.kernel}) row' (table'.symm ▸ tab') held
    exact st.trans (kept f' ((kernelDescriptorFile?_eq ..).trans was) (previous tk file))

/-- Closing a slot or installing a socket or pipe cannot make a model
description readable. Both model-open flags install status 0x8001. -/
theorem reply {h s w ans u es} {call : KernelData.PendingSyscall s.external pid1}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply ans) = .next u es) (pending : s.external.pendingSyscall? pid1 = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,41,293])
    (agree : Agrees (pid1FdLedger h) s)
    (boot : Engine.syscallNumber call.entry.context = 2 →
      (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1,0x80201] → Pid1SlotFree s 0)
    (old : Holds (pid1FdLedger h 2)) : Holds (pid1FdLedger (h ++ [⟨s,.reply ans,u,es⟩]) 2) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq n
    by_cases flags : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1,0x80201]
    · exact modelOpenEdge inv src step pending nr flags agree old
    obtain ⟨_,_,_,_,⟨_,keep⟩ | ⟨fd,f,value,low,_,keep⟩⟩ := ledger_open inv src.machine step pending nr agree
    · exact carry old (keep 2)
    · apply carry old (keep 2 ?_)
      rintro rfl
      have zero := ledgerNone_of_descriptor agree (free_descriptor_none (boot nr flags))
      have held := low.2 0 (by decide)
      rw [zero] at held
      contradiction
  · obtain ⟨_,_,_,_,failed | freed⟩ := ledger_close inv src.machine step pending (BitVec.eq_of_toNat_eq n) agree
    · exact carry old (failed.2.2 2)
    · by_cases eq : 2 = ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      · intro f got
        rw [eq,freed.2.2.1] at got
        contradiction
      · exact carry old (freed.2.2.2 2 eq)
  · obtain ⟨_,_,_,_,failed | ⟨fd,g,id,_,_,slot,socket,keep⟩⟩ :=
      ledger_socket inv src.machine step pending (BitVec.eq_of_toNat_eq n) agree
    · exact carry old (failed.2 2)
    · by_cases eq : 2 = fd
      · intro f found model
        rw [eq,slot] at found
        cases found
        rw [model] at socket
        contradiction
      · exact carry old (keep 2 eq)
  · obtain ⟨_,_,_,_,failed | ⟨_,rd,wr,id,gr,gw,_,_,_,_,hr,tr,_,hw,tw,_,keep⟩⟩ :=
      ledger_pipe2 inv src.machine step pending (BitVec.eq_of_toNat_eq n) agree
    · exact carry old (failed.2 2)
    · by_cases read : 2 = rd
      · intro f got file
        rw [read,hr] at got
        cases got
        rw [file] at tr
        contradiction
      by_cases write : 2 = wr
      · intro f got file
        rw [write,hw] at got
        cases got
        rw [file] at tw
        contradiction
      exact carry old (keep 2 read write)


theorem of_history {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (agreement : ∀ {g t v}, Invariant installed g t v → SourceFacts g t → Agrees (pid1FdLedger g) t)
    (free : ∀ {g t v}, Invariant installed g t v → SourceFacts g t →
      ∀ call : KernelData.PendingSyscall t.external pid1, Engine.syscallNumber call.entry.context = 2 →
      (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1,0x80201] → Pid1SlotFree t 0) :
    Holds (descriptorFile? s pid1 2) := by
  have carried : Holds (pid1FdLedger h 2) := by
    apply SourceFacts.carried (X := fun g _ => Holds (pid1FdLedger g 2)) _ _ inv src
    · intro _ _ _ _ f slot
      cases slot
    · intro g t v d u es prior facts ih step
      cases hit : fdReply ⟨t,d,u,es⟩ with
      | none => simpa only [pid1FdLedger_snoc_other hit] using ih
      | some lookup =>
        obtain ⟨⟨ans,rfl⟩,_⟩ := fdReply_facts prior facts.machine step hit
        simp only [fdReply] at hit
        split at hit <;> try contradiction
        obtain ⟨call,pending,known⟩ := Option.bind_eq_some_iff.mp hit
        split at known <;> try contradiction
        exact reply prior facts step pending (by assumption) (agreement prior facts) (free prior facts call) ih
  intro f held
  exact toKernel (agreement inv src) carried f ((kernelDescriptorFile?_eq ..).trans held)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ModelReadStatus
