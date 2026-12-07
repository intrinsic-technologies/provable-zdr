import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketCreate

/-! The heartbeat forwards the return value of socket(2). A successful socket
places that value's description in the returned descriptor table. This fact
uses the actual allocation, including its failure paths. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Machine LinuxUser.Syscalls.Files ForkHistory Transfers
open Sub.Pid1FdSources Sub.Pid1OpenSites Sub.Kept CallSetup Census

private def SocketResult (s : KernelState) (k : KernelData) (v : BitVec 64) : Prop :=
  (v.setWidth 32).msb = true ∨ ∃ fd id status, v = BitVec.ofNat 64 fd ∧
    descriptorFile? {s with external := k} pid1 fd = some ⟨.socket id, 0, status⟩

private theorem socket_result_body (s : KernelState) (args : Socket.Create.Arguments) {ctx last : Context} {v}
    (current : ctx.kernel.current = some pid1)
    (ran : (Socket.Create.execute args).run ctx = .ok (v,last)) : SocketResult s last.kernel v := by
  unfold Socket.Create.execute at ran
  split at ran
  · cases ran; exact .inl (errno_result_low32_msb _)
  · obtain ⟨created,c1,made,rest⟩ := run_bind_ok ran
    have first := Installs.Reads.sockCreate args made
    cases created with
    | error e => cases rest; exact .inl (errno_result_low32_msb _)
    | ok sock =>
      dsimp only at rest
      obtain ⟨tab,c2,table,afterTable⟩ := run_bind_ok rest
      obtain ⟨rfl,tabled⟩ := run_getFileTable table
      obtain ⟨_,c3,limits,afterLimit⟩ := run_bind_ok afterTable
      have eq3 := (Walk.Reads.limit _ limits).trans first
      obtain ⟨_,c4,get,afterGet⟩ := run_bind_ok afterLimit
      cases get
      obtain ⟨choice,c5,choose,afterChoice⟩ := run_bind_ok afterGet
      have eq5 := (Walk.Reads.reservation _ _ _ _ choose).trans eq3
      cases choice with
      | failed failure => cases afterChoice; exact .inl (errno_result_low32_msb _)
      | reserved res =>
        obtain ⟨t,c6,atT,afterTask⟩ := run_bind_ok afterChoice
        obtain ⟨same6,caller⟩ := run_getCurrentTask atT
        subst c6
        have selected : c5.kernel.current = some pid1 := by rw [eq5]; exact current
        have row : c5.kernel.task? pid1 = some t := by simpa [KernelData.currentTask?,selected] using caller
        have origTable : c5.kernel.fileTable? t.fileTable = some tab := by
          have tabAt : c5.kernel.currentFileTable? = some tab := by rw [eq5, ← first]; exact tabled
          simpa [KernelData.currentFileTable?,caller] using tabAt
        obtain ⟨_,c7,checked,afterCheck⟩ := run_bind_ok afterTask
        have eq7 : c7.kernel = c5.kernel := Walk.Reads.discard Installs.Reads.fileAllocError checked
        rw [← eq7] at row origTable
        obtain ⟨_,c8,get2,afterGet2⟩ := run_bind_ok afterCheck
        cases get2
        -- lean-x86: the allocation's pair `let` is projections, so there is no match to split.
        first
          | (split at afterGet2; rename_i id sockets _)
          | (generalize (c7.kernel.sockets.allocate {protocolState := sock.protocolState, inodeOwner := some (t.credentials.fsuid, t.credentials.fsgid), shutdown := sock.shutdown}) = alloc at afterGet2
             obtain ⟨id,sockets⟩ := alloc
             dsimp only at afterGet2)
        obtain ⟨_,c9,placed,done_⟩ := run_bind_ok afterGet2
        cases done_
        cases placed
        refine .inr ⟨res.descriptor,id,args.status,rfl,?_⟩
        rw [descriptorFile?_installed s ({c7.kernel with sockets} : KernelData) row origTable, if_pos rfl]

private theorem socket_result {s : KernelState} {raw answers cpu r}
    (current : s.external.current = some pid1) (noKvm : VM.NoKvm s.external)
    (ran : Syscalls.execute s.external 41 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ SocketResult s r.kernel v := by
  let args := Socket.Create.Arguments.decode raw
  obtain ⟨v,last,space,post,body,out,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Socket.Create.execute (.decode a)) rfl ran
  have clean : VM.NoKvm last.kernel := by
    apply Installs.socket_preserves VM.NoKvm _ _ args noKvm body
    · intro k table fd old
      exact ⟨old.files,old.vms⟩
    · intro k owner fd sockets id status flag old
      refine ⟨?_,old.vms⟩
      intro n file hit driver
      rw [openFiles_installOpenFile] at hit
      split at hit
      · cases hit; intro bad; cases bad
      · exact old.files _ _ hit driver
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact ⟨v,out, eq ▸ socket_result_body s args current body⟩


private theorem socket_number {s : KernelState} («slots» : Pid1FdsSlots s) {f fd id}
    (opened : descriptorFile? s pid1 fd = some f) (kind : f.target = .socket id) :
    fd < 8 ∧ fd ≠ 2 := by
  constructor
  · apply Nat.lt_of_not_ge
    intro high
    rw [«slots».2.2.2.2.2.2.2.2 fd high] at opened
    cases opened
  · rintro rfl
    rcases «slots».2.2.1 with empty | ⟨g,got,model | ⟨p,pipe⟩⟩
    · rw [opened] at empty; cases empty
    · cases Option.some.inj (opened.symm.trans got)
      rw [kind] at model; cases model
    · cases Option.some.inj (opened.symm.trans got)
      rw [kind] at pipe; cases pipe

private theorem socket_reply_number {h s w u es answers ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (after : MachineInv u)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 41) (step : Engine.step P s (.reply answers) = .next u es)
    (shown : Control.scrubContext u = some ctx) : ((ctx.get .rax).setWidth 32).toNat ≠ 2 := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  rcases Coverage.reply_cases src.machine.seccomp step with ⟨idle, _⟩ | ⟨tid,current,branches⟩
  · rw [cur] at idle; cases idle
  · obtain rfl : pid1 = tid := Option.some.inj (cur.symm.trans current)
    rcases branches with ⟨other,r,otherPending,ran,done_⟩ | ⟨t,_,_,got,ph,_,_⟩ |
      ⟨t,_,got,ph,_,_⟩ | ⟨t,_,_,_,got,ph,_,_⟩
    · obtain rfl : call = other := Option.some.inj (pending.symm.trans otherPending)
      obtain ⟨handled,_⟩ := ChildCases.handlerKept inv src.machine pending ran
      have frame : Pid1FdsEq r.kernel u.external :=
        (Pid1FdsEq.TablesOpenEq.completeSyscall handled.2.1 handled.2.2 done_).toPid1FdsEq
      rw [nr] at ran
      obtain ⟨v,out,result⟩ := socket_result cur inv.endpoint.noKvm ran
      obtain ⟨returned,_,context⟩ := reply_shown handled.2.1 out done_
      rw [context _ shown,complete_rax]
      rcases result with neg | ⟨fd,id,status,rfl,placed⟩
      · intro two
        have eq : v.setWidth 32 = 2 := BitVec.eq_of_toNat_eq two
        rw [eq] at neg; cases neg
      · obtain ⟨g,got,_,kind⟩ := Pid1FdsEq.descriptor_forth (s := {s with external := r.kernel}) frame placed
        have sock : g.target = .socket id := kind.eq ⟨fun _ => nofun, fun _ => nofun, fun _ => nofun⟩
        obtain ⟨bound,ne⟩ := socket_number (fd := fd) after.fds.1 got sock
        have small : fd < 2^32 := Nat.lt_trans bound (by decide : 8 < 2^32)
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using ne
    all_goals cases Option.some.inj (got.symm.trans found); rw [ph] at phase; cases phase

/-- The value returned to PID 1's socket wrapper cannot designate the checkpoint slot. -/
theorem socket_ret_ne_two {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4001dc) : ((s.regValue .rax).setWidth 32).toNat ≠ 2 := by
  obtain ⟨pre,e,tail,task,en,v,split,_,found,carries,cap,shown,_⟩ := setter_return inv src sel
    (by rw [pc]; decide +kernel)
  have source := src.earlier split
  obtain ⟨_,prior⟩ := inv_at inv split
  obtain ⟨row,ret⟩ := complete_row source.machine found carries v
  have atRet : (en.complete v).RIP.toNat = 0x4001dc := by rw [← cap]; exact pc
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x4001da := by omega
  rw [issue] at row
  have n := row_number row (m := 41) (by decide +kernel)
  have listed : (Engine.syscallNumber en.context).toNat ∈ [2,3,41,293] := by rw [n]; decide
  have calls := fdCallsAt prior source
  have step := step_at inv split
  obtain ⟨_,rep⟩ := fdReply_of_complete source.machine calls step found carries listed shown
  have ph : task.phase = .syscall en := by
    rcases carries with ph | ⟨wait,ph⟩ | ⟨code,ph⟩
    · exact ph
    · exact (calls.notBlocked task en wait found ph listed).elim
    · exact (source.machine.pid1Ctx.not_interrupted found ph).elim
  have cur := calls.current task en found ph listed
  obtain ⟨call, pending, _, enEq⟩ := pendingSyscall?_of cur found ph
  have after : MachineInv e.after := by
    obtain ⟨_,path⟩ := last_segment (split ▸ inv.reached)
    cases tail with
    | nil => cases path; exact src.machine
    | cons x rest =>
      have st : e.after = x.before := by cases path; rfl
      have cut : h = (pre ++ [e]) ++ x :: rest := by simp [split]
      exact st ▸ (src.earlier cut).machine
  obtain ⟨answers,decision⟩ : ∃ a, e.decision = .reply a := by
    cases d : e.decision <;> simp [fdReply,d] at rep ⊢
  rw [decision] at step
  exact socket_reply_number prior source after call pending (enEq ▸ BitVec.eq_of_toNat_eq n) step shown

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
