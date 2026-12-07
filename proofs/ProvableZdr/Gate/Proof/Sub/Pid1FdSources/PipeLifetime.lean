import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputLifetime
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSequence

/-! # The allocation and saved word of each outstanding pipe descriptor -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Pid1OpenSites Sub.Kept PipeSlots ForkHistory

namespace PipeLifetime

/-- The allocation call installed a pipe end in this word. The successful reply
has already published the signed descriptor and restored the wrapper's RET. -/
def Installed (fd : Nat) (which : Launch.Pipe2Which) (writer : Bool) (h : List Edge) (e : Edge) : Prop :=
  ∃ a, ∃ call : KernelData.PendingSyscall e.before.external pid1,
    e.decision = .reply a ∧ e.before.external.pendingSyscall? pid1 = some call ∧
    Engine.syscallNumber call.entry.context = 293 ∧
    (Engine.syscallArguments call.entry.context).arg1 = which.fildes ∧
    [pipeCaller which] <+: callSites h ∧ e.after.regValue .rax = 0 ∧
    2 ≤ fd ∧ fd ≤ 7 ∧ WordAt e.after (which.fildes.toNat + if writer then 4 else 0) fd

def Closed (fd : Nat) (e : Edge) : Prop :=
  ∃ a, ∃ call : KernelData.PendingSyscall e.before.external pid1,
    e.decision = .reply a ∧ e.before.external.pendingSyscall? pid1 = some call ∧
    Engine.syscallNumber call.entry.context = 3 ∧
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = fd

private theorem pipe_reply_of_agreement (agree : SourceAgreement) {h s w a u es fd}
    (inv : Invariant installed h s w) (src : SourceFacts h s) («slots» : Pid1FdsSlots u)
    (step : Engine.step P s (.reply a) = .next u es) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 293)
    (old : ModelOpen.NoPipeAt (pid1FdLedger h) fd)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger (h ++ [⟨s,.reply a,u,es⟩])) fd) :
    ∃ which writer, Installed fd which writer h ⟨s,.reply a,u,es⟩ := by
  have agrees := agree inv src
  obtain ⟨r,v,ran,out,failed | good⟩ := ledger_pipe2 inv src.machine step pending nr agrees
  · exact (live (fun f p hit => (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.slot_nonpipe) old (failed.2 fd) hit)).elim
  · obtain ⟨rfl,rd,wr,id,fr,fw,low,diff,freeW,_,sr,_,_,sw,_,_,keep⟩ := good
    obtain ⟨pc,which,chain,body,_⟩ := pending_allocation inv src call nr
    obtain ⟨c,found,_,buf,flag,_⟩ := body.call
    have same : c = call := Option.some.inj (found.symm.trans pending)
    subst c
    have args := buf ▸ which.fildes_cases
    have flags : (Engine.syscallArguments call.entry.context).arg2.setWidth 32 = OpenFlags.O_CLOEXEC := by
      rw [flag]; rfl
    have seen : ∃ result, (Edge.mk s (.reply a) u es).call = some ⟨pid1,293,Engine.syscallArguments call.entry.context,result⟩ := by
      simp [Edge.call,call.selected,pending,nr]
    obtain ⟨_,obs⟩ := seen
    obtain ⟨r',ran',done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step obs rfl
    have same : r' = r := Except.ok.inj (ran'.symm.trans ran)
    subst r'
    have allowed : (Engine.syscallArguments call.entry.context).arg1.toNat ∈ [0x451080,0x451088,0x451090] := by
      rcases args with eq | eq | eq <;> rw [eq] <;> decide
    obtain ⟨_,tasks,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply
      ProvableZdr.Gate.Proof.Pid1Prov.prepPipeHandler) inv call allowed flags ran
    have beforeTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
    have task : r.kernel.task? pid1 = some call.task := by
      simpa only [KernelData.task?,tasks] using beforeTask
    obtain ⟨ref,returned⟩ := Contracts.Attempt.complete_returns out (fun t hit => by
      cases Option.some.inj (hit.symm.trans task)
      exact ⟨(Cleanup.pid1_signals_quiet inv).not_pending (Option.get_mem call.present),
        Launch.noNotify_of_machineInv src.machine (Option.get_mem call.present)⟩) done
    have zero : u.regValue .rax = 0 := returned ▸ Contracts.Attempt.complete_rax ref.entry 0
    obtain ⟨x,y,pair⟩ := Pid1Prov.forkPair_at_reply inv src.machine «slots» pending nr args flags step zero
    let addr := (Engine.syscallArguments call.entry.context).arg1.toNat
    have len : (Extra.leBytes 4 x).length = 4 := by simp [Extra.leBytes]
    have read : WordAt u addr x := by
      intro j hj
      have byte := pair.words j (by rw [List.length_append]; omega)
      simpa only [List.getElem_append_left hj] using byte
    have write : WordAt u (addr+4) y := by
      intro j hj
      have byte := pair.words (4+j) (by rw [List.length_append,len]; omega)
      have right : (Extra.leBytes 4 x).length ≤ 4+j := by omega
      simpa only [List.getElem_append_right right,len,Nat.add_sub_cancel_left,Nat.add_assoc] using byte
    have lo := pair.range.1
    have hi := pair.range.2
    obtain ⟨_,_,_,_,choice⟩ := pair.tables
    have order := choice.choice.ordered
    by_cases reader : fd = x
    · subst fd
      exact ⟨which,false,a,call,rfl,pending,nr,buf,chain,zero,lo,by omega,
        by simpa [addr,buf] using read⟩
    by_cases writer : fd = y
    · subst fd
      exact ⟨which,true,a,call,rfl,pending,nr,buf,chain,zero,by omega,hi,
        by simpa [addr,buf] using write⟩
    have actual := pair.files fd
    simp only [ite_eq_right writer,ite_eq_right reader] at actual
    obtain ⟨_,hit⟩ := fdReply_of_pipe2 (answers := a) (u := u) (es := es) pending nr
    apply False.elim
    apply live
    rw [pid1FdLedger_snoc_call hit]
    exact fun f p got => (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.noPipe_state) agrees old f p
      ((kernelDescriptorFile?_eq ..).trans (actual.symm.trans got))

private theorem first_pipe_of_agreement (agree : SourceAgreement) {h s w d u es fd}
    (inv : Invariant installed h s w) (src : SourceFacts h s) («slots» : Pid1FdsSlots u)
    (step : Engine.step P s d = .next u es) (old : ModelOpen.NoPipeAt (pid1FdLedger h) fd)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger (h ++ [⟨s,d,u,es⟩])) fd) :
    ∃ which writer, Installed fd which writer h ⟨s,d,u,es⟩ := by
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => rw [pid1FdLedger_snoc_other hit] at live; exact (live old).elim
  | some pair =>
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,pending,known⟩ := Option.bind_eq_some_iff.mp hit
    split at known <;> try contradiction
    rename_i member
    by_cases nr : Engine.syscallNumber call.entry.context = 293
    · exact pipe_reply_of_agreement agree inv src «slots» step pending nr old live
    · apply False.elim
      apply live
      apply ModelOpen.noPipeAt_reply inv src step pending _ (agree inv src) old
      have ne : (Engine.syscallNumber call.entry.context).toNat ≠ 293 :=
        fun eq => nr (BitVec.eq_of_toNat_eq eq)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
      omega

/-- Any pipe end still in the table comes from one of the three allocations.
Its published dword identified the descriptor, and no later reply closed it. -/
theorem origin_of_agreement (agree : SourceAgreement) {h s w fd} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger h) fd) :
    ∃ pre e tail which writer, h = pre ++ e :: tail ∧ Installed fd which writer pre e ∧
      ∀ x ∈ tail, ¬ Closed fd x := by
  let X := fun g (t : KernelState) => Pid1FdsSlots t → ¬ ModelOpen.NoPipeAt (pid1FdLedger g) fd →
    ∃ pre e tail which writer, g = pre ++ e :: tail ∧ Installed fd which writer pre e ∧
      ∀ x ∈ tail, ¬ Closed fd x
  refine SourceFacts.carried (X := X) ?_ ?_ inv src src.machine.fds.1 live
  · intro _ _ _ _ _ alive
    exact (alive (fun _ _ hit => nomatch hit)).elim
  · intro g t v d u es prior old ih step «slots» pending
    let y : Edge := ⟨t,d,u,es⟩
    by_cases was : ModelOpen.NoPipeAt (pid1FdLedger g) fd
    · obtain ⟨which,writer,start⟩ := first_pipe_of_agreement agree prior old «slots» step was pending
      exact ⟨g,y,[],which,writer,rfl,start,fun _ no => nomatch no⟩
    · obtain ⟨pre,e,tail,which,writer,cut,start,held⟩ := ih old.machine.fds.1 was
      refine ⟨pre,e,tail ++ [y],which,writer,by simp [cut,y],start,?_⟩
      intro x mem
      rcases List.mem_append.mp mem with earlier | last
      · exact held x earlier
      · obtain rfl := List.mem_singleton.mp last
        rintro ⟨_,call,dec,atCall,nr,operand⟩
        change d = _ at dec
        subst d
        have free := close_consumed_of_agreement agree prior old step atCall nr
        change ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = fd at operand
        rw [operand] at free
        exact pending (fun f _ hit => by rw [free] at hit; cases hit)

theorem origin (frame : Pid1FdsFrame) {h s w fd} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : ¬ ModelOpen.NoPipeAt (pid1FdLedger h) fd) :
    ∃ pre e tail which writer, h = pre ++ e :: tail ∧ Installed fd which writer pre e ∧
      ∀ x ∈ tail, ¬ Closed fd x :=
  origin_of_agreement (agreesAt frame) inv src live

end PipeLifetime
end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
