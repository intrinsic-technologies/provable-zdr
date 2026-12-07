import ProvableZdr.Gate.Contracts.Wire.WritePendingDelay
import ProvableZdr.Gate.Contracts.Wire.WriteWrapperPeers
import ProvableZdr.Gate.Contracts.CallSetup.WrapperEntryPush

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup Contracts.Reply LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- Reconstruct the first reply's complete wrapper path from the current
reservation. Both the issuing SYSCALL and the CALL belong to this history,
including when a child was outstanding during the register-only prologue. -/
theorem first_write_path_at {X : List Edge → KernelState → Prop} {h r w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h r w) (mi : MachineInv r)
    (p : PendingSend installed h ⟨r,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (call : (Edge.mk r (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (archived : ∀ {g : List Edge} {e : Edge} {tail}, h = g ++ e :: tail → X g e.before)
    (machine : ∀ {h s w}, Invariant installed h s w → X h s → MachineInv s)
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame),
      Invariant installed h e.before w → X h e.before → Engine.step P e.before e.decision = .next e.after e.events →
      outstandingChild h ≠ none → Control.scrubContext e.before = some ctx → WrapperPeer f e)
    (introduces : ∀ {entry before issue delay}, EntryInterval h entry before issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2)
    (reply : ∀ {h s w a u es entry}, Invariant installed h s w → X h s → MachineInv s →
      Engine.step P s (.reply a) = .next u es → ¬SelectedPending u.external pid1 entry)
    (resume : ∀ {h s w tid a u es entry}, Invariant installed h s w → X h s → MachineInv s →
      Engine.step P s (.resume tid a) = .next u es → SelectedPending u.external pid1 entry →
      s.external.current = some pid1) : Nonempty (ReadyWritePath h pre issued) := by
  obtain ⟨caller,number⟩ : ∃ c : KernelData.PendingSyscall r.external pid1,
      (Engine.syscallNumber c.entry.context).toNat = 1 := by
    rw [← pid]
    obtain ⟨ref,_,number,_,_⟩ := Contracts.Attempt.call_reply rfl call
    exact ⟨ref,number.symm.trans nr⟩
  obtain ⟨found,ph,selected⟩ := Contracts.Attempt.ref_task caller
  have held : SavedEntry r caller.entry := ⟨caller.task,found,.inl ph⟩
  obtain ⟨before,issue,delay,span⟩ := entry_interval inv.reached held
  obtain ⟨pc,record,ret⟩ := introduces span
  have endPC := measured_write_return mi.pid1Ctx held number
  have ip : pc = (0x40016e : BitVec 64) := by
    have eq := congrArg (fun x : BitVec 64 => x - 2) (ret.symm.trans endPC)
    simpa [BitVec.add_sub_cancel] using eq
  have atSys : parentInstruction issue = some writePrelude.issue := by rw [record,ip]; rfl
  have output_writes {site : Site} {kind} (owner : site.output = some kind) : site.writes := by
    cases site <;> simp_all [Site.output,Site.writes]
  have writes : (siteAt h r).writes := output_writes p.owner
  obtain ⟨body,cut,first⟩ := first_issue_of_saved_write inv p writes held span atSys
  have noReply := pending_interval_first_reply_at inv span ⟨selected,caller.task,found,ph⟩ @archived @machine (fun prior facts mi accepted => reply prior facts mi accepted)
    (fun prior facts mi accepted => resume prior facts mi accepted)
  obtain ⟨k,choice,issueActive,issuePC⟩ := parentInstruction_source atSys
  obtain ⟨_,_,active,⟨i,ran⟩,_⟩ := p.origin
  have pcCall := p.pc
  have measured : ∀ pc ∈ ReleasePC.frameWrites, gateCallLength pc = some 5 ∧
      relativeBranchAt pc = some writePrelude.entry ∧ pc ∈ gateDirectSources 0x400160 := by decide +kernel
  obtain ⟨direct,target,listed⟩ := measured _ pcCall
  have hist := span.split.trans (by rw [cut])
  rcases issued with ⟨src,d,dst,events⟩
  change d = .run i at ran
  subst d
  rcases issue with ⟨t,dec,v,log⟩
  change dec = .run k at choice
  subst dec
  let edge : Edge := ⟨src,.run i,dst,events⟩
  let sys : Edge := ⟨t,.run k,v,log⟩
  change h = (pre ++ edge :: body) ++ sys :: delay at hist
  obtain ⟨cursor,arch⟩ := inv.prefix (pre ++ edge :: body).length sys (by simp [hist])
  have atSyscall : Invariant installed (pre ++ edge :: body) t cursor := by
    rw [hist,List.take_left] at arch
    exact arch
  obtain ⟨initial,arch⟩ := atSyscall.prefix pre.length edge (by simp)
  have atCall : Invariant installed pre src initial := by simpa [edge] using arch
  have accepted := (last_segment (e := edge) atSyscall.reached).1
  have ordinary := ordinary_direct_call atCall.endpoint.refined.machine active direct accepted
  have silent : events = [] := (Step.Result.next.inj (accepted.symm.trans ordinary.step)).2
  obtain ⟨lo,hi⟩ := (machine atCall (archived (e := edge) (tail := body ++ sys :: delay) (by simpa [List.append_assoc] using hist))).pid1Stack.write_caller_stack active listed
  subst events
  have peers := write_call_wrapper_peers_at (archive := h) (tail := sys :: delay) atSyscall hist
    active ordinary direct target first (by
      intro g w e ctx f tail cut src ran child visible
      exact frame f src (archived cut) ran child visible)
  exact ⟨⟨src,i,dst,body,t,k,v,log,delay,rfl,hist,active,ordinary,direct,target,lo,hi,first,
    fun x mem => peers x mem _,issueActive,issuePC,noReply⟩⟩

/-- Reconstruct the first reply's complete wrapper path from the current
reservation. Both the issuing SYSCALL and the CALL belong to this history,
including when a child was outstanding during the register-only prologue. -/
theorem first_write_path_of_saved {h r w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h r w) (mi : MachineInv r)
    (p : PendingSend installed h ⟨r,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (call : (Edge.mk r (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame),
      Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
      outstandingChild h ≠ none → Control.scrubContext e.before = some ctx → WrapperPeer f e)
    (introduces : ∀ {entry before issue delay}, EntryInterval h entry before issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2)
    (reply : ∀ {h s w a u es entry}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.reply a) = .next u es → ¬SelectedPending u.external pid1 entry)
    (resume : ∀ {h s w tid a u es entry}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.resume tid a) = .next u es → SelectedPending u.external pid1 entry →
      s.external.current = some pid1) : Nonempty (ReadyWritePath h pre issued) := by
  exact first_write_path_at (X := fun _ _ => True) inv mi p call pid nr (fun _ => trivial)
    (fun inv _ => machine inv) (fun f inv _ => frame f inv) @introduces
    (fun inv _ mi => reply inv mi) (fun inv _ mi => resume inv mi)

end ProvableZdr.Gate.Contracts.Wire
