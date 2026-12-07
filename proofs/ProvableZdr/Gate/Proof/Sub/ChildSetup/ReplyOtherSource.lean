import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Contracts.Reply.MeasuredWrite
import ProvableZdr.Gate.Contracts.Reply.WriteDescriptorSite
import ProvableZdr.Gate.Proof.Machine.Cut.Start
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ChildWriteFd

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOther
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine
open Census.Prov CallSetup Contracts.Reply

/-- The descriptor evidence is read at the archived PID-1 CALL. Its source facts
are the ones carried before that CALL in the history induction. -/
def CallerDescriptor : Prop :=
  ∀ {h s w} (site : OtherWriteSite), Invariant installed h s w → SourceFacts h s →
    Control.selected s → s.RIP.toNat = site.pc → ∃ f,
      descriptorFile? s pid1 ((s.regValue .rdi).setWidth 32).toNat = some f ∧
      f.target ≠ .file 6 ∧ f.target ≠ .driver (.nsm 2)

private theorem slot_zero {s : KernelState} (mi : MachineInv s) {fd f}
    (opened : descriptorFile? s pid1 fd = some f)
    (other : f.target ≠ .file 6 ∧ f.target ≠ .driver (.nsm 2)) : fd ≠ 0 := by
  rintro rfl
  rcases mi.fds.1.1 with empty | ⟨g, found, ht⟩
  · rw [opened] at empty; contradiction
  · cases Option.some.inj (opened.symm.trans found)
    exact ht.elim other.1 other.2

private theorem ofd_file {s : KernelState} {fd id f}
    (desc : descriptorId s pid1 fd = some id)
    (file : s.external.openFiles.openFiles.get? id = some f) : descriptorFile? s pid1 fd = some f := by
  have binds : (descriptorId s pid1 fd).bind s.external.openFiles.openFiles.get? = some f := by
    rw [desc]; exact file
  simpa [descriptorId, descriptorFile?, Option.bind_assoc] using binds

private theorem frameCaller_nonzero {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sel : Control.selected s) (pc : s.RIP.toNat ∈ ReleasePC.frameWrites) :
    (s.regValue .rdi |>.setWidth 32).toNat ≠ 0 := by
  have nonempty : h ≠ [] := by
    rintro rfl
    obtain ⟨_, _, loaded⟩ := Cut.reached_nil inv.reached
    rw [(boot_machine (img := Img.image) rfl loaded).entry] at pc
    exact (by decide : (0x400000 : BitVec 64).toNat ∉ ReleasePC.frameWrites) pc
  obtain ⟨ch, _, _, _, _, packet⟩ := (inv.endpoint.refined.wire nonempty).prepared sel pc
  obtain ⟨desc, f, file, socket, _⟩ := packet.fd
  rw [packet.args.1]
  apply slot_zero mi (ofd_file desc file)
  change (match f.target with | .socket n => some n | _ => none) = some ch.socket at socket
  constructor <;> intro wrong <;> rw [wrong] at socket <;> contradiction

/-- The saved scalar write has the descriptor argument from its actual CALL. Every
candidate CALL uses a socket, the checkpoint file, or a pipe, all excluded in slot zero. -/
private theorem parentWrite_nonzero (descriptor : CallerDescriptor) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1) :
    ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ≠ 0 := by
  obtain ⟨_, found, pending⟩ := pendingSyscall_lookup call
  have saved : SavedEntry s call.entry := ⟨_,found,.inl pending⟩
  have ret := measured_write_return src.machine.pid1Ctx saved (by rw [nr]; rfl)
  obtain ⟨_, issue, _, _, cut, prior, facts, on, issued⟩ := Pid1Prov.savedIssueSource inv src saved
  have ip : issue.before.RIP = 0x40016e := (BitVec.add_sub_cancel _ _).symm.trans
    (congrArg (fun x : BitVec 64 => x - 2) (issued.ret.symm.trans ret))
  obtain ⟨_, ⟨frame, head, _, listed, _, regs⟩, keep⟩ :=
    callerAtIssue (b := (0x40016e, Wrappers.pre40016e)) (by decide +kernel) (by decide)
      prior facts.extra.transfers facts.prefixMachine on (by rw [ip]; rfl)
  obtain ⟨member, _, _, selected, _⟩ := callStack_origin (List.mem_of_head? head)
  obtain ⟨pre, tail, split⟩ := List.append_of_mem member
  obtain ⟨v, archive⟩ := prior.prefix pre.length frame.edge (by simp [split])
  have atCall : Invariant installed pre frame.edge.before v := by simpa [split] using archive
  have mi := facts.prefixMachine frame.edge member
  have arg : (Engine.syscallArguments call.entry.context).arg1 = frame.edge.before.regValue .rdi := by
    rw [issued.arguments]; exact (keep .rdi).trans (regs .rdi (by decide))
  rw [arg]
  change frame.edge.before.RIP.toNat ∈ gateDirectSources 0x400160 at listed
  let otherSites : List OtherWriteSite := [.heartbeat, .weights, .childStdin, .childStatus]
  have coverage : gateDirectSources 0x400160 ⊆ ReleasePC.frameWrites ++ otherSites.map OtherWriteSite.pc := by
    rw [wrapper_issue_callers.1]
    decide
  rcases List.mem_append.mp (coverage listed) with wire | other
  · exact frameCaller_nonzero atCall mi selected wire
  · obtain ⟨site, _, pc⟩ := List.mem_map.mp other
    have caller : SourceFacts pre frame.edge.before :=
      ⟨(facts.past split).1.1, (facts.past split).1.2, fun {g e rest} inner =>
        facts.past (tail := rest ++ frame.edge :: tail) (by simp [split, inner])⟩
    obtain ⟨f, opened, target⟩ := descriptor site atCall caller selected pc.symm
    exact slot_zero mi opened target

/-- At a pre-exec child write, the argument names its recorded status descriptor.
For PID 1 the saved scalar-write argument comes from one of the measured CALLs. -/
theorem replyOther_of_descriptor (descriptor : CallerDescriptor) {h s w u answers es c f}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (scalar : c.nr = 1)
    (gate : childExecutable s c.tid ≠ some 4) (zero : (c.args.arg1.setWidth 32).toNat = 0)
    (_opened : (Edge.mk s (.reply answers) u es).callFile c = some f) : f.target ≠ .file 6 := by
  obtain ⟨call, _, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  have one : Engine.syscallNumber call.entry.context = 1 := BitVec.toNat_inj.mp (number.symm.trans scalar)
  rw [args] at zero
  by_cases parent : c.tid = pid1
  · have nonzero {tid} (who : tid = pid1) (entry : KernelData.PendingSyscall s.external tid)
        (nr : Engine.syscallNumber entry.entry.context = 1) :
        ((Engine.syscallArguments entry.entry.context).arg1.setWidth 32).toNat ≠ 0 := by
      subst tid
      exact parentWrite_nonzero descriptor inv src entry nr
    exact (nonzero parent call one zero).elim
  · obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
    obtain ⟨pre, fork, tail, p, ph, cut, birth, _, walk⟩ :=
      Extra.ChildTrack.incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain parent found
    have fd := KfSigkill.childWriteFd inv src parent gate cut birth walk call one
    obtain ⟨v, arch⟩ := inv.prefix pre.length fork (by simp [cut])
    have before : Invariant installed pre fork.before v := by simpa [cut] using arch
    have bound := (birth.statusFd_bounds before (src.past cut).1.1 (last_segment (cut ▸ inv.reached)).1).1
    omega

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReplyOther
