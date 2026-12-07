import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

/-- The two settings the joint and standalone images must share at engine entry. -/
def deployed (k : KernelData) : Prop :=
  k.mmapMinAddr = .known 4096 ∧ k.stackGuardGap = .known (256 * BackingStore.pageSize)

-- lean-x86: `sBoot` is `loadInit`, and `build` takes the interpreter `load` opened
-- (none for the static gate and engine ELFs).
theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : deployed s.external := by
  rw [LinuxLemmas.sBoot_eq Qemu.read_image] at loaded
  rw [LinuxLemmas.loadInit_build_static Qemu.image_static loaded]
  exact ⟨rfl,rfl⟩

theorem standalone {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded) :
    deployed loaded.external := by
  obtain ⟨program,choice,parsed,_,ran⟩ := launch.2.1.loaded
  rw [VM.load_ok_eq_build ran (LinuxLemmas.engineElf_static program parsed)]
  exact ⟨rfl,rfl⟩

theorem of_host {k u : KernelData} (frame : u.hostFacts = k.hostFacts) (old : deployed k) :
    deployed u := by simpa only [deployed,KernelData.mmapMinAddr,KernelData.stackGuardGap,frame] using old

theorem of_stored {k u} (f : Stored k u) : u.hostFacts = k.hostFacts :=
  show (storage u).hostFacts = (storage k).hostFacts from congrArg KernelData.hostFacts f.fields

theorem runHost {k u} (f : RunEdits k u) : u.hostFacts = k.hostFacts := by
  induction f with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | groupExit => exact of_stored (Stored.groupExit ..)
  | trans _ _ a b => exact b.trans a

def Same (k u : KernelData) := u.hostFacts = k.hostFacts

instance (origin : KernelData) : RetryWalk.Property (Same origin) where
  tables h _ _ _ _ host _ := host.trans h
  task h _ _ _ _ := h
  stores h st := by cases Procs.MemoryFrame.of_stores st; exact h
  queue _ _ h := h
  fatal {k} pid p st ms h := (of_stored (Stored.groupExit k pid p st ms)).trans h
  reap _ _ _ h := h
  grow _ h := by unfold StackGrowth.grow; split <;> exact h

theorem resumeHost {s u tid a es} (mi : MachineInv s) (step : Engine.step P s (.resume tid a) = .next u es) :
    u.external.hostFacts = s.external.hostFacts :=
  RetryWalk.preserve (F := Same s.external) mi rfl step

theorem networkHost {s u : KernelState} {id ev es} (mi : MachineInv s)
    (step : Engine.step P s (.network id ev) = .next u es) : u.external.hostFacts = s.external.hostFacts := by
  obtain ⟨sock,_,_,rfl,_⟩ := KernelFrame.accepted mi step
  exact LinuxLemmas.Fvpl.networkResult_preserves (P := Same s.external) _ _ _ rfl
    (fun _ _ _ h => h)

theorem other_step {s u d es} (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (reply : ∀ ans, d ≠ .reply ans) : u.external.hostFacts = s.external.hostFacts := by
  cases d with
  | run i => exact runHost (run_edits mi step)
  | schedule tid => exact of_stored (schedule mi step).stored
  | resume tid a => exact resumeHost mi step
  | network id ev => exact networkHost mi step
  | reply ans => exact (reply ans rfl).elim
  | trigger _ _ => exact (show False from KernelFrame.accepted mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

open Receive in
theorem child_reply {s u : KernelState} {a es} (mi : MachineInv s)
    (outside : s.external.current ≠ some pid1) (step : Engine.step P s (.reply a) = .next u es) :
    u.external.hostFacts = s.external.hostFacts := by
  obtain ⟨init, found, group, _, _⟩ := mi.pid1.pid1Process.task
  have hc : ChildCtx s.external := ⟨mi.pid1.pid1Process.rootNamespace, ⟨init,found,group⟩, mi.defaultActions, outside,
    (privconst% ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept ProvableZdr.Gate.Proof.Receive.nonInit_of_mi) mi⟩
  have keep : Pid1Keep s.external u.external := by
    rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨t, cur, branch⟩
    · obtain ⟨_, facts⟩ := mi.procs
      simp [KernelData.notifyParent, facts.noNotification] at notify
    · have child : t ≠ pid1 := fun eq => outside (cur.trans (congrArg some eq))
      rcases branch with ⟨call, r, _, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
          ⟨task, r, found, phase, _, _⟩ | ⟨task, ctx0, addr, res, found, phase, ran, done_⟩
      · obtain ⟨k1, nr⟩ := (privconst% ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept ProvableZdr.Gate.Proof.Receive.childReplyHandler_keep) mi hc call child ran
        exact k1.trans (completeSyscall_keep (k1.ctx hc) child nr done_)
      · obtain ⟨k1, nr⟩ := SafeOutcome.run_outcome hc (SafeOutcome.growing (SafeOutcome.exitAdvance work)) ran
        exact k1.trans (completeSyscall_keep (k1.ctx hc) child nr done_)
      · exact (ChildCases.noExecPhase mi found phase).elim
      · obtain ⟨_, last, body, kEq⟩ := Resume.run_value ran
        have k1 : Pid1Keep s.external res.kernel := kEq ▸ Safe.cloneStart addr hc body
        have k2 : Pid1Keep res.kernel (res.kernel.modifyTask t fun tk => { tk with phase := .user }) :=
          Pid1Keep.modifyTask_other res.kernel t _ child (fun _ => rfl)
        exact (k1.trans k2).trans (deliverSignals_keep ((k1.trans k2).ctx hc) child done_)
  exact keep.host

end ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
