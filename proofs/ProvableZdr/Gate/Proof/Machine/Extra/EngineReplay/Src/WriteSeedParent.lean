import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedInput
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMonitor

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields

def NoSinkWrite (e : Edge) (sink : PipeId) : Prop :=
  ∀ c f, e.call = some c → c.tid = pid1 → c.nr = 1 → e.callFile c = some f → f.target ≠ .pipe sink

theorem noSinkWrite {h : List Edge} {e : Edge} {i q input sink}
    (valid : (monAt installed (h ++ [e])).valid = true) (active : (monAt installed h).active = some i)
    (record : (monAt installed h).attempts[i]? = some q) (first : q.pipes[0]? = some input)
    (apart : input ≠ sink) : NoSinkWrite e sink := by
  intro c f called who nr file target
  rw [SinkMonitor.monAt_append] at valid
  have ok := SinkMonitor.observe_pipe_write active record called who nr file target valid
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact apart (Option.some.inj (first.symm.trans ok.1))

theorem parentNumber {h : List Edge} {e : Edge} {w c} (after : Invariant installed (h ++ [e]) e.after w)
    (seen : e.call = some c) (who : c.tid = pid1) : c.nr ∈ SinkReply.pid1Numbers := by
  have allowed := (after.edges e (by simp)).permitted c seen
  have numbers := allowed.1
  simp only [who,ite_true] at numbers
  exact numbers

private theorem namesFile {s : KernelState} {who fd id} (cur : s.external.current = some who)
    (name : DescriptorNames s.external fd id) : ∃ f, descriptorFile? s who fd = some f ∧ f.target = .pipe id := by
  obtain ⟨tab,entry,file,table,slot,opened,kind⟩ := name
  unfold KernelData.currentFileTable? KernelData.currentTask? at table
  rw [cur] at table
  cases found : s.external.task? who with
  | none => simp [found] at table
  | some task =>
    simp only [Option.bind_some,found] at table
    refine ⟨file,?_,kind⟩
    unfold descriptorFile?
    simp only [Option.bind_eq_bind,found,Option.bind_some,table,slot,opened]

private theorem preForkRead {s : KernelState} {raw answers cpu result}
    (mi : MachineInv s) (ran : Syscalls.execute s.external 0 raw answers cpu = .ok result) :
    KeepsUnused s.external result.kernel := by
  apply dispatchRow (rfl : catalog.lookup 0 = some _) _ ran
  exact fun step => readRow _ mi.sockets step

private theorem preForkWrite {s : KernelState} {raw answers cpu result sink}
    (mi : MachineInv s) (other : ¬ DescriptorNames s.external (raw.arg1.setWidth 32).toNat sink)
    (ran : Syscalls.execute s.external 1 raw answers cpu = .ok result) :
    result.kernel.pipe? sink = s.external.pipe? sink := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  exact (SinkDispatch.dispatch (R := fun k => k.pipe? sink = s.external.pipe? sink) (post := fun _ => True)
    (rfl : catalog.lookup 1 = some _) (fun acted => ⟨writeRow _ mi.sockets ready other acted,trivial⟩)
    (fun h eq _ => (rowOfTables eq sink).trans h) ran).1

/-- While the monitor has no child, each reply is PID 1's own call. Only its input
descriptor can name the pipe a write changes. -/
theorem parentReply {h s w u v es answers sink} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after : Invariant installed (h ++ [⟨s,.reply answers,u,es⟩]) u v) (empty : outstandingChild h = none)
    (other : NoSinkWrite ⟨s,.reply answers,u,es⟩ sink) (ran : Engine.step P s (.reply answers) = .next u es)
    (old : EmptyAt s.external sink) : EmptyAt u.external sink := by
  have parent {who t} (found : s.external.task? who = some t) : who = pid1 := by
    have domain := inv.endpoint.refined.lifetime.domain.task who
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa [empty] using domain
  cases KernelFrame.reply src.machine ran with
  | @syscall who call r pending executed done_ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    obtain rfl := parent (TaskAt.lookup call.toTaskAt)
    have seen := SinkReply.reply_call_eq (u := u) (es := es) (answers := answers) pending
    have nums := parentNumber after seen rfl
    have same := congrArg KernelData.pipes stored.fields
    apply KeepsUnused.ofEq same sink
    rcases ((by unfold Covered SinkReply.pid1Numbers; decide +kernel : ∀ n ∈ SinkReply.pid1Numbers,
      Covered n ∨ n = 0 ∨ n = 1) _ nums) with covered | nr | nr
    · exact handler src.machine covered executed sink old
    · have zero : Engine.syscallNumber call.entry.context = 0 := BitVec.eq_of_toNat_eq nr
      rw [zero] at executed
      exact preForkRead src.machine executed sink old
    · have one : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq nr
      have names : ¬ DescriptorNames s.external ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat sink := by
        intro name
        obtain ⟨file,fd,kind⟩ := namesFile call.selected name
        exact other _ file seen rfl nr fd kind
      rw [one] at executed
      have row := preForkWrite src.machine names executed
      exact fun p found => old p (row ▸ found)
  | @exit who task _ _ _ found phase =>
    obtain rfl := parent found
    obtain ⟨t,lookup,_,alive,_⟩ := src.machine.pid1.pid1Process.task
    cases Option.some.inj (found.symm.trans lookup)
    simp [Task.exitWork,phase] at alive
  | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
