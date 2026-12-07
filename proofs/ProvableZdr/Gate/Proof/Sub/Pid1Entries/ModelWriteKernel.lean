import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelResume
import ProvableZdr.Gate.Proof.Files.ModelWriteKernel
import ProvableZdr.Gate.Proof.Files.ModelOpenKernel
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.PrivateReturn

/-! # Counts and file sizes on PID 1's regular writes -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files Files.ModelWrite

private theorem effect_count {k table} (file : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k file) :
    (Write.effect k (.file file) choice).value.toInt ≤ (file.request : Int) := by
  have count {r : WriteRegularContext k file.toTransfer} {n : Nat} (fits : n ≤ r.bound) :
      (BitVec.ofNat 64 n).toInt ≤ (file.request : Int) := by
    have bound := r.bound_eq
    dsimp only at bound
    rw [weights_int_of_count (by omega)]
    apply Int.ofNat_le.mpr
    change n ≤ file.toTransfer.request
    omega
  have err (e : WriteError) : e.toErrno.result.toInt ≤ (file.request : Int) :=
    Int.le_trans (Int.le_of_lt (errno_neg e)) (Int.natCast_nonneg _)
  cases choice with
  | failedBeforeTransfer fail =>
    simp only [Write.effect, file_write_eq]
    split <;> exact err _
  | transferred ok =>
    simp only [Write.effect, file_write_eq]
    split
    · exact Int.natCast_nonneg _
    · exact count ok.count.bounded
  | stoppedDuringTransfer partialResult =>
    simp only [Write.effect, file_write_eq]
    split
    · exact err _
    · exact count partialResult.written.property

private theorem body_count {ctx last : Context} {out} {f : OpenFile} (args : Write.Arguments)
    (target : f.target = .file 7) (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (ran : (Write.execute args).run ctx = .ok (out, last)) :
    ∃ v, out = .returns v ∧ v.toInt ≤ (args.count.toNat : Int) := by
  have neg (v : BitVec 64) (_ : KernelData) (small : Neg v) (_ : True) :
      v.toInt ≤ (args.count.toNat : Int) := Int.le_trans (Int.le_of_lt small) (Int.natCast_nonneg _)
  apply descriptor_value_result (pre := fun _ => True) (post := fun v _ => v.toInt ≤ (args.count.toNat : Int))
    args neg _ trivial ran
  intro table tab d fd
  have file : d.openFile.target = .file 7 := (desc table tab d fd) ▸ target
  refine ⟨⟨_, file⟩, fun sp _ => ?_⟩
  apply file_value_result d sp args.buffer args.count (fun _ _ => trivial) neg (fun _ _ _ => trivial)
  intro context _ _ _ request choice
  simpa only [← request] using effect_count context choice

private theorem retry_count {ctx last : Context} {out} {f : OpenFile} (args : Write.Arguments)
    (target : f.target = .file 7) (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (ran : (growingStacks (Write.execute args)).run ctx = .ok (out, last)) :
    ∃ v, out = .returns v ∧ v.toInt ≤ (args.count.toNat : Int) := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at desc ran
  generalize answersEq : ctx.answers = answers at ran
  clear stateEq answersEq fuelEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (desc.grow _ _ _ _ _) _ ran
      · contradiction
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body_count args target desc (by assumption)
    · contradiction

private theorem drops {s : KernelState} (mi : MachineInv s) (active : s.external.current = some pid1)
    (c : Context) (same : writeSignalView c.kernel = writeSignalView s.external) :
    SendSignal.sendFileSizeSignal c = .ok ((), c) := by
  have procs := congrArg (fun v => v.2.1) same
  have tasks := congrArg Prod.fst same
  have current := congrArg (fun v => v.2.2.1) same
  have root := congrArg (fun v => v.2.2.2.1) same
  have reaper := congrArg (fun v => v.2.2.2.2) same
  apply sigxfsz_dropped (mi.pid1.pid1Process.of_tables root reaper tasks procs)
    (mi.pid1.pid1Quiet.of_tables tasks procs) _ (current.trans active) c rfl
  intro id p found
  apply mi.defaultActions id p
  simpa only [KernelData.process?, ← show c.kernel.processes = s.external.processes from procs] using found

/-- The observed result is bounded by the saved request, including a partial transfer.
The returned file tree is the one produced by the final handler invocation. -/
theorem write_out {s u : KernelState} {es ans c f} (mi : MachineInv s)
    (step : Engine.step P s (.reply ans) = .next u es)
    (call : (Edge.mk s (.reply ans) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : (Edge.mk s (.reply ans) u es).callFile c = some f) (target : f.target = .file 7) :
    ∃ v k' last, c.result = some v.toInt ∧ v.toInt ≤ (c.args.arg3.toNat : Int) ∧
      k'.fileSystem = s.external.fileSystem ∧ Body k' c.args.arg2.toNat f v last ∧
      u.external.fileSystem = last.fileSystem := by
  obtain ⟨g, got, _, fd⟩ := weights_reply_description call ⟨f, file, target⟩
  cases Option.some.inj (file.symm.trans got)
  have active := (actor_of_call call).trans (congrArg some pid)
  obtain ⟨r, ran, done_⟩ := pid1_dispatch mi.pid1.pid1Process step call pid
  rw [nr] at ran
  obtain ⟨v, k', last, ret, grown, effect, tree, _, tasks, _⟩ :=
    model_write_dispatch target fd (drops mi active) ran
  obtain ⟨v', _, _, _, _, bound, ret', _⟩ := write_dispatch_return
    (property := fun z _ => z.toInt ≤ (c.args.arg3.toNat : Int)) ran
    (fun run => retry_count _ target fd run)
  cases Outcome.returns.inj (ret.symm.trans ret')
  have live (t : Task) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseq = none := by
    have atSource : s.external.task? pid1 = some t := by simpa only [KernelData.task?, tasks] using found
    exact ⟨mi.pid1.pid1Quiet.not_pending atSource, mi.childCalls.rseq pid1 t atSource⟩
  have value := quiet_reply_result call pid ret (fun t h => (live t h).1) done_
  have frame := quiet_return_unregistered (protectedPage := fun _ => True) ret live done_
  exact ⟨v, k', last, value, bound, grown.frame.1, effect, frame.tree.trans tree⟩

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
