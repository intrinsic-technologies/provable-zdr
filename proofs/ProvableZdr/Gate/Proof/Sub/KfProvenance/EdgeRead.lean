import ProvableZdr.Gate.Proof.Sub.KfProvenance.IssuedDispatch
import ProvableZdr.Gate.Proof.Sub.KfProvenance.MarkerCut
import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The actual scalar read at this edge copied from its source pipe to PID 1's
address space, and the post-state contains the resulting memory. -/
def EdgeCopy (e : Edge) (id : PipeId) (addr : BitVec 64) : Prop :=
  ∃ start task len, StatusCopy start e.after.external id addr len ∧
    start.kernel.pipe? id = e.before.external.pipe? id ∧
    start.kernel.currentTask? = some task ∧ task.space = ⟨0⟩

theorem edgeCopy_issued {h s w d u es file id} {c : Call} (inv : Invariant installed h s w)
    (mi : MachineInv s) {r : Syscalls.Result} {answers}
    (selected : s.external.current = some pid1)
    (opened : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some file)
    (target : file.target = .pipe id)
    (ran : Syscalls.execute s.external 0 c.args answers (Engine.cpuInfo P) = .ok r)
    (one : r.outcome = .returns 1) (completed : Engine.completeSyscall P s pid1 r = .next u es) :
    EdgeCopy ⟨s,d,u,es⟩ id c.args.arg2 := by
  obtain ⟨ctx, current, pipe, tasks, p, copied, sc, found, positive, scatter, spaces, backing⟩ :=
    statusCopy_dispatch selected opened target inv.endpoint.noKvm ran one
  obtain ⟨t, atTask, _⟩ := inv.endpoint.pid1Process.task
  obtain ⟨back, _, maps⟩ := Files.quiet_return_vm_tables one (fun t new => by
    have old : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using new
    exact ⟨inv.endpoint.pid1Quiet.not_pending old, mi.childCalls.rseq pid1 t old⟩) completed
  refine ⟨ctx, t, _, ⟨p, copied, sc, found, positive, scatter, maps.trans spaces, back.trans backing⟩,
    pipe, ?_, inv.endpoint.refined.machine.images.taskSpace t atTask⟩
  rw [current]
  simp [KernelData.currentTask?, selected, atTask]

theorem marker_at_edge {pre suffix tail : List Edge} {fork e : Edge} {s w c id byte} {j : Nat}
    (inv : Invariant installed (pre ++ fork :: (suffix ++ tail)) s w)
    (atRead : suffix[j]? = some e) (parent : c.tid = pid1) (one : c.result = some 1)
    (recorded : returnedBytes e c c.args.arg2 = some (octets [byte]))
    (actual : EdgeCopy e id c.args.arg2) :
    ∃ upto p, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt fork.after suffix upto).external.pipe? id = some p ∧ p.peek 1 = [byte] := by
  obtain ⟨_, _, _, copied, pipe, current, zero⟩ := actual
  exact marker_at_read inv atRead parent one recorded copied pipe current zero rfl rfl

/-- Specialize the read handler at the indexed edge of the same reached history. -/
theorem marker_at_dispatch {pre suffix tail : List Edge} {fork e : Edge} {s w c id byte} {j : Nat}
    (inv : Invariant installed (pre ++ fork :: (suffix ++ tail)) s w)
    (atRead : suffix[j]? = some e) (parent : c.tid = pid1) (one : c.result = some 1)
    (recorded : returnedBytes e c c.args.arg2 = some (octets [byte]))
    (handler : ∀ {h v}, Invariant installed h e.before v →
      Engine.step P e.before e.decision = .next e.after e.events → EdgeCopy e id c.args.arg2) :
    ∃ upto p, upto ≤ suffix.length ∧
      (MarkerHistory.stateAt fork.after suffix upto).external.pipe? id = some p ∧ p.peek 1 = [byte] := by
  obtain ⟨bound, row⟩ := List.getElem?_eq_some_iff.mp atRead
  have drop := List.drop_eq_getElem_cons bound
  rw [row] at drop
  let before := pre ++ fork :: suffix.take j
  have split : pre ++ fork :: (suffix ++ tail) = before ++ e :: (suffix.drop (j+1) ++ tail) := by
    conv => lhs; rw [← List.take_append_drop j suffix, drop]
    simp [before]
  obtain ⟨_, atSource⟩ := inv.prefix before.length e (by rw [split]; simp)
  exact marker_at_edge inv atRead parent one recorded
    (handler atSource (CallSetup.last_segment (split ▸ inv.reached)).1)

end ProvableZdr.Gate.Proof.Sub.KfProvenance
