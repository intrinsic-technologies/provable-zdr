import ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess
import ProvableZdr.Gate.Proof.Pid1Prov.ForkMonitor

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser CallSetup

theorem quietMonitor {pre tail}
    (valid : (monAt installed (pre ++ tail)).valid = true)
    (quiet : ∀ e ∈ tail, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    (monAt installed (pre ++ tail)).session = (monAt installed pre).session ∧
    (monAt installed (pre ++ tail)).attempts = (monAt installed pre).attempts ∧
    (monAt installed (pre ++ tail)).active = (monAt installed pre).active := by
  induction tail generalizing pre with
  | nil => simp
  | cons e rest ih =>
    have endValid : (monAt installed ((pre ++ [e]) ++ rest)).valid = true := by simpa using valid
    obtain ⟨nc,ns⟩ := quiet e List.mem_cons_self
    have head := Launch.monAt_snoc_silent nc (nsm_silent ns) (Launch.monAt_valid_prefix _ _ rest endValid)
    obtain ⟨ss,aa,act⟩ := ih endValid (fun x mem => quiet x (List.mem_cons_of_mem _ mem))
    simp only [head] at ss aa act
    simpa only [List.append_assoc,List.singleton_append] using And.intro ss (And.intro aa act)

private theorem recorded {h s w} (inv : Invariant installed h s w) {a u es v}
    (call : KernelData.PendingSyscall s.external pid1)
    (clock : (Edge.mk s (.reply a) u es).call = some ⟨pid1,228,Engine.syscallArguments call.entry.context,some 0⟩)
    (empty : es = []) (arg : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (ptr : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
    (ns : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests) (valid : timespec u 0x447bb0 = some v)
    (start : Launch.StartingPost h) :
    ∃ i q, (monAt installed (h ++ [⟨s,.reply a,u,es⟩])).active = some i ∧
      (monAt installed (h ++ [⟨s,.reply a,u,es⟩])).attempts[i]? = some q ∧ q.t = some v ∧ q.child = none := by
  subst es
  obtain ⟨keys,i,phase,ready⟩ := start
  obtain ⟨_,active,q,atQ,noChild,_,_,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  obtain ⟨_,kept,_,_,_,bad | ⟨actual,read,err | ok⟩⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.clock_observe_eq)
      (v := 0) inv (call := call) clock arg ns phase active atQ (ready q atQ)
  · rw [ptr,valid] at bad
    cases bad.1
  · exact (err.1 rfl).elim
  rw [ptr,valid] at read
  cases Option.some.inj read
  refine ⟨i,{q with t := some v, parentFailed := q.setupFailed},kept,?_,rfl,noChild⟩
  rw [ok.2.2,(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.array_getElem?_modify)]
  simp only [ite_true,atQ,Option.map_some]

end ProvableZdr.Gate.Proof.Pid1Prov
