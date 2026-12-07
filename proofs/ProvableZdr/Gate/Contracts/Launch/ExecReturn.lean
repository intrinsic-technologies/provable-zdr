import ProvableZdr.Gate.Contracts.Launch.SelectedLoader
import LinuxUserProofs.VM.Reply
import LinuxUserProofs.VM.Context

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Invert the actual accepted syscall completion. With a quiet returning
child, the kernel installs the chosen entry context over exactly the
syscall's result kernel. This also identifies the events on this edge. -/
theorem exec_return {s u : KernelState} {tid : Tid} {r : Syscalls.Result} {entry rsp es}
    (outcome : r.outcome = .executes entry rsp) (current : r.kernel.current = some tid)
    (quiet : (r.kernel.task? tid).all (fun t => !t.signalPending))
    (notify : (r.kernel.task? tid).all (fun t => !t.rseqNotify))
    (accepted : Engine.completeSyscall P s tid r = .next u es) :
    u = (Loader.startThread P entry rsp).installUser {s with external := r.kernel} ∧ es = r.events := by
  unfold Engine.completeSyscall Rseq.guardTransition at accepted
  split at accepted <;> try contradiction
  simp only [outcome, current] at accepted
  cases afterTask : r.kernel.currentTask? <;> simp only [afterTask] at accepted
  · contradiction
  cases beforeTask : s.external.task? tid <;> simp only [beforeTask] at accepted
  · contradiction
  split at accepted <;> try contradiction
  let fresh := (Loader.startThread P entry rsp).installUser {s with external := r.kernel}
  have done := LinuxUserProofs.VM.deliverSignals_quiet (p := P) (s := fresh) (t := tid) quiet notify r.events none
  change Engine.deliverSignals P fresh tid r.events = .next u es at accepted
  rw [done] at accepted
  exact ⟨(Step.Result.next.inj accepted).1.symm, (Step.Result.next.inj accepted).2.symm⟩

/-- Result of the Linux exec handler, before the engine installs the user
context. The page identities refer to the actual pre-exec backing store. -/
structure CommittedImage (r : Syscalls.Result) (tid : Tid) (l : Loader.Launch)
    (ch : Loader.Choice) (prior : BackingStore) (t : Task) (p : Process) : Prop where
  possible : ch.Possible Llama2c.Deploy.program
  accepted : Loader.failure Llama2c.Deploy.program Llama2c.input l ch = none
  outcome : r.outcome = .executes (Llama2c.Deploy.program.entry + Loader.bias Llama2c.Deploy.program ch)
    (Loader.layout Llama2c.Deploy.program Llama2c.input l ch).stackPointer
  current : r.kernel.current = some tid
  task : r.kernel.task? tid = some t
  process : r.kernel.process? t.process = some p
  signals : t.signalPending = false
  notify : t.rseqNotify = false
  creds : t.credentials = l.credentials
  limits : p.limits = l.keptLimits
  space : r.kernel.space? t.space = some
    ((Loader.layout Llama2c.Deploy.program Llama2c.input l ch).image Llama2c.Deploy.program Llama2c.input ch prior (some 4) none).space
  backing : let built := (Loader.layout Llama2c.Deploy.program Llama2c.input l ch).image Llama2c.Deploy.program Llama2c.input ch prior (some 4) none
    ∀ addr m pg off, built.space.resolve addr = some (m,pg,off) → r.kernel.backing.read pg off = built.backing.read pg off

theorem installedEngine_of_return {e : Edge} {tid : Tid} {r : Syscalls.Result} {l ch prior t p}
    (img : CommittedImage r tid l ch prior t p)
    (step : Engine.completeSyscall P e.before tid r = .next e.after e.events) :
    e.after.external.current = some tid ∧ InstalledEngine e.after tid l ch prior t p := by
  obtain ⟨state,_⟩ := exec_return img.outcome img.current (by simp [img.task,img.signals]) (by simp [img.task,img.notify]) step
  rw [state]
  have cpu : Machine.ThreadContext.capture ((Loader.startThread P
      (Llama2c.Deploy.program.entry + Loader.bias Llama2c.Deploy.program ch)
      (Loader.layout Llama2c.Deploy.program Llama2c.input l ch).stackPointer).installUser
        {e.before with external := r.kernel}) =
      LinuxUserProofs.VM.buildContext Llama2c.Deploy.program Llama2c.input l ch none := by
    unfold LinuxUserProofs.VM.buildContext Loader.startThread
    rw [LinuxLemmas.ofNat_entryPoint_none]
    rfl
  exact ⟨img.current,img.possible,img.accepted,img.task,img.process,img.creds,img.limits,cpu,img.space,img.backing⟩

end ProvableZdr.Gate.Proof
