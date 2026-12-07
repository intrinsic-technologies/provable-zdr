import ProvableZdr.Gate.Proof.Files.Allocate

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem bind_ok {α β} {x : SysM α} {f : α → SysM β} {ctx last value}
    (ok : (x >>= f).run ctx = .ok (value,last)) :
    ∃ v mid, x.run ctx = .ok (v,mid) ∧ (f v).run mid = .ok (value,last) := by
  rw [StateT.run_bind] at ok
  cases eq : x.run ctx with
  | error err => rw [eq] at ok; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    exact ⟨v,mid,rfl,by rwa [eq] at ok⟩

/-- Invert a successful syscall-program bind at the actual intermediate context. -/
theorem sysm_bind_ok {α β} {x : SysM α} {f : α → SysM β} {ctx last value}
    (ok : (x >>= f).run ctx = .ok (value,last)) :
    ∃ v mid, x.run ctx = .ok (v,mid) ∧ (f v).run mid = .ok (value,last) :=
  bind_ok ok

/-- Successful return from the normalized open handler identifies the exact choice and
the kernel it committed. This also covers a negative return value after file creation. -/
theorem open_run_effect {request : Open.Request} {ctx last : Context} {value}
    (ran : request.execute.run ctx = .ok (value,last)) :
    ∃ rs choice, (∃ mid, Open.Resources.read.run ctx = .ok (rs,mid)) ∧
      last.kernel = (Open.effect ctx.kernel rs request choice).kernel ∧
      value = (Open.effect ctx.kernel rs request choice).value := by
  simp only [Open.Request.execute,StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases resources : Open.Resources.read.run ctx with
  | error err => rw [resources] at ran; contradiction
  | ok pair =>
    obtain ⟨rs,begin⟩ := pair
    rw [resources] at ran
    dsimp only [bind,Except.bind] at ran
    have finish {start : Context} (go : ((Open.Choice.read ctx.kernel rs request) >>= fun choice =>
        applyEffect (Open.effect ctx.kernel rs request choice)).run start = .ok (value,last)) :
        ∃ choice, last.kernel = (Open.effect ctx.kernel rs request choice).kernel ∧
          value = (Open.effect ctx.kernel rs request choice).value := by
      obtain ⟨choice,atEffect,_,result⟩ := bind_ok go
      exact ⟨choice,by cases result; rfl,by cases result; rfl⟩
    have result : ∃ choice, last.kernel = (Open.effect ctx.kernel rs request choice).kernel ∧
        value = (Open.effect ctx.kernel rs request choice).value := by
      split at ran <;> first
        | exact finish ran
        | exact finish (bind_ok ran).choose_spec.choose_spec.2
    obtain ⟨choice,h⟩ := result
    exact ⟨rs,choice,⟨begin,rfl⟩,h⟩

/-- Identify the filesystem context and credentials of the task whose open actually ran.
A missing task, process, descriptor limit, table or address space cannot yield resources. -/
theorem open_resources_of_ok {ctx last : Context} {rs : Open.Resources}
    (ok : Open.Resources.read.run ctx = .ok (rs,last)) :
    last = ctx ∧ ∃ t, ctx.kernel.currentTask? = some t ∧ rs.credentials = t.credentials ∧
      rs.fileTableId = t.fileTable ∧ ctx.kernel.currentSpace? = some rs.space ∧
      ctx.kernel.currentFileTable? = some rs.fileTable ∧ ctx.kernel.currentFsContext? = some rs.fsContext := by
  unfold Open.Resources.read getCurrentTask getProcess getAddressSpace getFileTable getFsContext at ok
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ok
  cases task : ctx.kernel.currentTask? with
  | none => rw [task] at ok; contradiction
  | some t =>
    rw [task] at ok
    cases proc : ctx.kernel.currentProcess? with
    | none => simp only [StateT.run_pure,pure_bind,proc] at ok; contradiction
    | some pr =>
      simp only [StateT.run_pure,pure_bind,proc,Recorded.require,liftRequire] at ok
      cases limit : (Open.nofileLimit pr).requireExcept .openNofile with
      | error err => rw [limit] at ok; contradiction
      | ok lim =>
        rw [limit] at ok
        cases space : ctx.kernel.currentSpace? <;>
          simp only [StateT.run_pure,pure_bind,space] at ok <;> try contradiction
        cases table : ctx.kernel.currentFileTable? <;>
          simp only [StateT.run_pure,pure_bind,table] at ok <;> try contradiction
        cases fs : ctx.kernel.currentFsContext? <;>
          simp only [StateT.run_pure,pure_bind,fs] at ok <;> try contradiction
        cases ok
        exact ⟨rfl,t,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Files
