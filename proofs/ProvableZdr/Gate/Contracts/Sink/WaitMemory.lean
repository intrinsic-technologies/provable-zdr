import ProvableZdr.Gate.Contracts.Sink.ViewMemory

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

/-- The table-only specialization used in the saved wait continuation. -/
abbrev KeepsTables {α : Type} (k : KernelData) (body : SysM α) : Prop :=
  KeepsView .tables k body

namespace KeepsTables

theorem bind {α β} {k : KernelData} {a : SysM α} {f : α → SysM β}
    (first : KeepsTables k a) (rest : ∀ x, KeepsTables k (f x)) : KeepsTables k (a >>= f) :=
  KeepsView.bind first rest

theorem get {α} {k : KernelData} {f : Context → SysM α}
    (rest : ∀ ctx, pipeTables ctx.kernel = pipeTables k → KeepsTables k (f ctx)) :
    KeepsTables k ((getThe Context) >>= f) :=
  KeepsView.get rest

theorem ret {α} (k : KernelData) (a : α) : KeepsTables k (pure a) :=
  KeepsView.ret k a

theorem stop {α} (k : KernelData) (e : Stop) : KeepsTables k (throw e : SysM α) :=
  KeepsView.stop k e

theorem set {k next : KernelData} (h : pipeTables next = pipeTables k) :
    KeepsTables k (setKernel next) :=
  KeepsView.set h

theorem stop_bind {α β} (k : KernelData) (e : Stop) (tail : α → SysM β) :
    KeepsTables k (throw e >>= tail) :=
  KeepsView.stop_bind k e tail

theorem read_task (k : KernelData) : KeepsTables k getCurrentTask :=
  KeepsView.read_task k

theorem current_task (k : KernelData) (f : Task → Task) : KeepsTables k (modifyCurrentTask f) := by
  unfold modifyCurrentTask
  apply bind (a := getCurrent)
  · unfold getCurrent
    apply get; intro c _
    split <;> first | apply ret | apply stop
  intro tid
  apply bind (read_task k)
  intro t
  unfold modifyKernel
  apply get; intro c same
  exact set same

end KeepsTables
end ProvableZdr.Gate.Contracts.Sink
