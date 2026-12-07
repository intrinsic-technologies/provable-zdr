import ProvableZdr.Llama2c.Main.Startup.StaticTls

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup

/-- The CRT's two task updates and timer notifications preserve pipe queues and
    host settings. User instructions can also replace the backing store. -/
structure Origins (a b : KernelData) : Prop where
  table : b.currentFileTable? = a.currentFileTable?
  pipes : b.pipes = a.pipes
  settings : b.hostFacts.settings = a.hostFacts.settings

namespace Origins

theorem trans {a b c} (ab : Origins a b) (bc : Origins b c) : Origins a c :=
  ⟨bc.table.trans ab.table,bc.pipes.trans ab.pipes,bc.settings.trans ab.settings⟩

theorem backing (a : KernelData) (b : BackingStore) : Origins a {a with backing := b} := ⟨rfl,rfl,rfl⟩

theorem timers {a b} (times : TimersExpired a b) : Origins a b := by
  induction times with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | expire tm found target armed rest ih => exact ⟨ih.table,ih.pipes,ih.settings⟩

theorem calls {a b t change writes} (hc : CallsKeptApart a b t change writes)
    (fileTable : ∀ task, (change task).fileTable = task.fileTable) : Origins a b := by
  obtain ⟨⟨task,phase,k,found,tm,back⟩,_⟩ := hc
  let task' := {change task with phase}
  have table : (a.setTask t task').currentFileTable? = a.currentFileTable? := by
    cases cur : a.current with
    | none => simp [KernelData.currentFileTable?,KernelData.currentTask?,KernelData.setTask,cur]
    | some u =>
      by_cases eq : t = u
      · subst u
        have one : a.currentTask? = some task := by simp [KernelData.currentTask?,cur,found]
        have two : (a.setTask t task').currentTask? = some task' := by
          simp [KernelData.currentTask?,cur,task?_setTask]
        simp only [KernelData.currentFileTable?,one,two,Option.bind_some]
        change a.fileTable? (change task).fileTable = a.fileTable? task.fileTable
        rw [fileTable]
      · have one : (a.setTask t task').currentTask? = a.currentTask? := by
          simp [KernelData.currentTask?,cur,task?_setTask,eq]
        rw [KernelData.currentFileTable?,one]; rfl
  rw [back]
  exact (show Origins a (a.setTask t {change task with phase}) from ⟨table,rfl,rfl⟩).trans
    ((timers tm).trans (backing k _))

end Origins

theorem mainOrigins {s c o rs d} (h : Input s c) (init : Initialized s c o rs)
    (main : MainInput s o d) : Origins s.external d.mem := by
  obtain ⟨_,_,_,_,_,args,m,tls,_,atTls,post,_,branch⟩ := init.post
  obtain ⟨_,_,_,last⟩ := branch.resolve_right (fun sec => h.tables.plain sec.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,kept,_⟩,_⟩⟩ := post
  obtain ⟨n,xs,early,late⟩ := main.memory
  obtain ⟨m₀,stored,timed⟩ := atTls.kept
  obtain ⟨pre,e₁⟩ := h.memory.eq
  obtain ⟨pre',e₂⟩ := stored.1
  obtain ⟨post',e₃⟩ := (Constructor.Window.writes (raw:=Boot.initialRsp s) (m:=n) xs).eq
  have a : Origins s.external c.mem := e₁ ▸ Origins.backing _ _
  have b : Origins c.mem m₀ := e₂ ▸ Origins.backing _ _
  have z : Origins n (Constructor.written (Boot.initialRsp s) n xs) := e₃ ▸ Origins.backing _ _
  have middle := ((a.trans b).trans (Origins.timers timed)).trans (Origins.calls kept (fun _ => rfl))
  have out := middle.trans (Origins.calls last (fun _ => rfl))
  exact (((out.trans (Origins.timers early)).trans z).trans (Origins.timers late))

end ProvableZdr.Llama2c.Composition.Startup
