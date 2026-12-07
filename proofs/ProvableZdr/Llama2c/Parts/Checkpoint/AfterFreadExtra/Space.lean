import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFread

/-! `fread` (`Fread.Timer.regularSpec`) keeps the current address space: every
step is a `KeptBytes` store, a timer expiry, a phase change or a `read` data
step, and none of them changes `currentSpace?`. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadExtra

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Basic ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations ProvableZdr.Mallocng
open ProvableZdr.Llama2c.Parts.Checkpoint.ReaderFileFrame

/-- `m` has the address space of `k`. -/
def SpaceKeep (k m : KernelData) : Prop := m.currentSpace? = k.currentSpace?

namespace SpaceKeep

theorem trans {a b c : KernelData} (h1 : SpaceKeep a b) (h2 : SpaceKeep b c) : SpaceKeep a c :=
  Eq.trans h2 h1

theorem kept {k m ws} (fr : KeptBytes k m ws) : SpaceKeep k m := keptCurrentSpace fr

theorem timers {k m} (h : TimersExpired k m) : SpaceKeep k m := h.memory.1

theorem phase {k m tid} (p : PhaseChanged k m tid) (cur : k.current = some tid) : SpaceKeep k m :=
  (p.memory cur).1

theorem data {c k buf size pages raw out}
    {f : ReadFileVector.File c k} (d : ReadFile.Data f buf size pages raw out) : SpaceKeep k out := by
  obtain ⟨mid, fr, sel, _⟩ := d.frame
  exact Eq.trans sel (keptCurrentSpace fr)

theorem readFileTimer {a o rs} (p : ReadFile.timerSpec.post a o rs) (r : ReadFile.TimerReady a) :
    SpaceKeep a.caller.mem o.store := by
  obtain ⟨start, nominal, prior, core, late, _⟩ := p
  obtain ⟨_, _, before, _, tid, raw, out, m, v, file, _, cur, inc, _, _, _, _, data, back, actual⟩ := core
  obtain ⟨_, stores, _⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact ((((((SpaceKeep.kept (ReadRequest.frame a.caller a.buf)).trans (.timers prior)).trans
    (.phase inc (inc.current.symm.trans cur))).trans (.data data)).trans
    (.phase back (data.current.trans cur))).trans (.kept stores)).trans (.timers late)

theorem history {c n m log} (past : Fread.Timer.History c n m log) : SpaceKeep c.mem m := by
  induction past with
  | start initial => exact .kept initial.frame
  | next _ step _ ih =>
    obtain ⟨o, mode, _, _, child⟩ := step.oriented
    have cb := SpaceKeep.readFileTimer step.result step.ready
    rw [child.memory] at cb
    exact ((ih.trans (.kept mode.frame)).trans (.kept (KeptBytes.store ..))).trans cb

theorem regular {c o log} (post : Fread.Timer.regularSpec.post c o log) : SpaceKeep c.mem o.store := by
  obtain ⟨nominal, _, res, _, late, _⟩ := post
  refine (?_ : SpaceKeep c.mem nominal.store).trans (.timers late)
  cases res with
  | full hist _ => exact SpaceKeep.history hist
  | sticky hist _ stopped _ =>
    obtain ⟨_, mode, _, store⟩ := stopped
    rw [store]; exact (SpaceKeep.history hist).trans (.kept mode.frame)
  | stopped hist _ step _ store _ =>
    rw [store]
    obtain ⟨o', mode, _, _, child⟩ := step.oriented
    have cb := SpaceKeep.readFileTimer step.result step.ready
    rw [child.memory] at cb
    exact (((SpaceKeep.history hist).trans (.kept mode.frame)).trans
      (.kept (KeptBytes.store ..))).trans cb

end SpaceKeep

/-- `fread` keeps the address space. -/
theorem freadSpace {c o log} (post : Fread.Timer.regularSpec.post c o log) :
    Memory.space o.store = Memory.space c.mem := by
  have h := congrArg (fun s : Option AddressSpace => s.getD {}) (SpaceKeep.regular post : o.store.currentSpace? = c.mem.currentSpace?)
  exact h

end ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadExtra
