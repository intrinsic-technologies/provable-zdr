import ProvableZdr.Llama2c.Parts.Encode.EncodeTransport.Account

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace EncodeTransport

open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

private theorem instructionWithStore {u : Thread KernelData} (h : Instruction u) (k : KernelData) :
    Instruction (u.withStore k) :=
  ⟨h.member, h.reach, h.stack, h.inside, h.writes, h.timers, fun ag run => h.observe ag run⟩

/-- An instruction path with per-source coverage ready for step-by-step replay and timer expiry. -/
private inductive Covered : Thread KernelData → Thread KernelData → Prop where
  | done (u) : Covered u u
  | step {u v w} (inst : Instruction u) (go : u.step Img.image = .next v) (rest : Covered v w) :
      Covered u w

private theorem Covered.ofPath {a b} (h : Path a b) : Covered a b := by
  obtain ⟨n, steps, cov⟩ := h
  induction steps with
  | zero => exact .done _
  | @succ k u v w go rest ih =>
    exact .step (cov 0 u (Nat.zero_lt_succ k) (.zero u)) go
      (ih (fun i t hi ht => cov (i + 1) t (Nat.succ_lt_succ hi) (.succ go ht)))

private theorem Covered.expire {u v} (h : Covered u v)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    Covered (u.withStore (expiredKernel u.cursor.store file st dl tm))
      (v.withStore (expiredKernel v.cursor.store file st dl tm)) := by
  induction h with
  | done => exact .done _
  | step inst go _ ih =>
    exact .step (instructionWithStore inst _) (stepExpiredOfLocal inst.timers go file st dl tm) ih

private theorem Covered.files {u v} (h : Covered u v) :
    v.cursor.store.openFiles = u.cursor.store.openFiles := by
  induction h with
  | done => rfl
  | step _ go _ ih => exact ih.trans (by rw [thread_step_store go])

end EncodeTransport

/-- Transport the exact paid fixed list and visits across every pure instruction and timer prefix. -/
theorem encodeTransport {l ds H} (cut : CutState l .chat ds H) (pureLocal : ChatPureLocal) :
    Transport l ds H := by
  intro J fixed visits p x a b acct cap run path ne
  let R : ChatPred := fun q z =>
    ∃ u v m, Account l ds J fixed visits q z ∧ Running z l.tid u ∧
      TimersExpired b.cursor.store m ∧ Instruction u ∧ u.step Img.image = .next v ∧
      EncodeTransport.Covered v (b.withStore m)
  refine ⟨R, ?_, ?_⟩
  · cases cov : EncodeTransport.Covered.ofPath path with
    | done => exact (ne rfl).elim
    | step inst go rest =>
      exact ⟨a, _, b.cursor.store, acct, run, .refl _, inst, go,
        (Thread.withStore_eq_self (t := b) rfl).symm ▸ rest⟩
  rintro q z ⟨u, v, m, hAcct, ru, times, inst, step, rest⟩
  have rel := ScratchDepth.Interior.running_relation hAcct.agrees ru
  obtain ⟨pc, decode⟩ := inst.observe (l := l) (k := u.cursor.store) hAcct.agrees
    (by rw [Thread.withStore_eq_self (t := u) rfl]; exact ru)
  have away : ¬ Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ q) :=
    Llama2c.Main.BuildTokenizerSampler.MallocReach.noPublic (hAcct.machine ▸ pc)
  have writes : ChatWrites l z := by
    intro y i w w' rw_ move go
    cases rw_.thread_eq ru
    obtain ⟨_, go', after, _⟩ := Img.instrs.run_step move hAcct.agrees ru i
    rw [go] at go'
    cases go'
    have m' := (ScratchDepth.Interior.running_relation
      (hAcct.agrees.of_step Img.instrs.runRule go) after).store
    have files : Llama2c.Main.BuildTokenizerSampler.Files z.machine.external u.cursor.store := by
      rw [rel.store]
      exact ⟨hAcct.phys.kernel.filesApart, rfl, fun _ _ _ _ => rfl⟩
    unfold Ladder.FileSystemUnchanged
    rw [← m']
    exact (inst.writes.next files move).2
  refine ⟨EncodeTransport.reachedPointOf hAcct cap ru inst.member inst.reach inst.stack inst.inside pc decode writes pureLocal, ?_⟩
  intro d y _ go _
  rcases hAcct.agrees.lone_running Img.instrs ru hAcct.phys.only step d with reject | ⟨rfl, sched⟩ |
    ⟨i, y', rfl, actual, rv, ag, _, _⟩ | ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
  · rw [reject] at go; cases go
  · rw [sched] at go; cases go
    exact .inl ⟨u, v, m,
      EncodeTransport.accountNext cut hAcct away hAcct.phys sched (fun _ => rfl),
      ru, times, inst, step, rest⟩
  · rw [go] at actual; cases actual
    have mem := thread_step_store step
    have pages := Llama2c.Main.BuildTokenizerSampler.threadNextPage step
    rw [rel.store, (ScratchDepth.Interior.running_relation ag rv).store] at mem pages
    have nextAcct := EncodeTransport.accountNext cut hAcct away
      (hAcct.phys.of_userStep mem pages (writes ru step go)) go (fun _ => rfl)
    cases rest with
    | done =>
      have eqStore : m = y.machine.external :=
        (ScratchDepth.Interior.running_relation ag rv).store
      rw [eqStore] at rv times
      exact .inr ⟨nextAcct, rv, times⟩
    | step newInst newStep tail =>
      exact .inl ⟨_, _, m, nextAcct, rv, times, newInst, newStep, tail⟩
  · rcases hAcct.agrees.trigger_every file answers with reject |
      ⟨opened, st, dl, tm, found, type_, armed, fired, _⟩
    · rw [reject] at go; cases go
    rw [fired] at go; cases go
    have openFiles : v.cursor.store.openFiles = u.cursor.store.openFiles := by
      rw [thread_step_store step]
    have same : m.openFiles = z.machine.external.openFiles :=
      rest.files.trans (openFiles.trans (congrArg KernelData.openFiles rel.store))
    have moved := Llama2c.Main.BuildTokenizerSampler.stepExpiredOfLocal inst.timers step file st dl tm
    have run' := ru.expired file st dl tm
    rw [← rel.store] at run'
    have nextAcct := EncodeTransport.accountNext cut hAcct away
      (hAcct.phys.of_expiry hAcct.agrees fired) fired (fun _ => rfl)
    exact .inl ⟨_, _, expiredKernel m file st dl tm, nextAcct, run',
      times.appendExpiry tm (same ▸ found) type_ armed,
      EncodeTransport.instructionWithStore inst _, moved, rest.expire file st dl tm⟩
  · have bad := engine_reap_noExternalZombie (p := P) pid hAcct.phys.noExternalZombie
    rw [(step_next go).1] at bad; cases bad
  · have bad := engine_network_absent (p := P) id event (hAcct.phys.kernel.socketAbsent id)
    rw [(step_next go).1] at bad; cases bad
  · exact (engine_externalPipeEnd_ne_next (step_next go).1).elim

end ProvableZdr.Llama2c.Parts.Encode
