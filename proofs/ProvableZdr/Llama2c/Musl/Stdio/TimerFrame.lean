import ProvableZdr.Llama2c.Basic.ReachableTimers
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Llama2c.Musl.Stdio

open LinuxUser LinuxUserPrelude LinuxUserProofs.VM

/-- Expiring unrelated timers preserves the full regular-file description,
    including its offset, at every point of an ordinary stdio call. -/
theorem expiredRegular {k k' : KernelData} (h : TimersExpired k k')
    {id : OpenFileId} {f : OpenFile} {inode : FileId}
    (present : k.openFiles.openFiles.get? id = some f) (regular : f.target = .file inode) :
    k'.openFiles.openFiles.get? id = some f := by
  induction h with
  | refl => exact present
  | @expire k k' timer opened state deadline time found target armed rest ih =>
    apply ih
    have different : id ≠ timer := by
      rintro rfl
      obtain rfl := Option.some.inj (present.symm.trans found)
      rw [regular] at target
      contradiction
    rw [expiredKernel_openFile present timer state deadline time]
    have keep : expiredOpenTarget timer state deadline id f.target = f.target := by
      simp [expiredOpenTarget, different, regular]
    rw [keep]

/-- The reader's open, seek and mmap pathname and mount facts, host
    settings and descriptor table remain available through timer expiries. -/
theorem expiredFileFrame {k k' : KernelData} (h : TimersExpired k k') :
    k'.fileSystem = k.fileSystem ∧ k'.hostFacts = k.hostFacts ∧
    k'.fileTables = k.fileTables ∧ k'.fsContexts = k.fsContexts := by
  induction h with
  | refl => exact ⟨rfl,rfl,rfl,rfl⟩
  | expire _ _ _ _ _ ih => exact ih

theorem expiredSelection {k k' : KernelData} (h : TimersExpired k k') :
    k'.currentFileTable? = k.currentFileTable? ∧ k'.spaces = k.spaces := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | expire _ _ _ _ _ ih => exact ih

theorem expiredCurrentQuiet {k k' : KernelData} (h : TimersExpired k k') (quiet : CurrentQuiet k) :
    CurrentQuiet k' := by
  induction h with
  | refl => exact quiet
  | expire _ _ _ _ _ ih => exact ih (currentQuiet_expiredKernel quiet _ _ _ _)

theorem expiredHandler {k k' : KernelData} (h : TimersExpired k k') {tid pc} :
    HandlerAt k' tid pc ↔ HandlerAt k tid pc := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih.trans (handlerAt_expiredKernel ..)

theorem expiredNoKvm {k k' : KernelData} (h : TimersExpired k k') (quiet : NoKvm k) :
    NoKvm k' := by
  induction h with
  | refl => exact quiet
  | expire _ _ _ _ _ ih => exact ih (noKvm_expiredKernel quiet _ _ _ _)

/-- Every timer that is still armed at the end of an expiry history was
    already armed in the same open description at the start. -/
theorem expiredArmedSource {k k' : KernelData} (h : TimersExpired k k') {id f ts dl}
    (present : k'.openFiles.openFiles.get? id = some f)
    (target : f.target = .timerfd ts) (armed : ts.timer = .armed dl) :
    k.openFiles.openFiles.get? id = some f := by
  induction h with
  | refl => exact present
  | @expire k k' timer opened state deadline time found kind was rest ih =>
    have after := ih present
    have test : isArmed f = true := by simp [isArmed, target, armed]
    have hit : (armedTimers (expiredKernel k timer state deadline time))[id]? = some f := by
      rw [Std.TreeMap.get?_eq_getElem?] at after
      simp [armedTimers, after, test]
    have erased := (armedTimers_expired k timer state deadline time).getElem?_eq (k := id)
    rw [hit] at erased
    by_cases same : timer = id
    · subst timer
      simp at erased
    · rw [Std.TreeMap.getElem?_erase] at erased
      simp [same] at erased
      unfold armedTimers at erased
      rw [Std.TreeMap.getElem?_filter'] at erased
      cases old : k.openFiles.openFiles[id]? with
      | none => simp [old] at erased
      | some obj =>
        cases on_ : isArmed obj <;> simp [old, Option.filter, on_] at erased
        simp [Std.TreeMap.get?_eq_getElem?, old, erased]

/-- Scheduling expiries cannot arm a descriptor reachable from the stdio
    process. The descriptor table is unchanged and every still-armed file
    came from that very description before the expiry history. -/
theorem expiredReachableTimers {s : KernelState} {k : KernelData} {tid : Tid}
    (h : TimersExpired s.external k) (quiet : ReachableTimersQuiet s tid) :
    ReachableTimersQuiet {s with external := k} tid := by
  intro fd f ts dl lookup target armed
  apply quiet fd f ts dl _ target armed
  have tasks : k.task? tid = s.external.task? tid := by
    simp [KernelData.task?, h.memory.2.2.2]
  have tables (t) : k.fileTable? t = s.external.fileTable? t := by
    simp [KernelData.fileTable?, (expiredFileFrame h).2.2.1]
  unfold descriptorFile? at lookup ⊢
  simp only [tasks, tables] at lookup
  cases t : s.external.task? tid <;> simp [t] at lookup ⊢
  rename_i task
  cases tbl : s.external.fileTable? task.fileTable <;> simp [tbl] at lookup ⊢
  rename_i table
  cases d : table.descriptors[fd]? <;> simp [d] at lookup ⊢
  simpa only [← Std.TreeMap.get?_eq_getElem?] using
    expiredArmedSource h (by simpa only [Std.TreeMap.get?_eq_getElem?] using lookup) target armed

end ProvableZdr.Llama2c.Musl.Stdio
