import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- PID 1's row after a fork reply is its old row up to the flag a successful fork clears
(`forkSettled`, lean-x86). -/
theorem ForkOutcome.parent {k : KernelData} {r} (h : ForkOutcome k r) :
    (r.kernel.task? pid1).map forkSettled = (k.task? pid1).map forkSettled := by
  cases h with
  | refused same _ => rw [same]
  | @made n p pr sp files child group found _ _ born _ _ _ =>
    have diff : (⟨n⟩ : Tid) ≠ pid1 := by
      intro eq
      have equal : n = 1 := congrArg Tid.val eq
      have := born.fresh
      omega
    obtain ⟨o, cur, _⟩ := born.tasks
    rw [born.task?_eq cur, if_neg diff]
    split
    · rw [found]; rfl
    · rfl

/-- Rows needed to carry isolation of any existing parent page over a successful fork. -/
structure ForkIsolationRows (k u : KernelData) (tid : Tid) (born : Task) : Prop where
  space : u.space? ⟨0⟩ = k.space? ⟨0⟩
  files : u.fileSystem = k.fileSystem
  freshSpace : born.space ≠ ⟨0⟩
  onlyPeer : ∀ id t, id ≠ pid1 → u.task? id = some t → id = tid

/-- The child observed in a positive reply reads the duplicated parent space in the actual
successor, after PID 1 has returned from the syscall. -/
theorem fork_storage_rows {h s w u es answers tid args} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) :
    ∃ parent sp born, s.external.task? pid1 = some parent ∧ s.external.space? parent.space = some sp ∧
      u.external.task? tid = some born ∧ u.external.space? born.space = some (sp.duplicate s.external.backing).1 ∧
      u.external.backing = (sp.duplicate s.external.backing).2 ∧ ForkIsolationRows s.external u.external tid born := by
  rcases fork_observation_origin seen rfl rfl with ⟨_, _, call, pending, number⟩ | ⟨_, _, _, _, bad, _⟩
  case inr => contradiction
  have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq number
  have image {r} (ran : Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :=
    (fork_result_storage mi call nr (nr ▸ ran)).2
  have quiet {r} (ran : Syscalls.execute s.external 57 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
      ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false := by
    intro t hit
    obtain ⟨t0, was, same⟩ := forkSettled_found (image ran).1.parent hit
    have quiet := inv.endpoint.pid1Quiet.not_pending was
    have notify := (mi.pid1.settled _ was).notify
    exact ⟨(congrArg Task.signalPending same).trans quiet, (congrArg Task.rseqNotify same).trans notify⟩
  obtain ⟨r,v,ran,out,observed⟩ := fork_reply_observed_value inv pending nr (fun _ run => quiet run) step
  have signed : v.toInt = Int.ofNat tid.val := by
    have eq := congrArg (fun c : Option Call => c.bind Call.result) (observed.symm.trans seen)
    exact Option.some.inj eq
  obtain ⟨actual,dispatch,done_⟩ := launch_reply_dispatch inv pending step
  rw [nr,ran] at dispatch
  cases Except.ok.inj dispatch
  obtain ⟨caller,after_⟩ := Contracts.Attempt.complete_returns out (quiet ran) done_
  obtain ⟨result, fs⟩ := image ran
  cases result with
  | refused _ reason =>
    obtain ⟨err, result⟩ := reason
    cases Syscalls.Outcome.returns.inj (out.symm.trans result)
    change (BitVec.ofInt 64 (-(err.val : Int))).toInt = _ at signed
    obtain ⟨lo,hi⟩ := err.property
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at signed
    have nonneg : 0 ≤ Int.ofNat tid.val := Int.natCast_nonneg _
    omega
  | @made n parent proc sp files born group present vm _ made backing hi result =>
    cases Syscalls.Outcome.returns.inj (out.symm.trans result)
    unfold pidMaxLimit at hi
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at signed
    have num : n = tid.val := Int.ofNat_inj.mp signed
    subst n
    have other : tid ≠ pid1 := by
      rintro rfl; change 1 < 1 at child; omega
    have post : u.external = r.kernel.setTask pid1 {caller.task with phase := .user} := after_ ▸ rfl
    refine ⟨parent, sp, born, present, vm, ?_, ?_, post ▸ backing, ?_⟩
    · rw [post, task?_setTask, ite_eq_right (Ne.symm other)]
      exact made.task?_new
    · simp only [post, KernelData.setTask, KernelData.space?, made.spaces,
        Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
    · have nz : born.space ≠ ⟨0⟩ := by
        intro eq
        have val := congrArg AddressSpaceId.val eq
        rw [made.space] at val
        change 1 + _ = 0 at val
        omega
      refine ⟨?_, post ▸ fs, nz, ?_⟩
      · simp only [post, KernelData.setTask, KernelData.space?, made.spaces,
          Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
        split
        · rename_i eq
          have : born.space.val = 0 := Std.LawfulEqCmp.eq_of_compare (cmp := compare) (α := Nat) (by simpa [compare, instOrdAddressSpaceId.ord] using eq)
          exact (nz (congrArg AddressSpaceId.mk this)).elim
        · rfl
      · intro id t off row
        rw [post, task?_setTask, ite_eq_right (Ne.symm off)] at row
        rw [made.task?_eq call.selected, if_neg (Ne.symm off)] at row
        split at row
        · exact (by assumption : (⟨tid.val⟩ : Tid) = id).symm
        · obtain ⟨_, facts⟩ := mi.procs
          exact (off ((facts.fork call pending nr).onlyTask _ _ row)).elim

theorem fork_storage {h s w u es answers tid args} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) :
    ∃ parent sp born, s.external.task? pid1 = some parent ∧ s.external.space? parent.space = some sp ∧
      u.external.task? tid = some born ∧ u.external.space? born.space = some (sp.duplicate s.external.backing).1 ∧
      u.external.backing = (sp.duplicate s.external.backing).2 := by
  obtain ⟨parent, sp, born, found, vm, row, copy, backing, _⟩ := fork_storage_rows inv mi step seen child
  exact ⟨parent, sp, born, found, vm, row, copy, backing⟩

end ProvableZdr.Gate.Proof.KernelFrame
