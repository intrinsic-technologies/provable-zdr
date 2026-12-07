import ProvableZdr.Gate.Proof.Sub.ChildAssembly.Handlers

/-!
# Piece G: the child's `prlimit64`

`prlimit64` 302 is `Calm`: it reads the new pair, changes a process's limits
(`Keeps.modifyProcess`) and copies the old pair out (`KernelData.copyToUser`, a `Quiet` step that
keeps the NSM log and the VMs).
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open ProvableZdr.Gate.Proof.Sub.ChildFit

variable {T : FileTableId}

namespace MiscWalk

/-! ## `prlimit64` -/

/-- lean-x86: `Choice.read` is public. -/
theorem choice_calm (arguments : Prlimit64.Arguments) (target : Prlimit64.Target)
    (newRead : Bool) :
    Calm T (Prlimit64.Choice.read arguments target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' calm_step

/-- lean-x86's copy-out (`writeUserBytesEnd`): the prefix copy is a `Quiet` step
(`keeps_copy`) from the kernel it read. -/
theorem copyEnd_calm (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Calm T (writeUserBytesEnd address bytes count full) := by
  apply CalmFrom.calm
  intro o
  unfold writeUserBytesEnd
  repeat' first
    | ((with_reducible apply CalmFrom.set)
       obtain ⟨copied, current⟩ := keeps_copy (T := T) (by assumption)
       exact fun _ => ⟨Fit.same (by assumption) copied current, Keeps.trans (by assumption) copied⟩)
    | misc_from_step

theorem copyCount_calm (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Calm T (writeUserBytesWithCount address bytes count full) := by
  unfold writeUserBytesWithCount
  exact Calm.bind (copyEnd_calm _ _ _ _) fun _ => Calm.ret _

/-- The old pair's copy-out, to a kernel `kernel` carried from `o`. lean-x86 installs
`kernel` first and copies with `writeUserBytesWithCount`. -/
theorem storePair_from {o kernel : KernelData} (address : BitVec 64) (pair : ResourceLimit)
    (count : Nat) (base : Fit T o → Fit T kernel ∧ Keeps T o kernel) :
    CalmFrom T o (Prlimit64.storePair kernel address pair count) := by
  unfold Prlimit64.storePair
  refine CalmFrom.seq (CalmFrom.set base) fun _ => ?_
  repeat' first
    | with_reducible exact CalmFrom.of_calm (copyCount_calm _ _ _ _)
    | misc_from_step

/-- A run that throws first never ends. -/
theorem throw_bind {o : KernelData} {α β : Type} (err : Stop) (f : α → SysM β) :
    CalmFrom T o ((throw err : SysM α) >>= f) := by
  intro _ ctx v last _ _ ran
  obtain ⟨_, _, bad, _⟩ := run_bind_ok ran
  cases bad

/-- The leaves of the handler once a join point `jp` is named, with `h : ∀ r, CalmFrom T o (jp r)`:
returns, throws, calls of `jp`, and the splits between them. -/
macro "prlimit_leaf " h:ident : tactic => `(tactic| repeat' first
  | with_reducible exact CalmFrom.of_calm (Calm.ret _)
  | with_reducible exact CalmFrom.of_calm (Calm.stop _)
  | with_reducible exact throw_bind _ _
  | exact $h _
  | split)

/-- Name the join point at the head of the walked term, without the ones under it. -/
macro "name_jp " x:ident : tactic => `(tactic| extract_lets -underBinder +onlyGivenNames $x:ident)

set_option maxHeartbeats 800000 in
theorem prlimit_calm (arguments : Prlimit64.Arguments) : Calm T (Prlimit64.execute arguments) := by
  apply CalmFrom.calm
  intro o
  unfold Prlimit64.execute
  name_jp jp0
  have h0 : ∀ r, CalmFrom T o (jp0 r) := by
    intro r
    dsimp -zeta only [jp0]
    refine CalmFrom.getContext _ fun c fitK keepK => ?_
    refine CalmFrom.seq (CalmFrom.of_calm Calm.task) fun caller => ?_
    refine CalmFrom.seq (CalmFrom.of_calm Calm.space) fun space => ?_
    name_jp newLimit
    clear_value newLimit
    refine CalmFrom.seq (CalmFrom.of_calm Calm.current) fun callerTid => ?_
    refine CalmFrom.seq (CalmFrom.of_calm (choice_calm _ _ _)) fun choice => ?_
    name_jp jp1
    have h1 : ∀ r, CalmFrom T o (jp1 r) := by
      intro r
      dsimp -zeta only [jp1]
      split <;> try (with_reducible exact CalmFrom.of_calm (Calm.ret _))
      split <;> try (with_reducible exact CalmFrom.of_calm (Calm.ret _))
      name_jp jp2
      have h2 : ∀ r, CalmFrom T o (jp2 r) := by
        intro r
        dsimp -zeta only [jp2]
        split <;> try (with_reducible exact CalmFrom.of_calm (Calm.ret _))
        name_jp resource
        clear_value resource
        split <;> try (with_reducible exact CalmFrom.of_calm (Calm.ret _))
        name_jp jp3
        have h3 : ∀ r, CalmFrom T o (jp3 r) := by
          intro r
          dsimp -zeta only [jp3]
          split
          · dsimp only
            prlimit_leaf r
          refine CalmFrom.seq (CalmFrom.of_calm Calm.process) fun process => ?_
          refine CalmFrom.seq (CalmFrom.of_calm (Calm.required _ _)) fun oldLimit => ?_
          name_jp jp4
          have h4 : ∀ r, CalmFrom T o (jp4 r) := by
            intro r
            dsimp -zeta only [jp4]
            -- lean-x86: the `oldLimit == 0 && count != 0` and `RLIMIT_CPU` checks come
            -- before `changed`, each with its join point.
            name_jp jp5
            have h5 : ∀ r, CalmFrom T o (jp5 r) := by
              intro r
              dsimp -zeta only [jp5]
              name_jp jp6
              have h6 : ∀ r, CalmFrom T o (jp6 r) := by
                intro r
                dsimp -zeta only [jp6]
                name_jp changed
                have hc : Fit T o → Fit T changed ∧ Keeps T o changed := by
                  intro _
                  simp only [changed]
                  split
                  · exact ⟨fitK, keepK⟩
                  · exact ⟨fitK.same (Keeps.modifyProcess _ _ _) rfl,
                      keepK.trans (Keeps.modifyProcess _ _ _)⟩
                clear_value changed
                split
                · unfold applyEffect
                  repeat' first
                    | ((with_reducible apply CalmFrom.set); exact hc)
                    | misc_from_step
                · exact storePair_from _ _ _ hc
              clear_value jp6
              prlimit_leaf h6
            clear_value jp5
            prlimit_leaf h5
          clear_value jp4
          prlimit_leaf h4
        clear_value jp3
        repeat' first
          | with_reducible exact CalmFrom.of_calm (Calm.ret _)
          | exact h3 _
          | (refine CalmFrom.seq (CalmFrom.of_calm (Calm.required _ _)) fun _ => ?_)
          | split
      clear_value jp2
      prlimit_leaf h2
    clear_value jp1
    prlimit_leaf h1
  clear_value jp0
  split
  · exact CalmFrom.seq (CalmFrom.of_calm (access _ _ _)) h0
  · exact h0 _

end MiscWalk

open MiscWalk

/-- `prlimit64` 302 of a child. -/
theorem prlimitPiece : Pid1HoldsSockets → ChildCallQuiet 302 := by
  intro held h s w tid answers r call inv mi child gateClass selected pending number ran
  obtain ⟨init, initFound, fit⟩ := fit_at held inv mi child selected
  rw [number] at ran
  have which : catalog.lookup 302 = some (Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) := rfl
  exact execute_calm which fit (Dup2Walk.map _ (Calm.growing (prlimit_calm _))) ran

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
