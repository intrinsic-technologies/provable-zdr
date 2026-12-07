import ProvableZdr.Gate.Proof.Files.Attempts

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- External writes during a generated instruction preserve the allocation
cursor's lower bound. Exception delivery may also trap the selected user task. -/
structure GeneratedExternal (k u : KernelData) : Prop where
  changes : ∃ b : BackingStore,
    let next := {k with backing := b}
    u = next ∨ ∃ (tid : Tid) (t : Task) (trap : Trap),
      next.current = some tid ∧ next.task? tid = some t ∧ t.phase = .user ∧
      u = next.setTask tid {t with phase := .trapped trap}
  cursor : k.backing.nextPage ≤ u.backing.nextPage

/-- A successful copy-on-write repair between generated instruction attempts
allocates precisely one backing page. -/
theorem repairWrite_cursor {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) :
    u.backing.nextPage = k.backing.nextPage + 1 := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,t,_,m,_,_,_,after,copy,rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨sp,_,⟨mapping,store⟩,copied,rfl⟩ := copy
  unfold AddressSpace.copyFilePage at copied
  split at copied <;> try contradiction
  split at copied <;> try contradiction
  cases copied
  rfl

/-- Unary platform-hook premise for the timestamp binding and delivery mode
used by each attempted instruction, including retries. -/
def GeneratedPlatformFrame : Prop := ∀ (s u : KernelState) (tsc : BitVec 64) (fault : Bool),
  letI : X86.Machine.Bindings := {P.bindings with timestamp := fun {_} => ⟨pure tsc⟩}
  X86.Machine.step s (Attempt.translation fault) Attempt.delivery {} = some (.next u) →
    GeneratedExternal s.external u.external

theorem GeneratedExternal.copyFrame {k u : KernelData} (frame : GeneratedExternal k u) :
    CopyFrame k u := by
  obtain ⟨b,change⟩ := frame.changes
  have writes : CopyFrame k {k with backing := b} :=
    ⟨rfl,rfl,fun refs => ⟨refs.tree,refs.cwd,refs.opened,refs.spaces,refs.execs⟩⟩
  rcases change with rfl | ⟨tid,t,trap,_,_,_,rfl⟩
  · exact writes
  · exact writes.trans (.setTask _ _ _)

theorem generatedStepFrame_of_platform (frame : GeneratedPlatformFrame) : GeneratedStepFrame :=
  fun s u tsc fault step => (frame s u tsc fault step).copyFrame

end ProvableZdr.Gate.Proof.Files
