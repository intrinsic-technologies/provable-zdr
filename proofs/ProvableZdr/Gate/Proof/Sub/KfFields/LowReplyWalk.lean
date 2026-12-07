import ProvableZdr.Gate.Proof.Machine.Cut.LowResume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Cut LowResume

/-- The accepted body keeps the low page entries absent. Its prefix facts also
rule out a change by the driver sweep on syscall return. -/
abbrev BodyResult (k : KernelData) := LowAbsent k ∧ PrefixData k

theorem of_layout {k u : KernelData} (pk : PrefixData k) (post : PrefixData u)
    (floor : Floor0 k) (layout : Space0Layout k u) : BodyResult u :=
  ⟨low_of_floor0 pk post layout floor, post⟩

/-- A retry only grows a certified stack. The successful iteration may use its
own handler-specific frame for the final kernel. -/
theorem growing {α : Type} {op : SysM α} {I : KernelData → Prop}
    (growInv : ∀ k sp start count (stack : AddressSpace.Mapping), PrefixData k → I k →
      ValidGrowthTarget k sp start count →
      k.mappingAt? ⟨sp⟩ ((start + count) * BackingStore.pageSize) = some stack →
      I (StackGrowth.grow k ⟨sp⟩ start count stack.permissions stack.kind))
    (grew : ∀ {ctx sp start count rem}, PrefixData ctx.kernel → I ctx.kernel →
      op.run ctx = .error (.input (.grewStack sp start count rem)) →
      ValidGrowthTarget ctx.kernel sp start count)
    (finish : ∀ {ctx next v}, PrefixData ctx.kernel → I ctx.kernel → Floor0 ctx.kernel →
      op.run ctx = .ok (v, next) → BodyResult next.kernel)
    {ctx next v} (pk : PrefixData ctx.kernel) (inv : I ctx.kernel) (floor : Floor0 ctx.kernel)
    (ran : (growingStacks op).run ctx = .ok (v, next)) : BodyResult next.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran pk inv floor
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · rename_i sp start count rem retry
      dsimp only at ran
      split at ran
      · rename_i stack boundary
        have valid := grew pk inv retry
        exact ih _ (KernelFrame.prefix_at_growth pk valid boundary)
          (growInv _ _ _ _ _ pk inv valid boundary) (floor0_grow floor valid boundary) _ ran
      · contradiction
    · rename_i value mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact finish (next := mid) pk inv floor accepted
    · contradiction

theorem yields {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α} {post : α → Prop}
    (body : KCur.Yields P cur op post) {ctx next v} (pk : PrefixData ctx.kernel)
    (hc : ctx.kernel.current = cur) (floor : Floor0 ctx.kernel)
    (ran : op.run ctx = .ok (v, next)) : BodyResult next.kernel := by
  obtain ⟨_, kept, layout, _⟩ := body.ok pk hc ran
  exact of_layout pk (kept.prefixData pk) floor layout

theorem growing_yields {P : Nat → Prop} {cur : Option Tid} {α : Type} {op : SysM α} {post : α → Prop}
    (body : KCur.Yields P cur op post) {ctx next v} (pk : PrefixData ctx.kernel)
    (hc : ctx.kernel.current = cur) (floor : Floor0 ctx.kernel)
    (ran : (growingStacks op).run ctx = .ok (v, next)) : BodyResult next.kernel :=
  growing (I := fun k => k.current = cur)
    (fun _ _ _ _ _ _ current _ _ => (Quiet.grow ..).current.trans current)
    (fun pk current retry => body.grew pk current retry)
    (fun pk current floor accepted => yields body pk current floor accepted) pk hc floor ran

theorem «ends» {P : Nat → Prop} {cur : Option Tid} {op : SysM Outcome} {ctx next v}
    (body : KCur.Ends P cur ctx.kernel op) (pk : PrefixData ctx.kernel)
    (hc : ctx.kernel.current = cur) (floor : Floor0 ctx.kernel)
    (ran : op.run ctx = .ok (v, next)) : BodyResult next.kernel := by
  obtain ⟨kept, layout, _⟩ := body.ok pk hc (.refl ..) (.refl _) (.refl _) ran
  exact of_layout pk (kept.prefixData pk) floor layout

theorem growing_ends {P : Nat → Prop} {cur : Option Tid} {op : SysM Outcome}
    (body : ∀ k, KCur.Ends P cur k op) {ctx next v} (pk : PrefixData ctx.kernel)
    (hc : ctx.kernel.current = cur) (floor : Floor0 ctx.kernel)
    (ran : (growingStacks op).run ctx = .ok (v, next)) : BodyResult next.kernel :=
  growing (I := fun k => k.current = cur)
    (fun _ _ _ _ _ _ current _ _ => (Quiet.grow ..).current.trans current)
    (fun pk current retry => (body _).grew pk current (.refl ..) (.refl _) (.refl _) retry)
    (fun pk current floor accepted => «ends» (body _) pk current floor accepted) pk hc floor ran

/-- In a reached kernel the post-return driver sweep leaves the accepted body's kernel intact. -/
theorem dispatch {k : KernelData} {nr raw answers cpu r handler} (which : catalog.lookup nr = some handler)
    (body : ∀ {out last}, (handler raw).run ⟨k, answers, [], none, cpu⟩ = .ok (out, last) →
      BodyResult last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : BodyResult r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, first, tail⟩ := run_bind_ok whole
  have post := body first
  dsimp only at tail
  split at tail
  · obtain ⟨task, c1, got, tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask got).1] at tail
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok tail
    change Kvm.releaseUnheld task.space mid = .ok (_, c2) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ post.2.noKvm.allKvmReferenced] at sweep
    obtain ⟨_, same⟩ := Prod.mk.inj (Except.ok.inj sweep)
    rw [← same] at tail
    exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ post
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ post

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
