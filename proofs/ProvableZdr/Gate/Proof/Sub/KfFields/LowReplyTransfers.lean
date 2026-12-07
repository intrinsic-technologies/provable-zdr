import ProvableZdr.Gate.Proof.Sub.KfFields.LowReplyCalls

namespace ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup
open Cut.LowResume KCur

private theorem grow_all {k : KernelData} {sp start count} {stack : AddressSpace.Mapping}
    (target : ValidGrowthTarget k sp start count)
    (boundary : k.mappingAt? ⟨sp⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    AvoidRel (fun _ => True) k (StackGrowth.grow k ⟨sp⟩ start count stack.permissions stack.kind) := by
  by_cases peer : (⟨sp⟩ : AddressSpaceId) ≠ ⟨0⟩
  · exact AvoidRel.grow_peer _ _ peer ..
  · have zero : sp = 0 := congrArg AddressSpaceId.val (Classical.not_not.mp peer)
    subst sp
    exact AvoidRel.grow_zero boundary (fun _ => target)

/-- Read, write and ioctl retain their descriptor or target facts at each retry.
Their accepted body already records the page domain on successful operations. -/
theorem growing_start {P : Nat → Prop} {cur : Option Tid} {I : KernelData → Prop} {op : SysM Outcome}
    (body : PrefixTransfers.AtStart P cur I op)
    (keep : ∀ k id start count perm kind, PrefixData k → I k →
      AvoidRel (fun _ => True) k (StackGrowth.grow k id start count perm kind) →
      I (StackGrowth.grow k id start count perm kind))
    (layout : ∀ {c last out}, PrefixData c.kernel → c.kernel.current = cur → I c.kernel →
      op.run c = .ok (out, last) → Space0Layout c.kernel last.kernel)
    {ctx next out} (pk : PrefixData ctx.kernel) (hc : ctx.kernel.current = cur)
    (initial : I ctx.kernel) (floor : Floor0 ctx.kernel)
    (ran : (growingStacks op).run ctx = .ok (out, next)) : BodyResult next.kernel := by
  refine growing (I := fun k => k.current = cur ∧ I k) ?_ ?_ ?_ pk ⟨hc, initial⟩ floor ran
  · intro k id start count stack data h valid boundary
    exact ⟨(Quiet.grow ..).current.trans h.1, keep _ _ _ _ _ _ data h.2 (grow_all valid boundary)⟩
  · exact fun data h retry => body.grew data h.1 h.2 retry
  · intro c last out data h lower accepted
    exact of_layout data ((body.ok data h.1 h.2 accepted).1.prefixData data) lower
      (layout data h.1 h.2 accepted)

theorem read {P : Nat → Prop} {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (access : k.current ≠ some pid1 ∨ (raw.arg2.toNat + min raw.arg3.toNat Files.maxRwCount ≤ 2 ^ 64 ∧
      ∀ i < raw.arg3.toNat, ¬ P (raw.arg2.toNat + i)))
    (ran : Syscalls.execute k 0 raw answers cpu = .ok r) : BodyResult r.kernel := by
  apply dispatch (handler := fun a => growingStacks (Files.Read.execute (Files.Read.Arguments.decode a))) rfl _ ran
  intro out last wrapped
  refine growing_start ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.readBody_start) P k.current _ access) ?_ ?_ pk rfl ⟨ready, targets⟩ floor wrapped
  · exact fun _ id start count perm kind _ h _ =>
      ⟨(SideKept.grow _ id start count perm kind).ready h.1, h.2.grow id start count perm kind⟩
  intro ctx next value pk hc hinv ran
  unfold Files.Read.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  cases d with
  | none => cases ran; rw [same]; exact Space0Layout.refl _
  | some d =>
    dsimp only at ran
    have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
    have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedRead _ _ _ _ hchk).trans same
    cases checked with
    | error _ => cases ran; rw [eq1]; exact Space0Layout.refl _
    | ok acc =>
      dsimp only at ran
      have res := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
            ProvableZdr.Gate.Proof.PrefixTransfers.readTarget_cur) hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc access).ok
        pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
      exact res.2.1

theorem write {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : BodyResult r.kernel := by
  let P := NoBytes
  apply dispatch (handler := fun a => growingStacks (Files.Write.execute (Files.Write.Arguments.decode a))) rfl _ ran
  intro out last wrapped
  refine growing_start ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.writeBody_start) P k.current _) ?_ ?_ pk rfl ⟨ready, targets⟩ floor wrapped
  · exact fun _ id start count perm kind _ h _ =>
      ⟨(SideKept.grow _ id start count perm kind).ready h.1, h.2.grow id start count perm kind⟩
  intro ctx next value pk hc hinv ran
  unfold Files.Write.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  cases d with
  | none => cases ran; rw [same]; exact Space0Layout.refl _
  | some d =>
    dsimp only at ran
    have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
    have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ hchk).trans same
    cases checked with
    | error _ => cases ran; rw [eq1]; exact Space0Layout.refl _
    | ok acc =>
      dsimp only at ran
      have res := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
            ProvableZdr.Gate.Proof.PrefixTransfers.writeTarget_cur) hinv.1 hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc).ok
        pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
      exact res.2.1

theorem readv {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (peer : k.current ≠ some pid1)
    (ran : Syscalls.execute k 19 raw answers cpu = .ok r) : BodyResult r.kernel := by
  let P := NoBytes
  apply dispatch (handler := fun a => growingStacks (Files.Readv.execute (Files.Readv.Arguments.decode a))) rfl _ ran
  intro out last wrapped
  refine growing_start ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.readvBody_peer) P k.current peer _) ?_ ?_ pk rfl ⟨ready, targets⟩ floor wrapped
  · exact fun _ id start count perm kind _ h _ =>
      ⟨(SideKept.grow _ id start count perm kind).ready h.1, h.2.grow id start count perm kind⟩
  intro ctx next value pk hc hinv ran
  unfold Files.Readv.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  cases d with
  | none => cases ran; rw [same]; exact Space0Layout.refl _
  | some d =>
    dsimp only at ran
    obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
    have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedReadVector _ _ hchk).trans same
    cases checked with
    | error _ => cases ran; rw [eq1]; exact Space0Layout.refl _
    | ok _ =>
      dsimp only at ran
      have res := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
            ProvableZdr.Gate.Proof.PrefixTransfers.readvTarget_peer) hinv.1 peer hc (.refl P _) (.refl _) (.refl _) d space _ _).ok
        pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
      exact res.2.1

theorem writev {k raw answers cpu r} (pk : PrefixData k) (floor : Floor0 k)
    (ready : Files.DeliveryReady k) (targets : Transfers.CallerTargets k)
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) : BodyResult r.kernel := by
  let P := NoBytes
  apply dispatch (handler := fun a => growingStacks (Files.Writev.execute (Files.Writev.Arguments.decode a))) rfl _ ran
  intro out last wrapped
  refine growing_start ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.writevBody_start) P k.current _) ?_ ?_ pk rfl ⟨ready, targets⟩ floor wrapped
  · exact fun _ id start count perm kind _ h _ =>
      ⟨(SideKept.grow _ id start count perm kind).ready h.1, h.2.grow id start count perm kind⟩
  intro ctx next value pk hc hinv ran
  unfold Files.Writev.execute at ran
  have ran := Transfers.run_get_bind ran; dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  cases d with
  | none => cases ran; rw [same]; exact Space0Layout.refl _
  | some d =>
    dsimp only at ran
    have plain := hinv.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c1, hchk, ran⟩ := run_bind_ok ran
    have eq1 : c1.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ hchk).trans same
    cases checked with
    | error _ => cases ran; rw [eq1]; exact Space0Layout.refl _
    | ok acc =>
      dsimp only at ran
      have res := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
            ProvableZdr.Gate.Proof.PrefixTransfers.writevTarget_cur) hinv.1 hc (.refl P _) (.refl _) (.refl _) d plain space _ _ acc).ok
        pk (eq1 ▸ hc) (eq1 ▸ .refl P _) (eq1 ▸ .refl _) (eq1 ▸ .refl _) ran
      exact res.2.1

end ProvableZdr.Gate.Proof.Sub.KfFields.LowReply
