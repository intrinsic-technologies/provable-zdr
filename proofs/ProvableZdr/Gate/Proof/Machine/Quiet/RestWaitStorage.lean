import ProvableZdr.Gate.Proof.Machine.Quiet.RestScalarStorage
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Reaping changes which wait entries refer to a dead child. It preserves
the address space of every task that remains. -/
private theorem reap_storage {base k} (old : OutputStorage base k) (id parent : ProcessId) (account : ResourceUsage) :
    OutputStorage base ((k.reapProcess id).modifyProcess parent
      (fun p => {p with reapedUsage := p.reapedUsage.add account})) := by
  apply old.same (u := (k.reapProcess id).modifyProcess parent fun p => {p with reapedUsage := p.reapedUsage.add account}) rfl rfl _ rfl ⟨old.free.files,old.free.vms⟩
  intro t row
  change (k.reapProcess id).task? pid1 = some t at row
  simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at row
  obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp row
  have space := old.valid.pid1Space prior found
  repeat' first | exact space | split

theorem wait_scan_storage {base ctx last target status usage out nohang} (old : OutputStorage base ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target status usage nohang).run ctx = .ok (out,last)) :
    ImageStorage base last.kernel ∧ VM.NoKvm last.kernel := by
  let R (k u : KernelData) := ∀ {b}, OutputStorage b k → OutputStorage b u
  apply Procs.WaitCall.scan_with (R := R) (Q := fun _ c => ImageStorage base c.kernel ∧ VM.NoKvm c.kernel)
    (fun _ => fun {_} hold => hold) _ _ _ _ _ ran
  · intro k c u bytes v before copy b kept
    exact OutputStorage.write _ _ _ (before kept) copy
  · intro c u word v copy b kept
    exact OutputStorage.scalar 4 _ _ kept copy
  · intro u v same
    rw [same]
    exact ⟨old.image,old.free⟩
  · intro u out blocked
    obtain ⟨_,tid,t,en,_,_,_,post⟩ := Contracts.Attempt.block_run_frame blocked
    rw [post]
    exact ⟨old.image.trans (.same rfl rfl),old.free.files,old.free.vms⟩
  · intro u v caller id group account _ _ _ _ copied
    have after := copied (reap_storage old id caller.process account)
    exact ⟨after.image,after.free⟩

private theorem wait_body_storage {base} (raw : RawArguments) :
    Execs.Outcomes (OutputStorage base) (fun _ k => ImageStorage base k ∧ VM.NoKvm k) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible apply Execs.Outcomes.ret (fun _ h => ⟨h.image,h.free⟩)
    | with_reducible apply Execs.Outcomes.stop_bind
    | with_reducible apply Execs.Outcomes.stop
    | split
  all_goals
    intro ctx last out kept ran
    exact wait_scan_storage kept ran

private theorem wait_body_growth {raw : RawArguments} {ctx : Context} {sid start count rem}
    (pk : PrefixData ctx.kernel) (on : ctx.kernel.current = some pid1)
    (failed : (Wait4.execute raw).run ctx = .error (.input (.grewStack sid start count rem))) :
    ValidGrowthTarget ctx.kernel sid start count := by
  suffices walk : KCur.Ends (fun _ => False) (some pid1) ctx.kernel (Wait4.execute raw) from
    walk.grew pk on (.refl _ _) (.refl _) (.refl _) failed
  unfold Wait4.execute
  repeat' first
    | with_reducible exact PrefixSyscalls.doWait_cur _ _ _ _ _ _ _ (.inr (.inr fun _ _ => id)) (.inr (.inr fun _ _ => id))
    | kcur_ends_step
    | kcur_from_step

theorem wait_reply_storage {k : KernelData} {raw answers cpu r} (pk : PrefixData k) (cur : k.current = some pid1)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) : ImageStorage k r.kernel := by
  obtain ⟨last,wrapped,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun a => growingStacks (Wait4.execute a)) rfl ran
  have frame := ImageStorage.growing_at (ctx := ⟨k,answers,[],none,cpu⟩) (op := Wait4.execute raw)
    (some pid1) cur wait_body_growth
    (fun data on actual => wait_body_storage raw (OutputStorage.start data on) actual) pk wrapped
  exact (release frame.2) ▸ frame.1

end ProvableZdr.Gate.Proof.QuietRest
