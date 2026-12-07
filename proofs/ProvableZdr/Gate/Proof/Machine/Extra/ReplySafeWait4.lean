import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafePipe
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Reply
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Live
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Contracts.Attempt Procs.Retry.Write

private def WaitValue : Outcome → Prop
  | .returns v => Errno.restartCode? v = none
  | .blocked => True
  | _ => False

private theorem pidValue {n : Nat} (small : n < pidMaxLimit) : Errno.restartCode? (BitVec.ofNat 64 n) = none := by
  have sign : (BitVec.ofNat 64 n).toInt = Int.ofNat n := by
    unfold pidMaxLimit at small
    rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
    simp
    omega
  unfold Errno.restartCode?
  rw [List.find?_eq_none]
  intro e _
  have ne : e.result ≠ BitVec.ofNat 64 n := by
    intro eq
    have neg : e.result.toInt < 0 := by
      obtain ⟨v,h₁,h₂⟩ := e
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [Errno.result,BitVec.toNat_ofInt]
      have m : (-Int.ofNat v) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - v := by
        simp only [Int.ofNat_eq_natCast, Int.natCast_pow]
        omega
      split <;> omega
    rw [eq,sign] at neg
    exact (Int.not_lt_of_ge (Int.natCast_nonneg _)) neg
  simpa using ne

private theorem returnedWaitValue {v} (ok : Errno.restartCode? v = none) : WaitValue (.returns v) := ok

private theorem waitScanValue {c last : Context} {target status usage out nohang}
    (bounded : ∀ id g, c.kernel.process? id = some g → id.val < pidMaxLimit)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target status usage nohang).run c = .ok (out,last)) : WaitValue out := by
  rw [doWait_def] at ran
  obtain ⟨caller, m, got, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨same, lookup⟩ := getCurrentTask_run got
  subst m
  have body := Transfers.run_get_bind tail
  dsimp only at body
  split at body
  · cases target <;> dsimp only at body <;>
      repeat' first
        | (rw [(pure_run body).1]; apply returnedWaitValue; decide)
        | (rw [block_run body]; trivial)
        | split at body
  · rename_i first rest choices
    obtain ⟨⟨pid,zombie,code⟩, m, choice, body⟩ := run_bind_ok body
    have mem := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4Reply
      ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Reply.select_member) choice
    rw [← choices] at mem
    obtain ⟨⟨id,g⟩, member, statusEq⟩ := List.mem_filterMap.mp mem
    obtain ⟨inside,parent⟩ := List.mem_filter.mp member
    obtain ⟨exitCode,died,eq⟩ := Option.map_eq_some_iff.mp statusEq
    cases eq
    have row := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4Reply
      ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Reply.candidate_row) (target := target) (k := c.kernel) inside
    have safe := pidValue (bounded _ _ row)
    suffices ok : Produces _ WaitValue from ok body
    repeat' first
      | (exact produces_ret (returnedWaitValue safe))
      | (exact produces_ret (returnedWaitValue (v := Errno.EFAULT.result) (by decide)))
      | with_reducible apply produces_throw
      | (with_reducible refine produces_bind (fun _ => ?_))
      | dsimp only
      | split

private theorem waitValue {c last : Context} {raw out}
    (bound : ∀ id g, c.kernel.process? id = some g → id.val < pidMaxLimit)
    (ran : (Wait4.execute raw).run c = .ok (out,last)) : WaitValue out := by
  unfold Wait4.execute at ran
  repeat' (try dsimp only at ran) <;> (try simp only [pure_bind] at ran) <;> first
    | with_reducible exact waitScanValue bound ran
    | (rw [(pure_run ran).1]; apply returnedWaitValue; decide)
    | (cases ran; done)
    | split at ran

private def WaitRow (t : Task) (e : SyscallEntry) (o : Outcome) (k : KernelData) : Prop :=
  k.current = some pid1 ∧ VM.NoKvm k ∧ match o with
    | .returns _ => k.task? pid1 = some t
    | .blocked => ∃ wait, k.task? pid1 = some {t with phase := .blocked e wait}
    | _ => False

private theorem scanRow {c last : Context} {target addr usage nohang out t e}
    (cur : c.kernel.current = some pid1) (row : c.kernel.task? pid1 = some t) (phase : t.phase = .syscall e)
    (clean : VM.NoKvm c.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait)
      target addr usage nohang).run c = .ok (out,last)) : WaitRow t e out last.kernel := by
  cases Wait4Reply.scan ran with
  | unchanged v same => exact same ▸ ⟨cur,clean,row⟩
  | parked park =>
    obtain ⟨rfl,id,old,entry,sel,found,ph,same⟩ := block_run_frame park
    cases Option.some.inj (sel.symm.trans cur)
    cases Option.some.inj (found.symm.trans row)
    cases Task.Phase.syscall.inj (ph.symm.trans phase)
    rw [same]
    exact ⟨cur,⟨clean.files,clean.vms⟩,.child target addr usage,by simp [task?_setTask]⟩
  | reaped v caller id g account _ _ _ _ edits =>
    have stores := Wait4Reply.SoleFrame.stores edits (.refl _)
    have selected := congrArg KernelData.current stores.same
    have files := congrArg KernelData.openFiles stores.same
    have kvm := congrArg (fun k : KernelData => k.drivers.kvm) stores.same
    refine ⟨selected.trans cur,⟨?_,?_⟩,?_⟩
    · change last.kernel.openFiles = c.kernel.openFiles at files
      rw [files]; exact clean.files
    · change last.kernel.drivers.kvm = c.kernel.drivers.kvm at kvm
      rw [kvm]; exact clean.vms
    · rw [stores.rows]
      change (c.kernel.reapProcess id).tasks[pid1]? = some t
      change c.kernel.tasks[pid1]? = some t at row
      simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map,row,Option.map_some]
      split
      · rename_i bad; rw [phase] at bad; cases bad
      · rfl

private theorem waitRow {c last : Context} {raw out t e}
    (cur : c.kernel.current = some pid1) (row : c.kernel.task? pid1 = some t)
    (phase : t.phase = .syscall e) (clean : VM.NoKvm c.kernel)
    (ran : (Wait4.execute raw).run c = .ok (out,last)) : WaitRow t e out last.kernel := by
  unfold Wait4.execute at ran
  repeat' (try dsimp only at ran) <;> (try simp only [pure_bind] at ran) <;> first
    | with_reducible exact scanRow cur row phase clean ran
    | (obtain ⟨rfl,rfl⟩ := pure_run ran; exact ⟨cur,clean,row⟩)
    | (cases ran; done)
    | split at ran

theorem wait4Completed : Completed 61 := by
  intro h s w tid answers r inv src call pending turn number ran ready nonrestore needs
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [number]; decide)
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨last,act,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (show catalog.lookup 61 = some (fun raw => growingStacks (Wait4.execute raw)) from rfl) ran
  have shape : WaitValue r.outcome ∧ WaitRow call.task call.entry r.outcome last.kernel := by
    apply KernelFrame.stack_retries (Q := fun out k => WaitValue out ∧ WaitRow call.task call.entry out k) _ act
    intro c l o grown body
    change KernelFrame.Grows s.external c.kernel at grown
    have state := CopyGrowth.kernel_after_growth grown
    have tasks : c.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?,grown.quiet.tasks] using found
    have clean : VM.NoKvm c.kernel := by rw [state]; exact ⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩
    refine ⟨waitValue (fun id g hit => ?_) body,waitRow (grown.quiet.current.trans cur) tasks phase clean body⟩
    have before : s.external.process? id = some g := (congrArg (fun k => k.process? id) state).symm.trans hit
    exact ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.Wait4Live
      ProvableZdr.Gate.Proof.Extra.KernelStop.process_bounds) facts.groups before).2
  obtain ⟨normal,sel,clean,row⟩ := shape
  have final := release clean
  apply False.elim ∘ needs
  cases out : r.outcome <;> rw [out] at normal row <;> try contradiction
  case returns v => exact parentReturn src call out normal (final ▸ sel) (final ▸ row)
  case blocked =>
    obtain ⟨w,hit⟩ := row
    simp only [replySafe.Direct,out]
    exact ⟨final ▸ sel,.inr ⟨_,_,w,final ▸ hit,rfl⟩⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
