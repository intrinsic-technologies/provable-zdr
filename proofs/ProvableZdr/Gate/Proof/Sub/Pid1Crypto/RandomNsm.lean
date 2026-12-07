import ProvableZdr.Gate.Proof.Files.RandomTables
import ProvableZdr.Gate.Proof.Files.WriteActions

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps

/-! ### getrandom preserves the request log -/

private theorem cow_page_nsm (k : KernelData) (sid page) :
    ((k.copyFilePage sid page).getD k).drivers.nsmRequests = k.drivers.nsmRequests := by
  cases h : k.copyFilePage sid page with
  | none => rfl
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
    rfl

private theorem copy_to_user_nsm {k next : KernelData} {addr bytes}
    (copied : k.copyToUser addr bytes = some next) : next.drivers.nsmRequests = k.drivers.nsmRequests := by
  have go (id page pages) (base : KernelData) :
      (KernelData.copyFilePages.go id base page pages).drivers.nsmRequests = base.drivers.nsmRequests := by
    induction pages generalizing page base with
    | zero => rfl
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (cow_page_nsm _ _ _) | split
  unfold KernelData.copyToUser at copied
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copied
  obtain ⟨task, _, _, _, _, _, rfl⟩ := copied
  change (k.copyFilePages task.space addr bytes.length).drivers.nsmRequests = _
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

private theorem random_effect_nsm {k : KernelData} {args bs result}
    (ran : Getrandom.complete k args bs = some result) :
    result.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have first : u.drivers.nsmRequests = k.drivers.nsmRequests := by unfold u; split <;> rfl
  unfold Getrandom.complete at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ran
  obtain ⟨_, _, rest⟩ := ran
  split at rest <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  · obtain ⟨_, _, rfl⟩ := rest; exact first
  · obtain ⟨next, copied, rfl⟩ := rest; exact (copy_to_user_nsm copied).trans first

expose_eqn LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes as read_random_bytes_eq_nsm

private theorem inspect_nsm {α} {base : KernelData → Prop} (f : Context → SysM α)
    (rest : ∀ c, base c.kernel → Files.WriteActions.KernelKeeps base (f c)) :
    Files.WriteActions.KernelKeeps base (get >>= f) := by
  intro ctx last value prior ran
  exact rest ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

local macro "nsm_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible exact task
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

/-- `List.mapM` of packets that keep the property keeps it. -/
private theorem keeps_mapM_nsm {base : KernelData → Prop} {α β} (f : α → SysM β)
    (each : ∀ a, Files.WriteActions.KernelKeeps base (f a)) :
    ∀ l : List α, Files.WriteActions.KernelKeeps base (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact ret _
  | a :: l => by
    rw [List.mapM_cons]
    exact seq (each a) (fun _ => seq (keeps_mapM_nsm f each l) (fun _ => ret _))

/-- lean-x86: `readBytes` takes the answers with `readAnswers`, then maps them with
`List.mapM`. -/
private theorem random_bytes_nsm {base : KernelData → Prop} (count : Nat) :
    Files.WriteActions.KernelKeeps base
      ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  rw [read_random_bytes_eq_nsm]
  with_reducible refine seq ?_ ?_
  · unfold readAnswers
    with_reducible refine inspect_nsm _ ?_
    intro c saved
    try dsimp +zetaHave only
    repeat' first
      | (rintro _ _ _ _ ⟨⟩; exact saved)
      | nsm_step
  · intro items
    with_reducible refine keeps_mapM_nsm _ ?_ items
    intro answer
    try dsimp +zetaHave only
    repeat' nsm_step

/-- lean-x86: getrandom reads its reply with `Choice.read` (an error, or a count). -/
private theorem random_choice_nsm {base : KernelData → Prop} (ready args) :
    Files.WriteActions.KernelKeeps base (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  repeat' nsm_step

private theorem random_body_nsm {ctx last : Context} {v} (args : Getrandom.Arguments)
    (ran : (Getrandom.execute args).run ctx = .ok (v, last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests := by
  let prior := fun u : KernelData => u.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests
  suffices check : Files.WriteActions.KernelKeeps prior (Getrandom.execute args) from check rfl ran
  have space : Files.WriteActions.KernelKeeps prior getAddressSpace := by unfold getAddressSpace; repeat' nsm_step
  have shortFault (n m) : Files.WriteActions.KernelKeeps prior (checkShortCopyFault n m) := by
    unfold checkShortCopyFault; repeat' nsm_step
  unfold Getrandom.execute
  repeat' first
    | (with_reducible apply effect; exact (random_effect_nsm (by assumption)).trans (by assumption))
    | ((try dsimp only) <;> first
        | with_reducible exact space
        | with_reducible apply shortFault
        | with_reducible apply random_bytes_nsm
        | with_reducible apply random_choice_nsm
        | with_reducible apply access
        | with_reducible refine inspect_nsm _ (fun _ saved => ?_)
        | nsm_step)

private theorem growing_nsm {α} (body : SysM α)
    (preserves : ∀ {ctx next v}, body.run ctx = .ok (v, next) → next.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests)
    {ctx next v} (ran : (growingStacks body).run ctx = .ok (v, next)) :
    next.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact (ih _ _ ran).trans (by unfold StackGrowth.grow; split <;> rfl)
      · contradiction
    · rename_i value mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact preserves ok
    · contradiction

private theorem release_kvm_nsm (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    (k.releaseKvm space «slots»).drivers.nsmRequests = k.drivers.nsmRequests := by
  have consume (k : KernelData) (id : OpenFileId) :
      (k.consumeEventfdCounter id).2.drivers.nsmRequests = k.drivers.nsmRequests := by
    unfold KernelData.consumeEventfdCounter; repeat first | rfl | split
  have mod (k : KernelData) (vm : KvmVmId) (f : Kvm.Vm → Kvm.Vm) :
      (k.modifyKvmVm vm f).drivers.nsmRequests = k.drivers.nsmRequests := rfl
  have irq (k : KernelData) (vm : KvmVmId) :
      (k.releaseKvmVmIrqfds vm).drivers.nsmRequests = k.drivers.nsmRequests := by
    unfold KernelData.releaseKvmVmIrqfds
    split
    · rfl
    · dsimp only
      rw [mod]
      apply List.foldlRecOn (motive := fun (u : KernelData) => u.drivers.nsmRequests = k.drivers.nsmRequests) _ _ rfl
      intro u before reg _
      split <;> exact (consume u reg.openFileId).trans before
  have files : k.releaseKvmFiles.drivers.nsmRequests = k.drivers.nsmRequests := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun (u : KernelData) => u.drivers.nsmRequests = k.drivers.nsmRequests) _ _ rfl
    rintro u prior ⟨id, f⟩ _
    dsimp only
    repeat first | exact prior | exact (irq u _).trans prior | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun (u : KernelData) => u.drivers.nsmRequests = k.drivers.nsmRequests) _ _ files
  rintro u prior ⟨id, vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

private theorem driver_nsm {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((), last)) :
    last.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair _
    cases ran
    exact release_kvm_nsm ctx.kernel space (fun id => !pair.1.contains id)

theorem getrandom_dispatch_nsmRequests {k raw answers cpu r}
    (ran : Syscalls.execute k 318 raw answers cpu = .ok r) :
    r.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  have which : catalog.lookup 318 = some (Handler.returning fun raw =>
      growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) := rfl
  obtain ⟨v, last, space, post, body, ret, sweep, result⟩ := Files.dispatch_return which ran
  rw [result]
  exact (driver_nsm sweep).trans (growing_nsm _ (random_body_nsm _) body)


end ProvableZdr.Gate.Proof
