import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.Random
import ProvableZdr.Gate.Proof.Files.WriteActions

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUser.Syscalls WriteActions.KernelKeeps

theorem cow_page_process_tables (k : KernelData) (sid page) :
    processContextTables ((k.copyFilePage sid page).getD k) = processContextTables k := by
  cases h : k.copyFilePage sid page with
  | none => rfl
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := h
    rfl

/-- Copy-on-write repairs and the user store preserve all task and process records. -/
theorem copy_to_user_process_tables {k next : KernelData} {addr bytes}
    (copied : k.copyToUser addr bytes = some next) : processContextTables next = processContextTables k := by
  have go (id page pages) (base : KernelData) :
      processContextTables (KernelData.copyFilePages.go id base page pages) = processContextTables base := by
    induction pages generalizing page base with
    | zero => rfl
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (cow_page_process_tables _ _ _) | split
  unfold KernelData.copyToUser at copied
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
  obtain ⟨task,_,_,_,back,_,rfl⟩ := copied
  change processContextTables (k.copyFilePages task.space addr bytes.length) = _
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

private theorem random_effect {k : KernelData} {args bs result}
    (ran : Getrandom.complete k args bs = some result) : processContextTables result.kernel = processContextTables k := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have first : processContextTables u = processContextTables k := by unfold u; split <;> rfl
  unfold Getrandom.complete at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_,_,rest⟩ := ran
  split at rest <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  · obtain ⟨_,_,rfl⟩ := rest
    exact first
  · obtain ⟨next,copied,rfl⟩ := rest
    exact (copy_to_user_process_tables copied).trans first

private theorem inspect {α} {base : KernelData → Prop} (f : Context → SysM α)
    (rest : ∀ c, base c.kernel → WriteActions.KernelKeeps base (f c)) :
    WriteActions.KernelKeeps base (get >>= f) := by
  intro ctx last value prior ran
  exact rest ctx prior prior (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using ran)

local macro "table_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible exact task
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

/-- `List.mapM` of packets that keep the property keeps it. -/
private theorem keeps_mapM {base : KernelData → Prop} {α β} (f : α → SysM β)
    (each : ∀ a, WriteActions.KernelKeeps base (f a)) :
    ∀ l : List α, WriteActions.KernelKeeps base (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact ret _
  | a :: l => by
    rw [List.mapM_cons]
    exact seq (each a) (fun _ => seq (keeps_mapM f each l) (fun _ => ret _))

/-- lean-x86: `readBytes` takes the answers with `readAnswers`, then maps them with
`List.mapM`. -/
private theorem random_bytes {base : KernelData → Prop} (count : Nat) : WriteActions.KernelKeeps base
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  rw [read_random_bytes_eq]
  with_reducible refine seq ?_ ?_
  · unfold readAnswers
    with_reducible refine inspect _ ?_
    intro c saved
    try dsimp +zetaHave only
    repeat' first
      | (rintro _ _ _ _ ⟨⟩; exact saved)
      | table_step
  · intro items
    with_reducible refine keeps_mapM _ ?_ items
    intro answer
    try dsimp +zetaHave only
    repeat' table_step

/-- lean-x86: getrandom reads its reply with `Choice.read` (an error, or a count). -/
private theorem random_choice {base : KernelData → Prop} (ready args) :
    WriteActions.KernelKeeps base (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  repeat' table_step

private theorem random_body {ctx last : Context} {v} (args : Getrandom.Arguments)
    (ran : (Getrandom.execute args).run ctx = .ok (v,last)) :
    processContextTables last.kernel = processContextTables ctx.kernel := by
  let prior := fun u => processContextTables u = processContextTables ctx.kernel
  suffices check : WriteActions.KernelKeeps prior (Getrandom.execute args) from check rfl ran
  have space : WriteActions.KernelKeeps prior getAddressSpace := by unfold getAddressSpace; repeat' table_step
  have shortFault (n m) : WriteActions.KernelKeeps prior (checkShortCopyFault n m) := by unfold checkShortCopyFault; repeat' table_step
  unfold Getrandom.execute
  repeat' first
    | (with_reducible apply effect; exact (random_effect (by assumption)).trans (by assumption))
    | ((try dsimp only) <;> first
        | with_reducible exact space
        | with_reducible apply shortFault
        | with_reducible apply random_bytes
        | with_reducible apply random_choice
        | with_reducible apply access
        | with_reducible refine inspect _ (fun _ saved => ?_)
        | table_step)

/-- The complete getrandom dispatch preserves both tables across short copies,
stack growth and the return-time driver sweep. -/
theorem getrandom_dispatch_processes {k raw answers cpu r}
    (ran : Syscalls.execute k 318 raw answers cpu = .ok r) :
    r.kernel.tasks = k.tasks ∧ r.kernel.processes = k.processes ∧ ∃ v, r.outcome = .returns v := by
  have which : catalog.lookup 318 = some (Handler.returning fun raw =>
    growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw))) := rfl
  obtain ⟨v,last,space,post,body,ret,sweep,result⟩ := dispatch_return which ran
  have same := growing_process_context_tables _ (random_body _) body
  rw [result]
  exact ⟨(driver_tasks sweep).trans (congrArg Prod.fst same),
    (driver_processes sweep).trans (congrArg (fun p => p.2.2.2) same),v,ret⟩

end ProvableZdr.Gate.Proof.Files
