import ProvableZdr.Mallocng.ScratchDepth.Interior.RawFrame

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Basic.Space

/-- A handler can change memory and consume answers. Events are checked at
    the raw handler boundary before the common syscall runner releases drivers. -/
private def KeepsMemoryFields {α} (body : SysM α) : Prop :=
  ∀ c v u, body.run c = .ok (v,u) → MemoryOnly c.kernel u.kernel ∧ u.events = c.events

private theorem keeps_bind {α β} {op : SysM α} {f : α → SysM β}
    (one : KeepsMemoryFields op) (rest : ∀ x, KeepsMemoryFields (f x)) : KeepsMemoryFields (op >>= f) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases got : op.run ctx with
  | error stop => rw [got] at ran; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [got] at ran
    have before := one _ _ _ got
    have after := rest v _ _ _ ran
    exact ⟨before.1.trans after.1,after.2.trans before.2⟩

private theorem keeps_pure {α} (v : α) : KeepsMemoryFields (pure v) := by
  intro _ _ _ ran; cases ran; exact ⟨rfl,rfl⟩
private theorem keeps_throw {α} (e : Stop) : KeepsMemoryFields (throw e : SysM α) := by
  intro _ _ _ ran; cases ran
private theorem keeps_get : KeepsMemoryFields (get : SysM Context) := by
  intro _ _ _ ran; cases ran; exact ⟨rfl,rfl⟩
private theorem keeps_answer : KeepsMemoryFields readAnswer := by
  intro ctx _ _ ran
  cases ctx with
  | mk kernel answers events growths cpu => cases answers <;> cases ran; exact ⟨rfl,rfl⟩
private theorem keeps_modify (f : KernelData → KernelData) (only : ∀ k, MemoryOnly k (f k)) :
    KeepsMemoryFields (modifyKernel f) := by
  intro ctx _ _ ran; cases ran; exact ⟨only _,rfl⟩

private theorem keeps_ite {α} (p : Prop) [Decidable p] {left right : SysM α}
    (hl : KeepsMemoryFields left) (hr : KeepsMemoryFields right) : KeepsMemoryFields (if p then left else right) := by
  split <;> assumption

-- Apply the monadic frame rules in execution order. In particular each
-- update must preserve all fields outside address spaces and backing.
local macro "memory_actions" : tactic => `(tactic|
  (repeat' first
   | apply keeps_ite
   | exact keeps_get
   | exact keeps_answer
   | apply keeps_pure
   | apply keeps_throw
   | exact keeps_modify _ (fun _ => rfl)
   | (apply keeps_bind; rotate_left; intro; rotate_left)
   | dsimp (config := { failIfUnchanged := true }) only
   | split))

set_option maxHeartbeats 2400000 in
private theorem brk_body (a : Brk.Arguments) : KeepsMemoryFields (Brk.execute a) := by
  unfold Brk.execute getCurrentTask getProcess getAddressSpace
  unfold_brk_data_checks
  memory_actions

theorem brkFrame {k task raw answers cpu value dest} (current : k.currentTask? = some task) (noKvm : NoKvm k)
    (ran : Syscalls.execute k Brk.number raw answers cpu = .ok ⟨.returns value,dest,[]⟩) : MemoryOnly k dest := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu = _ at ran
  cases run : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx = .error e := by rw [StateT.run_map,run]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
  | ok pair =>
    obtain ⟨rawValue,⟨next,left,events,growths,cpu'⟩⟩ := pair
    obtain ⟨fields,ev⟩ := brk_body _ _ _ _ run
    change events = [] at ev
    subst events
    change MemoryOnly k next at fields
    have hbody : (Outcome.returns <$> body).run ctx = .ok (.returns rawValue,⟨next,left,[],growths,cpu'⟩) := by
      rw [StateT.run_map,run]; rfl
    have present : next.currentTask?.isSome = true := by
      unfold KernelData.currentTask? KernelData.task? at current ⊢
      rw [fields.fields.1,fields.fields.2.1,current]; rfl
    rcases runOutcome_release_every (fun _ d => MemoryOnly k d) fields hbody
      (fields.noKvm noKvm).allKvmReferenced present with ⟨_,bad⟩ | ⟨_,_,kept,ok⟩
    · rw [ran] at bad; contradiction
    · rw [ran] at ok; cases ok; exact kept

end ProvableZdr.Mallocng.ScratchDepth.Interior
