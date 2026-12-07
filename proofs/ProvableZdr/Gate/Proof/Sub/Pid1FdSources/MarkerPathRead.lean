import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerPaths

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

def OpenPath.stored (p : OpenPath) (s : KernelState) (addr : Nat) : Prop :=
  memory s pid1 addr (p.bytes ++ [0]).length = some (octets (p.bytes ++ [0]))

theorem stored_bytes {p : OpenPath} {s : KernelState} {t sp addr}
    (found : s.external.task? pid1 = some t) (space : s.external.space? t.space = some sp)
    (stored : p.stored s addr) :
    (sp.readPrefix s.external.backing .read addr (p.bytes ++ [0]).length).bytes = p.bytes ++ [0] := by
  simp only [OpenPath.stored, memory, found, space, bind, Option.bind] at stored
  split at stored <;> try contradiction
  simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) (Option.some.inj stored)

/-- The byte after the terminator can share the kernel’s last eight-byte probe. A mapped
page containing that entire probe precludes a stack-growth retry. -/
theorem direct_path_check {p : OpenPath} {ctx : Context} {t sp addr}
    (active : ctx.kernel.currentTask? = some t) (vm : ctx.kernel.space? t.space = some sp)
    (bytes : (sp.readPrefix ctx.kernel.backing .read addr (p.bytes ++ [0]).length).bytes = p.bytes ++ [0])
    (within : addr % 4096 + 16 ≤ 4096) :
    (checkUserString addr pathMax).run ctx = .ok ((),ctx) := by
  let allBytes := (sp.readPrefix ctx.kernel.backing .read addr pathMax).bytes
  have take : allBytes.take (p.bytes ++ [0]).length = p.bytes ++ [0] :=
    (VM.readPrefix_take _ _ _ _ _ _ (show (p.bytes ++ [0]).length ≤ pathMax by cases p <;> decide +kernel)).symm.trans bytes
  have nul : allBytes.idxOf? 0 = some p.bytes.length := by
    rw [← List.take_append_drop (p.bytes ++ [0]).length allBytes, take]
    cases p <;> rfl
  have read := (Crypto.readPrefix_bytes _ _).mp bytes ⟨0, by simp⟩
  have mapped : sp.mappings.contains (addr / BackingStore.pageSize) = true := by
    cases hit : sp.mappingAt? addr with
    | none =>
      simp only [Nat.add_zero, AddressSpace.readByte?, AddressSpace.resolve, hit, Option.bind_none] at read
      cases read.2
    | some m =>
      apply Std.TreeMap.contains_iff_mem.mpr
      apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
      rw [LinuxUserProofs.Memory.getElem?_mappings]
      change (sp.mappingAt? addr).isSome = true
      rw [hit]; rfl
  let word := 8 * (p.bytes.length / 8 + 1)
  have small : word ≤ 16 := by cases p <;> decide +kernel
  have outcome : StackGrowth.accessOutcome ctx.kernel t.space ((ctx.kernel.limits? t).getD {})
      .read addr word = .notStack := by
    unfold StackGrowth.accessOutcome
    simp only [vm]
    split
    · rename_i short
      unfold StackGrowth.outcome
      rw [vm]
      have page : (addr + sp.accessiblePrefix ctx.kernel.backing .read addr word) / BackingStore.pageSize =
          addr / BackingStore.pageSize := by change _ / 4096 = _ / 4096; omega
      simp only [page, mapped, ite_true]
    · rfl
  unfold checkUserString
  simp only [StateT.run_bind, StateT.run_get, pure_bind, active, vm]
  rw [show (sp.readPrefix ctx.kernel.backing .read addr pathMax).bytes.idxOf? 0 = _ from nul]
  simp only [show 8 * (p.bytes.length / 8 + 1) ≤ pathMax by change word ≤ 4096; omega, ite_true]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  dsimp only [word] at outcome
  simp only [StateT.run_bind, StateT.run_get, pure_bind, vm, outcome]
  split <;> rfl

theorem direct_open {ctx : Context} {req : Open.Request}
    (checked : (checkUserString req.pathAddress pathMax).run ctx = .ok ((),ctx))
    (sid start count remaining) :
    req.execute.run ctx ≠ .error (.input (.grewStack sid start count remaining)) := by
  intro bad
  simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at bad
  cases resources : Open.Resources.read.run ctx with
  | error stop =>
    rw [resources] at bad
    cases bad
    exact (privconst% ProvableZdr.Gate.Proof.Files.CreateDispatch ProvableZdr.Gate.Proof.Files.resources_no_growth)
      _ _ _ _ _ resources
  | ok pair =>
    obtain ⟨rs,mid⟩ := pair
    have eq := (Files.open_resources_of_ok resources).1
    subst mid
    have tail (bad : (Open.Choice.read ctx.kernel rs req >>= fun choice =>
        applyEffect (Open.effect ctx.kernel rs req choice)).run ctx =
        .error (.input (.grewStack sid start count remaining))) : False := by
      rw [StateT.run_bind] at bad
      cases read : (Open.Choice.read ctx.kernel rs req).run ctx with
      | error stop =>
        rw [read] at bad
        cases bad
        exact Files.open_choice_no_growth _ _ _ _ _ _ _ _ read
      | ok pair => rw [read] at bad; cases pair; contradiction
    rw [resources] at bad
    dsimp only [bind, Except.bind] at bad
    split at bad
    · simp only [StateT.run, StateT.bind] at bad
      change checkUserString req.pathAddress pathMax ctx = .ok ((),ctx) at checked
      rw [checked] at bad
      exact tail bad
    · exact tail bad

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
