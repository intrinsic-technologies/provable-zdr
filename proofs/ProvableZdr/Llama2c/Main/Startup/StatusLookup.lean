import ProvableZdr.Llama2c.Main.Startup.StatusBlocks

namespace ProvableZdr.Llama2c.Main.Startup.Status
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open Lean Meta Elab Tactic

/-- A function's original instruction table carries the architectural frame with
    every enclosing block code map a running thread may have saved. -/
def Frames (f : Sym) : Prop :=
  ∀ e (he : Img.image.entry f = some e) b bc,
    BlockLockstep machine Img.code (ReachedV machine Img.code e.fn.code e.place (Img.instrs.ctx f) e.func)
      bc ((Img.instrs.fn f e he).instrs b)

private def Every {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a ∧ Every P as

private theorem getBlock {α : Type} {P : α → Prop} {a : α} {as : List α}
    (h : Every P (a :: as)) (i : Nat) : P ((a :: as).getD i a) := by
  suffices ∀ (xs : List α) (k : Nat), Every P xs → P (xs.getD k a) from this _ _ h
  intro xs
  induction xs with
  | nil => intro k _; simpa using h.1
  | cons x xs ih =>
    intro k all
    cases k with
    | zero => exact all.1
    | succ k => exact ih k all.2

/-- Use the checked lockstep proof corresponding to each table element. `fuel` bounds the table
    length, so the recursion is structural; the caller passes far more than any table's length. -/
private def proveEvery (ns : Name) (front : Array Expr) : Nat → MVarId → MetaM Unit
  | 0, _ => throwError "instruction table: recursion limit"
  | fuel + 1, goal => do
  let target ← whnf (← goal.getType)
  if target.isConstOf ``True then goal.assign (mkConst ``True.intro); return
  unless target.isAppOf ``And do throwError "expected an instruction table at {target}"
  let fields ← goal.apply (mkConst ``And.intro)
  let first := fields[0]!
  let step ← whnfR (← first.getType)
  let label := step.getAppArgs.back!.getAppFn.constName?
  let some (.str _ n) := label | throwError "missing instruction block at {step}"
  let cert := ns ++ Name.mkSimple (n ++ "_lockstep")
  first.assign (mkAppN (mkConst cert) front)
  proveEvery ns front fuel fields[1]!

elab "checked_blocks " ns:ident " with " args:term:max* : tactic => withMainContext do
  let front ← args.mapM fun t => elabTerm t none
  let g ← getMainGoal
  proveEvery (← resolveGlobalConstNoOverload ns <|> pure ns.getId) front 1000000 g
  replaceMainGoal []

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local macro "frame_table " entry:term ", " blocks:term ", " ns:ident extra:term:max* : tactic =>
  `(tactic|
    (intro e he b bc
     have eq : e = $entry := Option.some.inj (he.symm.trans (by rfl))
     subst e
     apply getBlock (P := BlockLockstep machine Img.code (ReachedV machine Img.code _ _ Img.ctx _) bc)
       (as := ($blocks).tail) (i := b)
     checked_blocks $ns with $extra* Img.code bc))

theorem sspFrames : Frames "__init_ssp" := by
  frame_table ⟨Img.Fn.__init_ssp.fn,Img.place___init_ssp⟩,
    Img.Fn.__init_ssp.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.Ssp

theorem libcFrames : Frames "__init_libc" := by
  frame_table ⟨Img.Fn.__init_libc.fn,Img.place___init_libc⟩,
    Img.Fn.__init_libc.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.Libc

theorem tlsFrames : Frames "__init_tls" := by
  frame_table ⟨Img.Fn.__init_tls.fn,Img.place___init_tls⟩,
    Img.Fn.__init_tls.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.Tls

theorem copyFrames : Frames "__copy_tls" := by
  frame_table ⟨Img.Fn.__copy_tls.fn,Img.place___copy_tls⟩,
    Img.Fn.__copy_tls.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.Copy

theorem memcpyFrames : Frames "memcpy" := by
  frame_table ⟨Img.Fn.memcpy.fn,Img.place_memcpy⟩,
    Img.Fn.memcpy.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.Memcpy

theorem startFrames : Frames "_start" := by
  frame_table ⟨Img.Fn._start.fn,Img.place__start⟩,
    Img.Fn._start.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.Start

theorem startCFrames : Frames "_start_c" := by
  frame_table ⟨Img.Fn._start_c.fn,Img.place__start_c⟩,
    Img.Fn._start_c.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.StartC

theorem startMainFrames : Frames "__libc_start_main" := by
  frame_table ⟨Img.Fn.__libc_start_main.fn,Img.place___libc_start_main⟩,
    Img.Fn.__libc_start_main.instrs_from0, ProvableZdr.Llama2c.Main.Startup.Status.StartMain

theorem areaFrames : Frames "__set_thread_area" := by
  frame_table ⟨LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.fn,Img.place___set_thread_area⟩,
    LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.instrs_from0 Img.place___set_thread_area, ProvableZdr.Llama2c.Main.Startup.Status.Area Img.place___set_thread_area Img.ctx

end ProvableZdr.Llama2c.Main.Startup.Status
