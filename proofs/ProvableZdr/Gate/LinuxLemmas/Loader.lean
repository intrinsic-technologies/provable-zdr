import ProvableZdr.Gate.LinuxLemmas.LoadInit
import LinuxUserProofs.VM.LoadImage
import LinuxUserProofs.VM.Launch

/-!
# The loader of a static ELF (lean-x86)

lean-x86 taught the loader `PT_INTERP`. `Loader.image`, `Loader.build`, `Loader.failure`
and `Layout.image` now take the interpreter the loader opened (`Option Interpreter`), and
`Executable.interpreter : Bool` became `interpreterHeader : Option InterpreterPathRange`.

Both deployment binaries are static: the parsed headers of `zdr-gate.elf` (`gateElf`,
`LinuxLemmas.gate_static` in `LinuxLemmas.LoadInit`) and of `runq.elf` (`engineElf`) have no `PT_INTERP`
(`gateElf_static`, `engineElf_static`). So the loader opens no interpreter for them
(`openLaunchInterpreter_static`), and every launch of them is `build … none`
(`load_eq_build_static`, `Static.loaded`).

**Old call shape.** The macros below keep the gate's earlier calls. Written with the old arity,
`Loader.image e i l c`, `Loader.build p e i l c t` and `Loader.failure e i l c` elaborate to the
upstream constant applied to `none`. The terms are upstream's own, so upstream lemmas stated for
`none` (`VM.build_space`, `VM.build_backing`, `VM.image_eq_stack`, …) apply to them unchanged.
The `VM.build_*` lemmas and `VM.buildContext` get the same treatment
(`LoaderArity.interpreterSlot`). A call that passes the interpreter, and an `unfold` or `simp` of the
name, reach upstream as written. `Layout.image` is called with dot notation (`l.image e i c b f`), which a macro cannot
see; those calls pass `none`, and `Layout.image_none` gives the earlier body.
-/

/-- Earlier arity: the image of an executable for which the loader opened no interpreter. -/
macro_rules
  | `(Loader.image $e $i $l $c) => `(LinuxUser.Loader.image $e $i $l $c none)
  | `(LinuxUser.Loader.image $e $i $l $c) => `(LinuxUser.Loader.image $e $i $l $c none)

/-- Earlier arity: the state at the entry point when the loader opened no interpreter. -/
macro_rules
  | `(Loader.build $p $e $i $l $c $t) => `(LinuxUser.Loader.build $p $e $i $l $c $t none)
  | `(LinuxUser.Loader.build $p $e $i $l $c $t) => `(LinuxUser.Loader.build $p $e $i $l $c $t none)

/-- Earlier arity: the launch and mapping checks when the loader opened no interpreter. -/
macro_rules
  | `(Loader.failure $e $i $l $c) => `(LinuxUser.Loader.failure $e $i $l $c none)
  | `(LinuxUser.Loader.failure $e $i $l $c) => `(LinuxUser.Loader.failure $e $i $l $c none)

namespace ProvableZdr.Gate.LinuxLemmas.LoaderArity
open Lean

/-- The `LinuxUserProofs.VM` lemmas about `Loader.build` whose interpreter argument the model added:
their earlier number of explicit arguments, and where the interpreter now goes. -/
def interpreterSlot (name : Name) : Option (Nat × Nat) :=
  let base := match name.eraseMacroScopes with
    | .str (.str (.str .anonymous "LinuxUserProofs") "VM") s => some s
    | .str (.str .anonymous "VM") s => some s
    | .str .anonymous s => some s
    | _ => none
  match base with
  | some "buildContext" => some (4, 4)
  | some "build_only" => some (8, 5)
  | some "build_process_live" => some (6, 5)
  | some s =>
    if ["build_eq", "build_capture", "build_CPL", "build_RIP", "build_current", "build_task",
        "build_processorReady", "build_syscallSetup", "build_ready"].contains s then some (5, 5)
    else none
  | none => none

end ProvableZdr.Gate.LinuxLemmas.LoaderArity

open Lean in
/-- Earlier arity of the `VM.build_*` lemmas and `VM.buildContext`: a call with exactly the old
number of positional arguments gets `none` for the interpreter. -/
macro_rules
  | `($f:ident $args*) => do
    let some (arity, slot) := ProvableZdr.Gate.LinuxLemmas.LoaderArity.interpreterSlot f.getId
      | Macro.throwUnsupported
    unless args.size == arity do Macro.throwUnsupported
    unless args.all fun a => a.raw.getKind != ``Lean.Parser.Term.namedArgument &&
        a.raw.getKind != ``Lean.Parser.Term.ellipsis do Macro.throwUnsupported
    let interpreter ← `(none)
    let args : Array Term := args.map fun a => ⟨a.raw⟩
    return Syntax.mkApp ⟨f.raw⟩ (args.extract 0 slot ++ #[interpreter] ++ args.extract slot args.size)

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser LinuxUser.Loader LinuxUserPrelude

/-- The file reads, if at all, as an executable with no `PT_INTERP` header. -/
def Static {α : Type} [Elf.ByteSource α] (file : α) : Prop :=
  ∀ exe, readExecutable file = .ok exe → exe.interpreterHeader = none

private theorem engineHeader :
    (match readExecutable Spec.Gate.engineElf with
      | .ok exe => exe.interpreterHeader.isNone
      | .error _ => false) = true := by
  decide +kernel

/-- The parsed program headers of the engine ELF have no `PT_INTERP`. -/
theorem engineElf_static : Static Spec.Gate.engineElf := by
  intro exe read
  have h := engineHeader
  rw [read] at h
  exact Option.isNone_iff_eq_none.mp h

/-- A launch the loader accepts, of an executable without `PT_INTERP`, is `build … none`. -/
theorem load_eq_build_static {p : Machine.Platform} {exe : Executable} {input : Input}
    {launch : Launch} {choice : Choice} {t : Tid} {s : KernelState}
    (h : Loader.load p exe input launch choice t = .ok s) (static : exe.interpreterHeader = none) :
    s = Loader.build p exe input launch choice t :=
  LinuxUserProofs.VM.load_ok_eq_build h static

/-- A state the loader gives a static file is `build … none`, for the executable it reads. -/
theorem Static.loaded {α : Type} [Elf.ByteSource α] {file : α} (static : Static file)
    {p : Machine.Platform} {input : Input} {launch : Launch} {s : KernelState} {t : Tid}
    (h : LoadedWith p file input launch s t) :
    ∃ exe choice, readExecutable file = .ok exe ∧ choice.Possible exe ∧
      Loader.load p exe input launch choice t = .ok s ∧ exe.interpreterHeader = none ∧
      s = Loader.build p exe input launch choice t := by
  obtain ⟨exe, choice, read, possible, ok⟩ := h
  exact ⟨exe, choice, read, possible, ok, static exe read,
    load_eq_build_static ok (static exe read)⟩

/-! ## Old-shape equations for no interpreter -/

/-- A fold of segment mappings is unchanged by a `shift` that leaves every segment in place. The model's
`shift` adds the bias modulo `2 ^ 64` (`add64`), so `seg.shift 0` is `seg` only for an address below
`2 ^ 64`, not by definition. -/
theorem foldl_shift_eq {exe : Executable} {b : Nat} (segs : List LoadSegment) (im : Loader.Image)
    (same : ∀ seg ∈ segs, seg.shift b = seg) :
    segs.foldl (fun im seg => mapSegment exe im (seg.shift b)) im = segs.foldl (mapSegment exe) im := by
  induction segs generalizing im with
  | nil => simp only [List.foldl_nil]
  | cons seg tail ih =>
    simp only [List.foldl_cons]
    rw [same seg List.mem_cons_self]
    exact ih _ fun t ht => same t (List.mem_cons_of_mem _ ht)

/-- Without an interpreter the entry point is the executable's, moved by its bias modulo `2 ^ 64`. -/
theorem entryPoint_none (exe : Executable) (choice : Choice) :
    entryPoint exe choice none = (exe.entry + bias exe choice) % 2 ^ 64 :=
  rfl

/-- `RIP` at the entry point without an interpreter, as the earlier `build` set it. -/
theorem ofNat_entryPoint_none (exe : Executable) (choice : Choice) :
    BitVec.ofNat 64 (entryPoint exe choice none) = BitVec.ofNat 64 (exe.entry + bias exe choice) := by
  rw [entryPoint_none]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

end ProvableZdr.Gate.LinuxLemmas
