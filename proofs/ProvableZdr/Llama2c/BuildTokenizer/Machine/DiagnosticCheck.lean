import ProvableZdr.Llama2c.Main.Exit.BlockList
import ProvableZdr.Llama2c.Main.Exit.FunctionCheck
import LinuxUserProofs.Lift.X87
import Lean.Elab.Command
import Lean.Elab.Tactic

/-! Generic `NativeStore` (`Guarded`) and `ExpiryLocal` checkers for the
diagnostic `fwrite` / `fprintf` / `vfprintf` / `printf_core` closures. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagCheck

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Llama2c.Main.Exit Llama2c.Main.Exit.Trace
open Mallocng.ScratchDepth.Interior Lean Elab Tactic Command

/-- Every memory write in `ws` is guarded by `Writable`, so `applyWrites` is a `NativeStore`. -/
private theorem nativeStoreOfWrites (s : KernelState) (ws : List Write)
    (allowed : ∀ w ∈ ws, ∀ a len, w.component = .mem a len → Writable code s.external a len) :
    NativeStore s.external (applyWrites s ws).external := by
  induction ws generalizing s with
  | nil => exact .same
  | cons w tail ih =>
    rw [applyWrites_cons]
    have rest := fun v hv => allowed v (List.mem_cons_of_mem w hv)
    by_cases noMem : w.component.isMem = false
    · have eq := Write.apply_external s w noMem
      exact eq ▸ ih _ (eq ▸ rest)
    · rcases w with @⟨n, dst, value⟩
      cases dst <;> try exact False.elim (noMem rfl)
      rename_i a
      have wr := allowed _ List.mem_cons_self a (n / 8) rfl
      have next := ih { s with external := memStore s.external a value } fun v hv b len at_ => by
        change Writable code (memStore s.external a value) b len
        rw [writable_memStore_iff]
        exact rest v hv b len at_
      exact .trans (.write a value wr) next

private theorem nativeStoreOfTarget {e : KernelState → Effect} (s : KernelState) {a len}
    (single : (e s).components.filter Component.isMem = [.mem a len])
    (write : Writable code s.external a len) :
    NativeStore s.external (applyWrites s (e s).writes).external := by
  apply nativeStoreOfWrites
  intro w hw b n eq
  have member : Component.mem b n ∈ (e s).components :=
    eq ▸ Effect.mem_components.mpr (.inl ⟨w, hw, rfl⟩)
  have only := List.mem_filter.mpr (show .mem b n ∈ (e s).components ∧
      Component.isMem (.mem b n) = true from ⟨member, rfl⟩)
  rw [single] at only
  cases List.mem_singleton.mp only
  exact write

def OpGuarded {n} (op : OpOn KernelData n) : Prop :=
  ∀ args m value k, op.eval code args m = some (value, k) → NativeStore m k

namespace OpGuarded

theorem noMemory {p pre e rs} (shape : ∀ t, (e t).components.filter Component.isMem = []) :
    OpGuarded (.exec p pre e rs) :=
  fun _ _ _ _ ev => guarded_no_mem shape ev

theorem store {p addr len e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpGuarded (.exec p (ForAllInputs (DataStorePre p addr len)) e rs) := by
  intro args m v k ev
  rw [exec_store_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    simpa only [Op.state_external_kernel] using nativeStoreOfTarget (Op.state p rs args m) (shape _)
      (by rwa [Op.state_external_kernel])
  · contradiction

theorem rmw {p addr len e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpGuarded (.exec p (ForAllInputs (DataRmwPre p addr len)) e rs) := by
  intro args m v k ev
  rw [exec_rmw_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    simpa only [Op.state_external_kernel] using nativeStoreOfTarget (Op.state p rs args m) (shape _)
      (by rwa [Op.state_external_kernel])
  · contradiction

theorem aligned {p addr len align e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpGuarded (.exec p (ForAllInputs (DataAlignedStorePre p addr len align)) e rs) := by
  intro args m v k ev
  rw [exec_alignedStore_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    simpa only [Op.state_external_kernel] using nativeStoreOfTarget (Op.state p rs args m) (shape _)
      (by rw [Op.state_external_kernel]; exact h.1)
  · contradiction

theorem push {p rip val rs} :
    OpGuarded (.exec p (ForAllInputs (DataPushPre p)) (pushEffect rip val) rs) := by
  intro args m v k ev
  rw [exec_push_kernel] at ev
  split at ev <;> cases ev
  exact .write _ _ ‹_›

theorem call {p target ret rs} :
    OpGuarded (.exec p (ForAllInputs (DataPushPre p)) (callEffect target ret) rs) := by
  intro args m v k ev
  rw [callEffect_exec_kernel] at ev
  split at ev <;> cases ev
  exact .write _ _ ‹_›

theorem callMem {p am rs} :
    OpGuarded (.exec p (ForAllInputs (DataCallMemPre p am))
      (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) rs) := by
  intro args m v k ev
  rw [exec_callMem_kernel_ptr] at ev
  split at ev <;> cases ev
  exact .write _ _ ‹(_ ∧ _) ∧ _›.1.1

theorem callMemRex {p am rs} :
    OpGuarded (.exec p (ForAllInputs (DataCallMemRexPre p am))
      (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am))) rs) := by
  intro args m v k ev
  rw [exec_callMemRex_kernel_ptr] at ev
  split at ev <;> cases ev
  exact .write _ _ ‹(_ ∧ _) ∧ _›.1.1

theorem movs {p n L rs} :
    OpGuarded (.exec p (ForAllInputs (DataMovsPre p (n / 8))) (movsEffect n p L) rs) := by
  intro args m v k ev
  rw [exec_movs_kernel rfl] at ev
  split at ev
  · rename_i h
    cases ev
    exact .write _ _ h.2.2
  · contradiction

theorem repMovs {p n L rs} :
    OpGuarded (.exec p (ForAllInputs (RepMovsStepPre p (n / 8))) (repMovsStepEffect n p L) rs) := by
  intro args m v k ev
  rw [exec_repMovs_kernel rfl] at ev
  split at ev
  · rename_i h
    cases ev
    split
    · exact .same
    · rename_i more
      exact .write _ _ (h.resolve_left more).2.2
  · contradiction

theorem repStos {p n L rs} :
    OpGuarded (.exec p (ForAllInputs (RepStosStepPre p (n / 8))) (repStosStepEffect n p L) rs) := by
  intro args m v k ev
  rw [exec_repStos_kernel rfl] at ev
  split at ev
  · rename_i h
    cases ev
    split
    · exact .same
    · rename_i more
      exact .write _ _ (h.resolve_left more).2
  · contradiction

end OpGuarded

/-- Discharge `OpGuarded op` by inspecting its syntactic precondition and effect. -/
elab "check_guarded_op" : tactic => do
  let goal ← getMainTarget
  let op := goal.getAppArgs.back!
  if !op.isAppOf ``OpOn.exec then
    evalTactic (← `(tactic|
      (intro args m value k ev
       first | (change some (_, m) = some (value, k) at ev; cases ev; exact .same)
             | (simp only [OpOn.eval] at ev; split at ev <;> cases ev; exact .same)
             | contradiction)))
    return
  let args := op.getAppArgs
  let pre := args[args.size - 3]!
  let eff := args[args.size - 2]!
  let has := fun name => (pre.find? (·.isConstOf name)).isSome
  if has ``RepMovsStepPre then
    let effectArgs := eff.getAppArgs
    let width ← PrettyPrinter.delab effectArgs[effectArgs.size - 3]!
    evalTactic (← `(tactic| exact OpGuarded.repMovs (n := $width)))
    return
  if has ``RepStosStepPre then
    let effectArgs := eff.getAppArgs
    let width ← PrettyPrinter.delab effectArgs[effectArgs.size - 3]!
    evalTactic (← `(tactic| exact OpGuarded.repStos (n := $width)))
    return
  if has ``DataMovsPre then
    let effectArgs := eff.getAppArgs
    let width ← PrettyPrinter.delab effectArgs[effectArgs.size - 3]!
    evalTactic (← `(tactic| exact OpGuarded.movs (n := $width)))
    return
  if has ``DataCallMemRexPre then
    evalTactic (← `(tactic| apply OpGuarded.callMemRex))
    return
  if has ``DataCallMemPre then
    evalTactic (← `(tactic| apply OpGuarded.callMem))
    return
  if has ``DataPushPre then
    evalTactic (← `(tactic| first | apply OpGuarded.call | apply OpGuarded.push | (unfold pushR64Effect; apply OpGuarded.push)))
    return
  let rule := if has ``DataRmwPre then ``OpGuarded.rmw
              else if has ``DataAlignedStorePre then ``OpGuarded.aligned
              else if has ``DataStorePre then ``OpGuarded.store
              else ``OpGuarded.noMemory
  let isAtFlags := eff.isAppOf ``atFlags
  let effCore := if isAtFlags then eff.getAppArgs.back! else eff
  let name := effCore.getAppFn.constName!
  let components := name.appendAfter "_components"
  let r := mkIdent rule
  evalTactic (← `(tactic| apply $r))
  if (← getEnv).contains components then
    let eqn := mkIdent components
    if isAtFlags then
      evalTactic (← `(tactic| intro s; simp only [atFlags]; first | (rw [$eqn:term]; rfl) | rfl))
    else
      evalTactic (← `(tactic| intro s; first | (rw [$eqn:term]; rfl) | rfl))
  else
    let effect := mkIdent name
    if isAtFlags then
      evalTactic (← `(tactic| intro s; first | rfl | (simp only [atFlags, $effect:term, storeEffect_components]; rfl)))
    else
      evalTactic (← `(tactic| intro s; first | rfl | (simp only [$effect:term, storeEffect_components]; rfl)))

theorem guarded_cons {n k} {op : OpOn KernelData k} {args} {tail : Body KernelData (n + 1)}
    (h : OpGuarded op) (ht : Guarded tail) : Guarded (.letOp op args tail) := ⟨h, ht⟩

macro "diag_guarded_body" body:ident : tactic => `(tactic|
  (unfold $body
   repeat' (apply guarded_cons
            · check_guarded_op)
   trivial))

macro "diag_local_body" body:ident : tactic => `(tactic|
  (unfold $body
   repeat' (apply expiryLocal_cons
            · intro args k file timer deadline time
              first
              | check_expiry_op
              | (apply exec_local
                 · intro s pc
                   first
                   | rfl
                   | (apply and_congr
                      · simp (disch := exact pc) only [X87Guard, DivPre, forAllInputs_dataLoadPre,
                            forAllInputs_dataCallMemPre, forAllInputs_dataCallMemRexPre,
                            forAllInputs_dataCallPre, forAllInputs_dataJmpRegPre,
                            forAllInputs_divPre, forAllInputs_dataPushMemPre]
                        all_goals rfl
                      · rfl)
                 · intro s; rfl))
   trivial))

theorem guarded_table_nil : ∀ b body, (Table.nil : Table (Body KernelData)).get? b = some body →
    Guarded body := by intro _ _ h; cases h

theorem guarded_table_node (v : Body KernelData) (l r : Table (Body KernelData)) (hv : Guarded v)
    (hl : ∀ b body, l.get? b = some body → Guarded body)
    (hr : ∀ b body, r.get? b = some body → Guarded body) :
    ∀ b body, (Table.node v l r).get? b = some body → Guarded body := by
  intro b body h
  cases b with
  | zero => cases h; exact hv
  | succ b =>
    simp only [Table.get?] at h
    split at h
    · exact hl _ _ h
    · exact hr _ _ h

private def localTree (lemmas : Array Ident) : Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => `(expiryLocal_table_nil _)
  | fuel + 1, i, stride => do
    let some leaf := lemmas[i]? | return ← `(expiryLocal_table_nil _)
    let left ← localTree lemmas fuel (i + stride) (stride * 2)
    let right ← localTree lemmas fuel (i + 2 * stride) (stride * 2)
    `(expiryLocal_table_node _ _ _ _ ($leaf _) $left $right)

private def guardedTree (lemmas : Array Ident) : Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => `(guarded_table_nil)
  | fuel + 1, i, stride => do
    let some leaf := lemmas[i]? | return ← `(guarded_table_nil)
    let left ← guardedTree lemmas fuel (i + stride) (stride * 2)
    let right ← guardedTree lemmas fuel (i + 2 * stride) (stride * 2)
    `(guarded_table_node _ _ _ ($leaf _) $left $right)

/-- Certify `ExpiryLocal` and `Guarded` for every block of a lifted function. -/
elab "diag_certify_fn " fn:ident size:num : command => do
  let sym := fn.getId
  let ir := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ `ir)
  let place := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ sym.toString))
  let mut locLemmas := #[]
  let mut grdLemmas := #[]
  for i in [:size.getNat] do
    let block := Name.mkSimple ("b" ++ toString i)
    let body := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ sym ++ block)
    let locLeaf := mkIdent (sym ++ Name.mkSimple ("loc_b" ++ toString i))
    let grdLeaf := mkIdent (sym ++ Name.mkSimple ("grd_b" ++ toString i))
    elabCommand (← `(command| private theorem $locLeaf (p : Placement) :
        ExpiryLocal code ($body p) := by diag_local_body $body))
    elabCommand (← `(command| private theorem $grdLeaf (p : Placement) :
        Guarded ($body p) := by diag_guarded_body $body))
    locLemmas := locLemmas.push locLeaf
    grdLemmas := grdLemmas.push grdLeaf
  let lTree ← localTree locLemmas locLemmas.size 0 1
  let gTree ← guardedTree grdLemmas grdLemmas.size 0 1
  let locName := mkIdent (sym ++ `localBlocks)
  let grdName := mkIdent (sym ++ `guardedBlocks)
  elabCommand (← `(command| theorem $locName : ∀ b body, ($ir $place).blocks b = some body →
      ExpiryLocal code body := $lTree))
  elabCommand (← `(command| theorem $grdName : ∀ b body, ($ir $place).blocks b = some body →
      Guarded body := $gTree))

/-- Assemble a `CheckedFunction` from per-function locality, store-guard,
    target-closure, and decoder checks. -/
theorem checkedFunctionOf {count : Sym → Nat} {f : Sym} {e : Entry KernelData} {n limit : Nat}
    (entry : image.entry f = some e)
    (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (meta_ : ∀ i : Fin n,
      0 < (e.func.counts i.val).length ∧
      e.fn.code.firsts.get i.val + (e.func.counts i.val).length ≤ limit ∧
      (e.func.blocks i.val).any (Targets.targets count f) = true)
    (loc : ∀ b body, e.func.blocks b = some body → ExpiryLocal code body)
    (grd : ∀ b body, e.func.blocks b = some body → Guarded body)
    (decodes : ∀ i : Fin limit, let p := e.place.pc e.fn.code i
      0x401000 ≤ p.toNat ∧ p.toNat + shutdownWidth p ≤ 0x401000 + 69718 ∧
      shutdownDecode p = true ∧ outsideSites p = true) :
    CheckedFunction count f := by
  apply checkFunction entry _ decodes
  intro b body hb
  have lt : b < n := by
    apply Nat.lt_of_not_ge
    intro hi
    rw [past b hi] at hb
    contradiction
  obtain ⟨pos, rng, tg⟩ := meta_ ⟨b, lt⟩
  rw [hb, Option.any_some] at tg
  exact ⟨pos, rng, tg, loc b body hb, grd b body hb⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagCheck
