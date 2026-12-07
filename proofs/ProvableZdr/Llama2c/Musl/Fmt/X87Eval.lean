import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Lift.X87

/-! Step-equation support for the two binary64 x87 transfers on the atof("0")
path: `fldl` in decfloat and `fstpl` in strtod. The generator emits no step
equation for a block containing them (`linux.eval_report`), so these lemmas
give `cfg_eval` the outputs and guards it needs. They are local to these
proofs and stated for every placement and operand. -/

namespace ProvableZdr.Llama2c.Musl.Fmt
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUserProofs
open LinuxUser

section Values
variable {σ : Type} [PhysicalMemory σ]

theorem_by fld64Effect_fpr0 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 0)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr1 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 1)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr2 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 2)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr3 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 3)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr4 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 4)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr5 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 5)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr6 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 6)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_fpr7 (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg (.fpr 7)).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, Reg.fpr.injEq, reduceCtorEq, BitVec.reduceEq]
theorem_by fld64Effect_ftw (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg .ftw).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, reduceCtorEq]
theorem_by fld64Effect_fsw (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg .fsw).value (fld64Effect p len am t) t' = _ := by
  lift_value [fld64Effect, BitVec.add_eq, x87Slots, List.map_cons, List.map_nil, List.cons_append, List.nil_append, x87MemWrites, reduceCtorEq]
theorem_by fstp64Effect_ftw (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg .ftw).value (fstp64Effect p len am t) t' = _ := by
  lift_value [fstp64Effect, BitVec.add_eq, x87MemWrites, reduceCtorEq]
theorem_by fstp64Effect_fsw (p : BitVec 64) (len : Nat) (am : AddrMode) (t t' : X86.State σ) :
    (EffectPart.reg .fsw).value (fstp64Effect p len am t) t' = _ := by
  lift_value [fstp64Effect, BitVec.add_eq, x87MemWrites, reduceCtorEq]

theorem write_ftw_external (t : X86.State σ) (x : BitVec 16) :
    ((Operand.ftw : Operand 16).write t x).external = t.external := rfl
theorem write_fsw_external (t : X86.State σ) (x : BitVec 16) :
    ((Operand.fsw : Operand 16).write t x).external = t.external := rfl
theorem write_fcc_external (t : X86.State σ) (x : BitVec 4) :
    ((Operand.fcc 2 : Operand 4).write t x).external = t.external := rfl
theorem write_fpuPtr_external (t : X86.State σ) (x : BitVec 171) :
    ((Operand.fpuPtr : Operand 171).write t x).external = t.external := rfl
theorem write_mem_external (t : X86.State σ) (a : BitVec 64) (x : BitVec 64) :
    ((Operand.mem a : Operand 64).write t x).external = memStore t.external a x := rfl

theorem fstp64Effect_external (p : BitVec 64) (len : Nat) (am : AddrMode) (t : X86.State σ) :
    (applyWrites t (fstp64Effect p len am t).writes).external =
      memStore t.external (am.addr t (p + BitVec.ofNat 64 len)) (fstp64Value t).1 := by
  simp only [fstp64Effect, x87MemWrites, BitVec.add_eq, applyWrites_cons, applyWrites_nil, Write.apply_mk,
    write_fpuPtr_external, write_fcc_external, write_fsw_external, write_ftw_external, write_mem_external]

/-- TOP in the lifted IR's FSW argument. -/
theorem x87Top_reg (t : X86.State σ) : x87Top t = fswTop ((Reg.fsw.read t).get 16) := by
  simp [x87Top, Reg.read, Value.get]

theorem read_fsw_reg (t : X86.State σ) : (Operand.fsw : Operand 16).read t = (Reg.fsw.read t).get 16 := by
  simp [Reg.read, Value.get]
theorem read_ftw_reg (t : X86.State σ) : (Operand.ftw : Operand 16).read t = (Reg.ftw.read t).get 16 := by
  simp [Reg.read, Value.get]
theorem read_fcw_reg (t : X86.State σ) : (Operand.fcw : Operand 16).read t = (Reg.fcw.read t).get 16 := by
  simp [Reg.read, Value.get]
theorem read_fpr_reg (t : X86.State σ) (r : BitVec 3) :
    (Operand.fpr r : Operand 80).read t = ((Reg.fpr r).read t).get 80 := by
  simp [Reg.read, Value.get]

theorem fld64Value_mem (t : X86.State σ) (a : BitVec 64) :
    fld64Value t a = fldConvertSpec (x87FromFloat (size := 64) (memLoad t.external a 64)).1
      (x87FromFloat (size := 64) (memLoad t.external a 64)).2 := by
  simp [fld64Value, Operand.read_mem_external]

end Values

section States

theorem Reg.read_write_fsw_kernel (v : Value) (t : KernelState) :
    Reg.fsw.read (Reg.fsw.write v t) = ⟨16, fswRest (v.get 16)⟩ := by
  simp [Reg.read, Reg.write]
theorem Reg.read_write_ftw_kernel (v : Value) (t : KernelState) :
    Reg.ftw.read (Reg.ftw.write v t) = ⟨16, v.get 16⟩ := by
  simp [Reg.read, Reg.write]
theorem Reg.read_write_fcw_kernel (v : Value) (t : KernelState) :
    Reg.fcw.read (Reg.fcw.write v t) = ⟨16, v.get 16⟩ := by
  simp [Reg.read, Reg.write]
theorem Reg.read_write_fpr_kernel (r : BitVec 3) (v : Value) (t : KernelState) :
    (Reg.fpr r).read ((Reg.fpr r).write v t) = ⟨80, v.get 80⟩ := by
  simp [Reg.read, Reg.write]

end States

section Exec
variable {code : CodeMap} {p : BitVec 64} {mem : KernelData} {e : KernelState → Effect}
  {R : List Reg} {args : Values Value R.length}

open Classical in
/-- The fldl guard: the x87 operand guard at the instruction state and a readable
source. FLD writes no memory. -/
theorem exec_x87Load_kernel {addr : KernelState → BitVec 64} {len : Nat}
    (hmem' : ∀ t, (e t).components.filter Component.isMem = []) :
    OpOn.eval code (.exec p (X87Guard false (ForAllInputs (DataLoadPre p addr len))) e R) args mem =
      if X87StackOk false (Op.state p R args mem) ∧ Readable mem (addr (Op.state p R args mem)) len then
        some (⟨1, 0⟩, mem) else none := by
  have hmem := fun t => noMem_of_filter (hmem' t)
  have hg : Guard code (X87Guard false (ForAllInputs (DataLoadPre p addr len))) e (Op.state p R args mem) mem ↔
      X87StackOk false (Op.state p R args mem) ∧ Readable mem (addr (Op.state p R args mem)) len := by
    rw [Guard, X87Guard, forAllInputs_dataLoadPre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel]
    exact and_iff_left (writesOk_noMem (hmem _))
  by_cases h : X87StackOk false (Op.state p R args mem) ∧ Readable mem (addr (Op.state p R args mem)) len
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte, external_noMem (hmem _), Op.state_external_kernel]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

open Classical in
/-- The fstpl guard: the popping x87 guard and a writable destination. The
memory afterwards is the effect's single eight-byte store. -/
theorem exec_x87Store_kernel {addr : KernelState → BitVec 64} {len : Nat}
    (hmem : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpOn.eval code (.exec p (X87Guard true (ForAllInputs (DataStorePre p addr len))) e R) args mem =
      if X87StackOk true (Op.state p R args mem) ∧ Writable code mem (addr (Op.state p R args mem)) len then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem) (e (Op.state p R args mem)).writes).external)
      else none := by
  have hg : Guard code (X87Guard true (ForAllInputs (DataStorePre p addr len))) e (Op.state p R args mem) mem ↔
      X87StackOk true (Op.state p R args mem) ∧ Writable code mem (addr (Op.state p R args mem)) len := by
    rw [Guard, X87Guard, forAllInputs_dataStorePre (Op.state_RIP_kernel R args mem),
      Op.state_external_kernel, writesOk_store_iff (hmem _), Writable]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, ⟨h2, h3, h4⟩⟩, fun ⟨h1, ⟨h2, h3, h4⟩⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
  by_cases h : X87StackOk true (Op.state p R args mem) ∧ Writable code mem (addr (Op.state p R args mem)) len
  · simp only [OpOn.eval, hg.mpr h, h, and_self, ↓reduceIte]
  · simp only [OpOn.eval, mt hg.mp h, h, ↓reduceIte]

theorem fld64Effect_noMem (q : BitVec 64) (l : Nat) (am : AddrMode) :
    ∀ t : KernelState, (fld64Effect q l am t).components.filter Component.isMem = [] := by
  intro t
  rw [fld64Effect_components]
  rfl

theorem fstp64Effect_mem (q : BitVec 64) (l : Nat) (am : AddrMode) :
    ∀ t : KernelState, (fstp64Effect q l am t).components.filter Component.isMem =
      [.mem (am.addr t (q + BitVec.ofNat 64 l)) 8] := by
  intro t
  rw [fstp64Effect_components]
  rfl

open Classical in
@[cfg_eval ↓] theorem exec_fld64_kernel {addr : KernelState → BitVec 64} {len : Nat} {q : BitVec 64}
    {l : Nat} {am : AddrMode} :
    OpOn.eval code (.exec p (X87Guard false (ForAllInputs (DataLoadPre p addr len))) (fld64Effect q l am) R)
      args mem =
      if X87StackOk false (Op.state p R args mem) ∧ Readable mem (addr (Op.state p R args mem)) len then
        some (⟨1, 0⟩, mem) else none :=
  exec_x87Load_kernel (fld64Effect_noMem q l am)

open Classical in
@[cfg_eval ↓] theorem exec_fstp64_kernel {q : BitVec 64} {l : Nat} {am : AddrMode} :
    OpOn.eval code (.exec p (X87Guard true (ForAllInputs (DataStorePre p (fun s => am.addr s (q + BitVec.ofNat 64 l)) 8)))
      (fstp64Effect q l am) R) args mem =
      if X87StackOk true (Op.state p R args mem) ∧
          Writable code mem (am.addr (Op.state p R args mem) (q + BitVec.ofNat 64 l)) 8 then
        some (⟨1, 0⟩, (applyWrites (Op.state p R args mem) (fstp64Effect q l am (Op.state p R args mem)).writes).external)
      else none :=
  exec_x87Store_kernel (addr := fun s => am.addr s (q + BitVec.ofNat 64 l)) (fstp64Effect_mem q l am)

end Exec

section Guards
variable {σ : Type} [PhysicalMemory σ]

/-- The x87 guard in the lifted registers. -/
theorem X87StackOk_reg (pop : Bool) (s : X86.State σ) :
    X87StackOk pop s ↔
      FcwMasked ((Reg.fcw.read s).get 16) ∧ fswES ((Reg.fsw.read s).get 16) = 0 ∧
      (if pop then ftwTag ((Reg.ftw.read s).get 16) (fswTop ((Reg.fsw.read s).get 16)) ≠ 3 ∧
          X87ToFloatOk 64 ((Reg.fcw.read s).get 16)
            (((Reg.fpr (fswTop ((Reg.fsw.read s).get 16))).read s).get 80)
        else ftwTag ((Reg.ftw.read s).get 16) (fswTop ((Reg.fsw.read s).get 16) + 7) = 3) := by
  simp only [X87StackOk, Reg.read, Value.get, BitVec.setWidth_eq]

end Guards
end ProvableZdr.Llama2c.Musl.Fmt
