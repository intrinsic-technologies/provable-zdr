import ProvableZdr.Llama2c.Main.Argv.Entry
import ProvableZdr.Llama2c.Main.Argv.Flag
import ProvableZdr.Llama2c.Main.Argv.Handle

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

def prefixCost : Nat → Nat | 0 => 40 | 1 => 91 | 2 => 142 | 3 => 478 | 4 => 578 | _ => 678

private theorem nextCost (i : Fin 5) : prefixCost i.val + 44 + handleCost (flag i) + 3 = prefixCost (i.val+1) :=
  (show ∀ j : Fin 5, prefixCost j.val+44+handleCost (flag j)+3=prefixCost (j.val+1) by decide +kernel) i

noncomputable def head (i : Nat) (v : Regs) (m : KernelData) : Thread KernelData :=
  if i=5 then block 12 (b12 Img.place_main) v m else block 4 (b4 Img.place_main) v m

/-- The stores actually produced by the release parser. Each step begins with
    the hardware return word of strlen, followed by the selected handler. -/
inductive Writes (c : Call) : Nat → KernelData → Prop
  | start : Writes c 0 (initialStore c)
  | handle {i : Fin 5} {m n v} : Writes c i.val m → Cursor (base c) (sp c) i.val v →
      Written (flag i) v (pushed (sp c) m) n → Writes c (i.val+1) n

structure At (c : Call) (i : Nat) (v : Regs) (m : KernelData) : Prop where
  path : StepsLe Img.image (prefixCost i) (block 0 (b0 Img.place_main) c.args c.mem) (head i v m)
  cursor : Cursor (base c) (sp c) i v
  writes : Writes c i m
  fs : word v 53=word c.args 53
  mx : v[39].get 32=c.args[39].get 32
  fp : i≤2 → FPKept c.args v

/-- Only data at the two reached parser sites is admitted. The value-input
    geometry for atof may use the instruction path from the original entry. -/
structure Ready (c : Call) : Prop where
  entry : Entry c
  controls : Temperature.Controls c.args
  flagMemory : ∀ (i : Fin 5) v m, At c i.val v m → FlagInput (flag i) v m
  valueMemory : ∀ (i : Fin 5) v m w, At c i.val v m → Saved v w →
    StepsLe Img.image (prefixCost i.val+44) (block 0 (b0 Img.place_main) c.args c.mem)
      (block (flag i).label (flag i).body w (pushed (sp c) m)) →
    ValueInput (flag i) w (pushed (sp c) m)

/-- Every option executes within its release callees through the store and increment. -/
theorem nextInScope {c} (r : Ready c) (i : Fin 5) {v m} (a : At c i.val v m) :
    ∃ w n, At c (i.val+1) w n ∧ ScopedLe Img.image (iterationFns (flag i))
      (44+handleCost (flag i)+3) (head i.val v m) (head (i.val+1) w n) := by
  obtain ⟨u,scan,saved,fpGuard,_⟩ := flagHandlerScoped (flag i) v m (r.flagMemory i v m a)
  rw [a.cursor.stack] at scan
  have path := a.path
  rw [head,ite_eq_right (by have := i.isLt; omega)] at path
  have ready := path.trans scan.steps
  let k := pushed (sp c) m
  have controls (temp : flag i=.temperature) : Temperature.Controls u := by
    have early := (show ∀ j : Fin 5, flag j=.temperature → j.val≤2 by decide +kernel) i temp
    have keep := (a.fp early).trans fpGuard
    exact r.controls.ofKept (by rw [keep.mx]) keep.cw keep.sw keep.tw
  obtain ⟨w,n,selected,changed,effect,mx,fpValue⟩ := handleInScope (flag i) (r.valueMemory i v m u a saved ready) controls
  have after_ := a.cursor.kept saved
  obtain ⟨z,last,live,fpNext,fsNext⟩ := advanceScoped (i:=i) after_ changed n
  have steps := (ready.trans selected.steps).trans last.steps
  rw [nextCost] at steps
  refine ⟨z,n,⟨steps,live,.handle a.writes after_ effect,?_,?_,?_⟩,?_⟩
  · exact fsNext.trans ((congrArg Prod.fst changed.ctrl).trans ((congrArg Prod.fst saved.controls).trans a.fs))
  · rw [fpNext.mx,mx,fpGuard.mx,a.mx]
  · intro early
    have ptr := (show ∀ j : Fin 5, j.val+1≤2 → flag j=.tokenizer ∨ flag j=.mode by decide +kernel) i early
    exact (((a.fp (by omega)).trans fpGuard).trans (fpValue ptr)).trans fpNext
  · rw [head,ite_eq_right (by have := i.isLt; omega)]
    have keep := fun name (member : name∈flagFns) => flagMember (flag i) member
    exact ((scan.weaken keep).trans selected).trans (last.weaken keep)

theorem nextWithScope {c} (r : Ready c) (i : Fin 5) {v m} (a : At c i.val v m) :
    ∃ w n, At c (i.val+1) w n ∧ (flag i=.tokenizer ∨ flag i=.mode →
      ScopedLe Img.image flagFns (44+handleCost (flag i)+3) (head i.val v m) (head (i.val+1) w n)) := by
  obtain ⟨w,n,reached,path⟩ := nextInScope r i a
  exact ⟨w,n,reached,fun ptr => pointerFns (flag i) ptr ▸ path⟩

theorem next {c} (r : Ready c) (i : Fin 5) {v m} (a : At c i.val v m) :
    ∃ w n, At c (i.val+1) w n := by
  obtain ⟨w,n,reached,_⟩ := nextWithScope r i a
  exact ⟨w,n,reached⟩

/-- Consume the 12 release argv entries. The five options select their actual
    handlers in order, and main reaches its seed test in at most 678 instructions. -/
theorem parsed {c : Call} (r : Ready c) : ∃ w n, At c 5 w n := by
  obtain ⟨v,run,regs,mx,sw,tw,cw,fs⟩ := fromEntry c r.entry
  have start : At c 0 v (initialStore c) := ⟨run,regs,.start,fs,congrArg (Value.get 32) mx,fun _ => ⟨mx,sw,tw,cw⟩⟩
  obtain ⟨_,_,tokenizer⟩ := next r 0 start
  obtain ⟨_,_,mode⟩ := next r 1 tokenizer
  obtain ⟨_,_,temp⟩ := next r 2 mode
  obtain ⟨_,_,seed⟩ := next r 3 temp
  exact next r 4 seed

end ProvableZdr.Llama2c.Main.Argv
