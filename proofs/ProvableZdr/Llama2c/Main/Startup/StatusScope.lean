import ProvableZdr.Llama2c.Main.Startup.StatusKernel
import X86Proofs.VM.Preserve

namespace ProvableZdr.Llama2c.Main.Startup.Status.Scope
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img

/-- All functions reachable inside the active __init_libc invocation. -/
def names : List Sym := ["__init_libc","__init_tls","__init_ssp","__copy_tls","memcpy","__set_thread_area"]

theorem frames {f} (member : f ∈ names) : Frames f := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact libcFrames | exact tlsFrames | exact sspFrames | exact copyFrames | exact memcpyFrames | exact areaFrames

def stackOk : List (Frame KernelData) → Prop
  | [] => True
  | .call f _ _ :: rest => f ∈ names ∧ stackOk rest
  | _ => False

def inside (t : Thread KernelData) : Prop := t.fn ∈ names ∧ stackOk t.stack

private noncomputable def lookupBlock (f : Sym) (k : Nat) := (image.func f).bind (fun F => F.blocks k)

private def endOk : Thread.Outcome KernelData → Prop
  | .next t => inside t
  | .kernel _ _ (.block f _ k stack) => (f ∈ names ∧ stackOk stack) ∧ (lookupBlock f k).isSome = true
  | .kernel _ _ _ => False
  | _ => True

private def targetOk : Target → Bool
  | .fn g => names.contains g
  | .local _ | .sys | .trap => true
  | _ => false

private noncomputable def localReturn (f : Sym) : Target → Bool
  | .local k => (lookupBlock f k).isSome
  | _ => false

private noncomputable def checked (f : Sym) {n} : Body KernelData n → Bool
  | .letOp _ _ next => checked f next
  | .terminate (.br e) => targetOk e.target
  | .terminate (.condBr _ x y) => targetOk x.target && targetOk y.target
  | .terminate (.switchBr _ cases) => cases.all (fun e => targetOk e.2.target)
  | .terminate (.switchCall _ cases c) => localReturn f c.target && cases.all (fun e => targetOk e.2.target)
  | .terminate (.call e c) => localReturn f c.target && targetOk e.target
  | .terminate (.ret _ _) => true

private theorem enter {f b v m s} (fn : f∈names) (stack : stackOk s) :
    endOk (.ofOption (Thread.enter image f b v m s)) := by
  cases eq : Thread.enter image f b v m s with
  | none => trivial
  | some t => obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some eq; exact ⟨fn,stack⟩

private theorem enterFn {f v m s} (fn : f∈names) (stack : stackOk s) :
    endOk (.ofOption (Thread.enterFn image f v m s)) := by
  unfold Thread.enterFn; split
  · trivial
  · exact enter fn stack

private theorem ret {s} (stack : stackOk s) (o : Output Value KernelData Reg.count) :
    endOk (Thread.ret image s o) := by
  cases s with
  | nil => trivial
  | cons fr rest =>
    cases fr with
    | call f b g => rw [Thread.ret_call]; split
                    · exact enter stack.1 stack.2
                    · trivial
    | restorer | signal => exact stack.elim

private theorem jump {n f s} (fn : f∈names) (stack : stackOk s) (b : Nat)
    (v : Values Value n) (m : KernelData) (e : Edge Target Target.sig n) (ok : targetOk e.target = true) :
    endOk (Thread.transfer image f b s (.jump (e.eval v m))) := by
  obtain ⟨target,args⟩ := e
  cases target with
  | «local» => exact enter fn stack
  | fn g => exact enterFn (List.contains_iff_mem.mp ok) stack
  | sys | trap => trivial
  | _ => contradiction

private theorem call {n f s} (fn : f∈names) (stack : stackOk s) (b : Nat)
    (v : Values Value n) (m : KernelData) (e : Edge Target Target.sig n)
    (fr : CFG.StackFrame Value Target Target.sig Reg.count) {k} (loc : fr.target = .local k)
    (valid : (lookupBlock f k).isSome = true) (ok : targetOk e.target = true) : endOk (Thread.transfer image f b s (.call (e.eval v m) fr)) := by
  obtain ⟨tar,_,_,guard⟩ := fr
  cases loc
  obtain ⟨tar,args⟩ := e
  cases tar with
  | «local» => exact enter (s := .call f k guard :: s) fn ⟨fn,stack⟩
  | fn g => exact enterFn (s := .call f k guard :: s) (List.contains_iff_mem.mp ok) ⟨fn,stack⟩
  | sys | trap => exact ⟨⟨fn,stack⟩,valid⟩
  | _ => contradiction

private theorem bodyEnd {n f s} (fn : f∈names) (stack : stackOk s) (b : Nat)
    (body : Body KernelData n) (ok : checked f body = true) (v : Values Value n) (m : KernelData) :
    endOk (Thread.transfer image f b s (body.eval (dialect image.code) v m)) := by
  induction body generalizing m with
  | letOp op args next ih =>
    rw [Block.eval]; split
    · exact ih ok _ _
    · trivial
  | terminate term =>
    cases term with
    | br e => exact jump fn stack b v m e ok
    | condBr i x y =>
      rw [Block.eval,Terminator.eval]; split
      · exact jump fn stack b v m x (Bool.and_eq_true_iff.mp ok).1
      · exact jump fn stack b v m y (Bool.and_eq_true_iff.mp ok).2
    | switchBr i cases =>
      rw [Block.eval,Terminator.eval]; split
      · rename_i e he
        exact jump fn stack b v m e (List.all_eq_true.mp ok _ (mem_of_lookup_edge he))
      · trivial
    | switchCall i cases c =>
      have pair := Bool.and_eq_true_iff.mp ok
      rw [Block.eval,Terminator.eval]; split
      · rename_i e he
        cases loc : c.target with
        | «local» k => exact call fn stack b v m e (c.eval v) loc (by simpa only [loc,localReturn] using pair.1) (List.all_eq_true.mp pair.2 _ (mem_of_lookup_edge he))
        | _ => simp [loc,localReturn] at pair
      · trivial
    | call e c =>
      have pair := Bool.and_eq_true_iff.mp ok
      cases loc : c.target with
      | «local» k => exact call fn stack b v m e (c.eval v) loc (by simpa only [loc,localReturn] using pair.1) pair.2
      | _ => simp [loc,localReturn] at pair
    | ret => exact ret stack _

set_option maxRecDepth 8192
private theorem table {f F b B} (hf : f ∈ names) (fn : image.func f = some F) (hb : F.blocks b = some B) :
    checked f B = true := by
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · have found : image.func "__init_libc" = some (Fn.__init_libc.ir place___init_libc) := by rfl
    rw [found] at fn; cases fn
    exact Table.all_get? (t := Fn.__init_libc.blockTable place___init_libc) (p := checked _) rfl hb
  · have found : image.func "__init_tls" = some (Fn.__init_tls.ir place___init_tls) := by rfl
    rw [found] at fn; cases fn
    exact Table.all_get? (t := Fn.__init_tls.blockTable place___init_tls) (p := checked _) rfl hb
  · have found : image.func "__init_ssp" = some (Fn.__init_ssp.ir place___init_ssp) := by rfl
    rw [found] at fn; cases fn
    exact Table.all_get? (t := Fn.__init_ssp.blockTable place___init_ssp) (p := checked _) rfl hb
  · have found : image.func "__copy_tls" = some (Fn.__copy_tls.ir place___copy_tls) := by rfl
    rw [found] at fn; cases fn
    exact Table.all_get? (t := Fn.__copy_tls.blockTable place___copy_tls) (p := checked _) rfl hb
  · have found : image.func "memcpy" = some (Fn.memcpy.ir place_memcpy) := by rfl
    rw [found] at fn; cases fn
    exact Table.all_get? (t := Fn.memcpy.blockTable place_memcpy) (p := checked _) rfl hb
  · have found : image.func "__set_thread_area" = some (LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.ir place___set_thread_area) := by rfl
    rw [found] at fn; cases fn
    exact Table.all_get? (t := LinuxUserProofs.Musl.SetThreadArea.Generated.Fn.__set_thread_area.blockTable place___set_thread_area) (p := checked _) rfl hb

private theorem checkedAppend (f : Sym) {n m} (ops : Ops (OpOn KernelData) n m) (body : Body KernelData m) :
    checked f (ops.append body) = checked f body := by
  induction ops with
  | nil => rfl
  | letOp _ _ _ ih => exact ih body

private theorem checkedDrop (f : Sym) {n} (is : InstrsOn KernelData Target Target.sig n) (k : Nat) :
    checked f (is.drop k).2.block = checked f is.block := by
  induction is generalizing k with
  | last => cases k <;> rfl
  | cons map address bytes ops rest ih =>
    cases k with
    | zero => rfl
    | succ k => exact (ih k).trans (checkedAppend f ops rest.block).symm

private theorem atCursor {base s t} (rel : ThreadAt Img.instrs base t s) (hf : t.fn ∈ names) :
    checked t.fn t.cursor.body = true := by
  obtain ⟨e,he,⟨B,hb⟩,is,_,drop,body,_⟩ := rel
  have c := checkedDrop t.fn ((Img.instrs.fn t.fn e he).instrs t.label) t.index
  rw [drop] at c
  rw [body,c,((Img.instrs.fn t.fn e he).block _ B hb).block]
  exact table hf (Image.func_of_entry he) hb

/-- An ordinary instruction either stays inside the initializer's call tree or
    returns from the invocation. Kernel instructions retain a continuation in
    the same tree, even at blocks whose register mask omits the status word. -/
theorem step {base s t} (rel : ThreadAt Img.instrs base t s) (in_ : inside t) :
    endOk (t.step image) := by
  have ok := atCursor rel in_.1
  unfold Thread.step
  split
  · trivial
  · dsimp only; split
    · split
      · exact in_
      · trivial
    · exact bodyEnd in_.1 in_.2 _ _ ok _ _

theorem next {base s t u} (rel : ThreadAt Img.instrs base t s) (in_ : inside t) (hs : t.step image = .next u) :
    inside u := by
  have h := step rel in_
  rw [hs] at h
  exact h

theorem pending {base s t args m f site cont stack} (rel : ThreadAt Img.instrs base t s) (in_ : inside t)
    (hs : t.step image = .kernel args m (.block f site cont stack)) : f∈names ∧ stackOk stack := by
  have h := step rel in_
  rw [hs] at h
  exact h.1

theorem pendingBlock {base s t args m f F site cont stack} (rel : ThreadAt Img.instrs base t s)
    (in_ : inside t) (hs : t.step image = .kernel args m (.block f site cont stack))
    (fn : image.func f = some F) : ∃ body, F.blocks cont = some body := by
  have h := step rel in_
  rw [hs] at h
  simpa only [lookupBlock,fn,Option.bind_some,Option.isSome_iff_exists] using h.2

/-- All actual engine decisions realizing a syscall-free part of the
    initializer preserve the full status word. The source call graph supplies
    each subsequent instruction's frame, including across nested returns. -/
theorem runSteps {n a b tid} (path : StepsN image n a b) {x : LinuxUserProofs.VM.State image}
    (ag : Agrees Img.instrs.lifting x) (hr : Running x tid a) (start : inside a)
    (inputs : List StepInputs) (len : inputs.length = n) :
    ∃ y, (linuxUserVM image Img.instrs.knows).run x (inputs.map .run) = ⟨y,[],.exhausted⟩ ∧
      Running y tid b ∧ Agrees Img.instrs.lifting y ∧ inside b ∧ y.machine.FP87_Status = x.machine.FP87_Status := by
  induction path generalizing x inputs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    exact ⟨x,rfl,hr,ag,start,rfl⟩
  | succ hs rest ih =>
    cases inputs with
    | nil => exact nomatch len
    | cons i more =>
      obtain ⟨y,step,hr',ag'⟩ := Img.instrs.run_step hs ag hr i
      have status := runNext ag hr (frames start.1) hs step
      obtain ⟨z,run,rz,az,iz,sz⟩ := ih ag' hr' (next (runningRel ag hr).boundary start hs) more (by simpa using len)
      refine ⟨z,?_,rz,az,iz,sz.trans status⟩
      rw [List.map_cons,DecisionSemantics.run_cons_next step,run]; rfl

end ProvableZdr.Llama2c.Main.Startup.Status.Scope
