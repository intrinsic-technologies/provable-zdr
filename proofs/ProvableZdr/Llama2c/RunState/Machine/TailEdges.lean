import ProvableZdr.Llama2c.RunState.Machine.EntryControl

namespace ProvableZdr.Llama2c.RunState.Machine.AfterMalloc
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- After the first malloc RET, calloc can visit its clearing code and its
    epilogue. The overflow call site is reachable only from the prologue. -/
def permitted (f : Sym) (b : Nat) : Bool :=
  if f="calloc" then decide (3 ≤ b ∧ b ≠ 7)
  else f == "__malloc_allzerop" || f == "memset"

def target (f : Sym) : Target → Bool
  | .local b => permitted f b
  | .fn g => permitted g 0
  | _ => false

def callTarget (f : Sym) : Target → Bool
  | .trap => true
  | t => target f t

private def checks (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ k => checks f k
  | _, .terminate (.br e) => target f e.target
  | _, .terminate (.condBr _ a b) => target f a.target && target f b.target
  | _, .terminate (.switchBr _ edges) => edges.all fun e => target f e.2.target
  | _, .terminate (.switchCall _ edges k) => edges.all (fun e => callTarget f e.2.target) && target f k.target
  | _, .terminate (.call e k) => callTarget f e.target && target f k.target
  | _, .terminate (.ret ..) => true

private theorem fromTable {e : X86Proofs.VM.Entry KernelData} {name n}
    (past : ∀ b, n ≤ b → e.func.blocks b = none)
    (table : ∀ b : Fin n, permitted name b.val = true → (e.func.blocks b.val).all (checks name) = true)
    {b body} (include_ : permitted name b = true) (block : e.func.blocks b = some body) :
    checks name body = true := by
  have low : b < n := by
    apply Nat.lt_of_not_ge
    intro high
    rw [past b high] at block
    contradiction
  simpa only [block,Option.all_some] using table ⟨b,low⟩ include_

private theorem blocks {f e b body} (at_ : permitted f b = true)
    (found : image.entry f = some e) (block : e.func.blocks b = some body) : checks f body = true := by
  have names : f="calloc" ∨ f="__malloc_allzerop" ∨ f="memset" := by
    by_cases isCalloc : f="calloc"
    · exact .inl isCalloc
    right
    simpa only [permitted,ite_eq_right isCalloc,Bool.or_eq_true,beq_iff_eq] using at_
  rcases names with rfl | rfl | rfl
  · let obj : X86Proofs.VM.Entry KernelData := ⟨Fn.calloc.fn,place_calloc⟩
    have linked : image.entry "calloc" = some obj :=
      Image.ofList_entry (code:=code) namesNodup (e:=obj)
        (i:=entries.findIdx (fun (x : X86Proofs.VM.Entry KernelData) => x.fn.name == "calloc")) rfl
    have same : e = obj := Option.some.inj (found.symm.trans linked)
    rw [same] at block
    exact fromTable (e:=obj) (name:="calloc") (n:=23) (Fn.calloc.blocks_past _)
      (by decide +kernel) at_ block
  · let obj : X86Proofs.VM.Entry KernelData := ⟨Fn.__malloc_allzerop.fn,place___malloc_allzerop⟩
    have linked : image.entry "__malloc_allzerop" = some obj :=
      Image.ofList_entry (code:=code) namesNodup (e:=obj)
        (i:=entries.findIdx (fun (x : X86Proofs.VM.Entry KernelData) => x.fn.name == "__malloc_allzerop")) rfl
    have same : e = obj := Option.some.inj (found.symm.trans linked)
    rw [same] at block
    exact fromTable (e:=obj) (name:="__malloc_allzerop") (n:=34) (Fn.__malloc_allzerop.blocks_past _)
      (by decide +kernel) at_ block
  · let obj : X86Proofs.VM.Entry KernelData := ⟨Fn.memset.fn,place_memset⟩
    have linked : image.entry "memset" = some obj :=
      Image.ofList_entry (code:=code) namesNodup (e:=obj)
        (i:=entries.findIdx (fun (x : X86Proofs.VM.Entry KernelData) => x.fn.name == "memset")) rfl
    have same : e = obj := Option.some.inj (found.symm.trans linked)
    rw [same] at block
    exact fromTable (e:=obj) (name:="memset") (n:=14) (Fn.memset.blocks_past _)
      (by decide +kernel) at_ block

/-- Every permitted basic block has a userspace terminator. -/
theorem noSys {f b F cont} (ok : permitted f b=true) (sys : SysCall image f F b cont) : False := by
  obtain ⟨body,atBlock,syscall⟩ := sys.block.callsSys
  cases found : image.entry f with
  | none =>
    have eqn := sys.func
    simp [Image.func,found] at eqn
  | some e =>
    have eqn := Option.some.inj ((Image.func_of_entry found).symm.trans sys.func)
    subst F
    have good := blocks ok found atBlock
    have impossible {n} (body : Body KernelData n) (good : checks f body = true) : Body.callsSys body = false := by
      induction body with
      | letOp _ _ _ ih => exact ih good
      | terminate term =>
        cases term with
        | call e k => obtain ⟨dest,v⟩ := e; cases dest <;> first | rfl | simp [checks,callTarget,target] at good
        | _ => rfl
    exact (Bool.noConfusion (syscall.symm.trans (impossible _ good)))

private theorem residual {f n} (is : InstrsOn KernelData Target Target.sig n)
    (full : checks f is.block = true) (i : Nat) : checks f (is.drop i).2.block = true := by
  have strip {n m} (ops : Ops (OpOn KernelData) n m) {body : Body KernelData m}
      (all_ : checks f (ops.append body) = true) : checks f body = true := by
    induction ops with
    | nil => exact all_
    | letOp _ _ _ ih => exact ih all_
  induction is generalizing i with
  | last => cases i <;> exact full
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact full
    | succ i => exact ih (strip _ full) i

def valid (f : Sym) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => target f loc.label = true
  | .call loc frame => callTarget f loc.label = true ∧ target f frame.target = true
  | _ => True

private theorem eval {f n} (body : Body KernelData n) (check : checks f body = true)
    (v : Values Value n) (k : KernelData) : valid f (body.eval (dialect code) v k) := by
  induction body generalizing k with
  | letOp op args more ih =>
    simp only [Block.eval]
    split
    · exact ih check _ _
    · trivial
  | terminate term =>
    cases term with
    | br e => exact check
    | condBr _ yes no =>
      obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp check
      simp only [Block.eval,Terminator.eval]; split
      · exact hy
      · exact hn
    | switchBr _ es =>
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact List.all_eq_true.mp check _ (mem_of_lookup_edge found)
      · trivial
    | switchCall _ es k =>
      obtain ⟨arms,cont⟩ := Bool.and_eq_true_iff.mp check
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact ⟨List.all_eq_true.mp arms _ (mem_of_lookup_edge found),cont⟩
      · trivial
    | call e k => exact Bool.and_eq_true_iff.mp check
    | ret => trivial


theorem control {root s t} (hat : ThreadAt instrs root t s) (here : permitted t.fn t.label=true) :
    valid t.fn (t.cursor.body.eval (dialect code) t.cursor.scope t.cursor.store) := by
  obtain ⟨e,found,⟨whole,block⟩,is,_,pos,eqn,_⟩ := hat
  have ok := blocks here found block
  rw [←((instrs.fn _ _ found).block _ _ block).block] at ok
  have rest := residual _ ok t.index
  rw [pos] at rest
  have check : checks t.fn t.cursor.body=true := eqn.symm ▸ rest
  exact eval _ check _ _

end ProvableZdr.Llama2c.RunState.Machine.AfterMalloc
