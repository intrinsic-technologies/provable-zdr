import ProvableZdr.Llama2c.Certificates.FileReader.Closure
import ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
import ProvableZdr.Llama2c.Musl.Stdio.Interior

/-! Block-level depth and edge-transfer certificates parameterized directly over
    `fileDepth`, `fileMaxDepth` (`248`), and `fileMember`, targeting the
    framework's `ProvableZdr.Llama2c.Musl.Stdio.Interior.BlockCertificateFor`.
-/

namespace ProvableZdr.Llama2c.Certificates.FileReader.Block

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Block (read_gpr4_opState_head)
open ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
open ProvableZdr.Llama2c.Certificates.FileReader.Closure

/-- Block certificate for the file-reader union closure, backed directly by
    `ProvableZdr.Llama2c.Musl.Stdio.Interior.BlockCertificateFor`. -/
abbrev FileBlockCertificate (F : Func KernelData) (f : Sym) (b : Nat)
    (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop :=
  BlockCertificateFor fileMaxDepth fileDepth fileMember F f b is

inductive FileSequence (F : Func KernelData) (f : Sym) :
    Nat → List (InstrsOn KernelData Target Target.sig Reg.count) → Prop where
  | nil {offset} : FileSequence F f offset []
  | cons {offset head tail} (checked : FileBlockCertificate F f offset head)
      (rest : FileSequence F f (offset + 1) tail) :
      FileSequence F f offset (head :: tail)

theorem FileSequence.get {F f offset blocks} (seq : FileSequence F f offset blocks) (i : Nat)
    (inside : i < blocks.length) (default : InstrsOn KernelData Target Target.sig Reg.count) :
    FileBlockCertificate F f (offset + i) (blocks.getD i default) := by
  induction seq generalizing i with
  | nil => simp at inside
  | cons head rest ih =>
    cases i with
    | zero => exact head
    | succ i =>
      simpa only [List.getD_cons_succ, Nat.add_right_comm, Nat.add_assoc, Nat.succ_eq_add_one] using
        ih i (by simpa using inside)

theorem FileSequence.atBlock {F f head rest} (checked : FileSequence F f 0 (head :: rest))
    {b} (inside : b < (head :: rest).length) :
    FileBlockCertificate F f b ((head :: rest).getD b head) := by
  simpa only [Nat.zero_add] using checked.get b inside head

theorem short_list_file {ds : List Nat}
    (short : ds.all (fun d => decide (d ≤ fileMaxDepth)) = true) :
    ∀ d ∈ ds, d ≤ fileMaxDepth :=
  fun d included => of_decide_eq_true (List.all_eq_true.mp short d included)

theorem all_fileMember {names : List Sym}
    (h : names.all (fun g => decide (g ∈ fileClosureNames)) = true) :
    ∀ g ∈ names, fileMember g :=
  fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

theorem local_values {f b d cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    (dep : fileDepth f b = d) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry fileDepth fileMember f cm before sp d
      (.jump ((⟨.local b, map.args n⟩ : Edge Target Target.sig n).eval v k)) := by
  simpa only [Edge.eval, ExitGeometry, dep, BitVec.add_sub_cancel] using eqn

theorem tail_values {f g cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    (mem : fileMember g) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry fileDepth fileMember f cm before sp 0
      (.jump ((⟨.fn g, map.args n⟩ : Edge Target Target.sig n).eval v k)) := ⟨eqn, rfl, mem⟩

theorem sys_values {f b d cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    {cont : Cont Target Target.sig Reg.count n} (target : cont.target = .local b)
    (dep : fileDepth f b = d) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry fileDepth fileMember f cm before sp d
      (.call ((⟨.sys, map.args n⟩ : Edge Target Target.sig n).eval v k) (cont.eval v)) := by
  cases cont
  cases target
  exact ⟨eqn, dep⟩

theorem switchCall_fn_values {f b d cm before sp π names} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {key : Fin n} {cont : Cont Target Target.sig Reg.count n}
    (target : cont.target = .local b)
    (dep : fileDepth f b = d)
    (allMem : ∀ g ∈ names, fileMember g)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp - 8)
    (write : Writable cm before (sp - 8) 8) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Terminator.switchCall key (VM.functionEdges π names (map.args n)) cont).eval (dialect (σ := KernelData) cm) v k) := by
  cases cont
  cases target
  simp only [Terminator.eval, Cont.eval]
  cases h : (VM.functionEdges π names (map.args n)).lookup ((dialect (σ := KernelData) cm).key v[key]) with
  | none => trivial
  | some edge =>
    obtain ⟨g, hg, heq⟩ := List.mem_map.mp (mem_of_lookup_edge h)
    have hpair := Prod.mk.inj heq
    rw [← hpair.2]
    exact ⟨eqn, dep, allMem g hg, write⟩

theorem exit_let_out {f d cm before sp p eff reads part n tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (next : ∀ val, ExitGeometry fileDepth fileMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Block.letOp (.out p eff reads part) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  exact next _

theorem exit_let_callRsp {f d cm before sp p target ret reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val, val.get 64 = (v[idx]'hbound).get 64 - 8 →
      ExitGeometry fileDepth fileMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Block.letOp (.out p (callEffect target ret) reads (.reg (.gpr 4))) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  apply next
  rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]
  simp [EffectPart.value, callEffect, pushEffect, pushAddr, stackPtr_get, Value.get_mk,
    writtenValue, Reg.ofWrite?, Option.getD, Reg.read]

theorem exit_let_callReg {f d cm before sp p target ret reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val k', Writable cm k ((v[idx]'hbound).get 64 - 8) 8 →
      ExitGeometry fileDepth fileMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Block.letOp (.exec p (ForAllInputs (DataCallPre p target)) (callEffect target ret) reads) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, exec_callReg_kernel]
  by_cases h : Writable cm k (((Reg.gpr 4).read (Op.state p reads (v.select indices) k)).get 64 - 8) 8 ∧
      (target (Op.state p reads (v.select indices) k)).toNat < LinuxUserProofs.Memory.userLimit
  · simp only [h]; exact next _ _ (by rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]; exact h.1)
  · simp only [h, ite_false]; trivial

theorem exit_let_callMem {f d cm before sp p am reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val k', Writable cm k ((v[idx]'hbound).get 64 - 8) 8 →
      ExitGeometry fileDepth fileMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Block.letOp (.exec p (ForAllInputs (DataCallMemPre p am))
        (callEffect (callMemPtr p am) (p + BitVec.ofNat 64 (callMemLen am))) reads) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, exec_callMem_kernel]
  by_cases h : (Writable cm k (((Reg.gpr 4).read (Op.state p reads (v.select indices) k)).get 64 - 8) 8 ∧
      (memLoad k (am.addr (Op.state p reads (v.select indices) k)
        (p + BitVec.ofNat 64 (2 + am.tail.length))) 64).toNat < LinuxUserProofs.Memory.userLimit) ∧
      Readable k (am.addr (Op.state p reads (v.select indices) k)
        (p + BitVec.ofNat 64 (2 + am.tail.length))) 8
  · simp only [h]; exact next _ _ (by rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]; exact h.1.1)
  · simp only [h, ite_false]; trivial

theorem directCall_values {f g b d cm before sp} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {cont : Cont Target Target.sig Reg.count n}
    (target : cont.target = .local b)
    (dep : fileDepth f b = d)
    (mem : fileMember g)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp - 8)
    (write : Writable cm before (sp - 8) 8) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Terminator.call ⟨.fn g, map.args n⟩ cont).eval (dialect (σ := KernelData) cm) v k) := by
  cases cont
  cases target
  exact ⟨eqn, dep, mem, write⟩

theorem exit_let_callPush {f d cm before sp p target ret reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val k', Writable cm k ((v[idx]'hbound).get 64 - 8) 8 →
      ExitGeometry fileDepth fileMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Block.letOp (.exec p (ForAllInputs (DataPushPre p)) (callEffect target ret) reads) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, callEffect, exec_push_kernel]
  by_cases h : Writable cm k (((Reg.gpr 4).read (Op.state p reads (v.select indices) k)).get 64 - 8) 8
  · simp only [h]; exact next _ _ (by rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]; exact h)
  · simp only [h, ite_false]; trivial

theorem exit_let_retRsp {f d cm before sp p reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val, val.get 64 = (v[idx]'hbound).get 64 + 8 →
      ExitGeometry fileDepth fileMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry fileDepth fileMember f cm before sp d
      ((Block.letOp (.out p retEffect reads (.reg (.gpr 4))) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  apply next
  rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]
  simp [EffectPart.value, retEffect, stackPtr_get, Value.get_mk,
    writtenValue, Reg.ofWrite?, Option.getD, Reg.read]

theorem ret_values {f cm before sp} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {tag : Option (Fin n)}
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp + 8) :
    ExitGeometry fileDepth fileMember f cm before sp 0
      ((Terminator.ret (map.args n) tag).eval (dialect (σ := KernelData) cm) v k) :=
  ⟨eqn, rfl⟩

macro "file_edge_kept" i:num : tactic => `(tactic|
  (apply congrArg (Value.get 64)
   refine (args_rsp (i := $i) (by decide) rfl).trans ?_
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   all_goals rfl))

macro "file_neutral_edge" i:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   repeat' (apply exit_let; intro val k')
   simp -failIfUnchanged only [Block.eval, Terminator.eval]
   try split
   all_goals first
     | (apply local_values (by rfl); file_edge_kept $i)
     | (apply tail_values (by decide +kernel); file_edge_kept $i)
     | (apply sys_values rfl rfl; file_edge_kept $i)
     | trivial))

macro "file_call_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   refine exit_let_callRsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   refine exit_let_callPush (idx := $i) rfl (by decide) rfl (by decide) ?_; intro _ex _k1 hwr
   apply exit_let; intro _ret _k2
   simp only [Block.eval]
   apply directCall_values rfl
   · rfl
   · decide +kernel
   · rw [args_rsp (i := $published) (by decide) rfl]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
     rw [Vector.getElem_push_last, hrsp]
   · simpa -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt] using hwr))

macro "file_switch_call_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   apply exit_let_out; intro _tgt
   refine exit_let_callRsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   first
   | refine exit_let_callReg (idx := $i) rfl (by decide) rfl (by decide) ?_
   | refine exit_let_callMem (idx := $i) rfl (by decide) rfl (by decide) ?_
   intro _ex _k1 hwr
   apply exit_let; intro _ret _k2
   simp only [Block.eval]
   apply switchCall_fn_values rfl
   · rfl
   · exact all_fileMember (by decide +kernel)
   · rw [args_rsp (i := $published) (by decide) rfl]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
     rw [Vector.getElem_push_last, hrsp]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   · simpa -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt] using hwr))

macro "file_return_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   apply exit_let_out; intro _tgt
   refine exit_let_retRsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   apply exit_let; intro _ex _k1
   simp only [Block.eval]
   apply ret_values
   rw [args_rsp (i := $published) (by decide) rfl]
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   rw [Vector.getElem_push_last, hrsp]
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]))

macro "file_stack_block" ds:term " ends " edge:tacticSeq : tactic => `(tactic|
  (intro _ _
   refine ⟨$ds, ?_, rfl, short_list_file (by decide +kernel), ?_⟩
   · chat_fast_depths
   · $edge))

end ProvableZdr.Llama2c.Certificates.FileReader.Block
