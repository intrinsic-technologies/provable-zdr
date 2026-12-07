import ProvableZdr.Llama2c.Certificates.ChatCode.Closure
import ProvableZdr.Mallocng.ScratchDepth.Interior.DepthTactic
import ProvableZdr.Mallocng.ScratchDepth.Interior.TerminalTactic
import ProvableZdr.Llama2c.Img.Link
import LinuxUserProofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.Call

/-! Block-level depth and edge-transfer certificates parameterized over `chatDepth`
    and `chatMember`.

    Mirrors `ProvableZdr.Mallocng.ScratchDepth.Interior.{CheckEdges,Sequence}` without
    editing `Stdio.Interior` or `Mallocng.ScratchDepth.Interior`, and extends the
    edge tactics to cover `switchBr` (`VM.functionEdges` and `VM.tableEdges`) and
    `switchCall` (`DataCallPre`, `DataCallMemPre`, `DataCallMemRexPre`).
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.Block

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure

/-- A checked block for the `chat` closure using `chatDepth` and `chatMember`. -/
def BlockCertificate (f : Sym) (b : Nat) (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop :=
  (4,4) ∈ is.map → ∃ ds, CheckedBlock chatDepth chatMember f b ProvableZdr.Llama2c.Img.code is ds

inductive Sequence (f : Sym) : Nat → List (InstrsOn KernelData Target Target.sig Reg.count) → Prop where
  | nil {offset} : Sequence f offset []
  | cons {offset head tail} (checked : BlockCertificate f offset head) (rest : Sequence f (offset+1) tail) :
      Sequence f offset (head :: tail)

theorem Sequence.get {f offset blocks} (seq : Sequence f offset blocks) (i : Nat) (inside : i < blocks.length)
    (default : InstrsOn KernelData Target Target.sig Reg.count) :
    BlockCertificate f (offset+i) (blocks.getD i default) := by
  induction seq generalizing i with
  | nil => simp at inside
  | cons head rest ih =>
    cases i with
    | zero => exact head
    | succ i =>
      simpa only [List.getD_cons_succ,Nat.add_right_comm,Nat.add_assoc,Nat.succ_eq_add_one] using ih i (by simpa using inside)

theorem Sequence.atBlock {f head rest} (checked : Sequence f 0 (head :: rest))
    {b} (inside : b < (head :: rest).length) : BlockCertificate f b ((head :: rest).getD b head) := by
  simpa only [Nat.zero_add] using checked.get b inside head

theorem short_list {ds : List Nat} (short : ds.all (fun d => decide (d ≤ 248)) = true) :
    ∀ d ∈ ds, d ≤ 248 := fun d included => of_decide_eq_true (List.all_eq_true.mp short d included)

theorem all_chatMember {names : List Sym} (h : names.all (fun g => decide (g ∈ chatNames)) = true) :
    ∀ g ∈ names, chatMember g :=
  fun g hg => of_decide_eq_true (List.all_eq_true.mp h g hg)

theorem all_chatDepth {f : Sym} {d : Nat} {blocks : List Nat}
    (h : blocks.all (fun b => decide (chatDepth f b = d)) = true) :
    ∀ b ∈ blocks, chatDepth f b = d :=
  fun b hb => of_decide_eq_true (List.all_eq_true.mp h b hb)

theorem local_values {f b d cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    (dep : chatDepth f b = d) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry chatDepth chatMember f cm before sp d
      (.jump ((⟨.local b,map.args n⟩ : Edge Target Target.sig n).eval v k)) := by
  simpa only [Edge.eval,ExitGeometry,dep,BitVec.add_sub_cancel] using eqn

theorem tail_values {f g cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    (mem : chatMember g) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry chatDepth chatMember f cm before sp 0
      (.jump ((⟨.fn g,map.args n⟩ : Edge Target Target.sig n).eval v k)) := ⟨eqn,rfl,mem⟩

theorem sys_values {f b d cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    {cont : Cont Target Target.sig Reg.count n} (target : cont.target = .local b)
    (dep : chatDepth f b = d) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry chatDepth chatMember f cm before sp d
      (.call ((⟨.sys,map.args n⟩ : Edge Target Target.sig n).eval v k) (cont.eval v)) := by
  cases cont
  cases target
  exact ⟨eqn,dep⟩

theorem switchBr_fn_values {f cm before sp π names} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {key : Fin n}
    (allMem : ∀ g ∈ names, chatMember g)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry chatDepth chatMember f cm before sp 0
      ((Terminator.switchBr key (VM.functionEdges π names (map.args n))).eval (dialect (σ := KernelData) cm) v k) := by
  simp only [Terminator.eval]
  cases h : (VM.functionEdges π names (map.args n)).lookup ((dialect (σ := KernelData) cm).key v[key]) with
  | none => trivial
  | some edge =>
    obtain ⟨g, hg, heq⟩ := List.mem_map.mp (mem_of_lookup_edge h)
    have hpair := Prod.mk.inj heq
    rw [← hpair.2]
    exact ⟨eqn, rfl, allMem g hg⟩

theorem switchBr_local_values {f d cm before sp π fc blocks} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {key : Fin n}
    (allDep : ∀ b ∈ blocks, chatDepth f b = d)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Terminator.switchBr key (VM.tableEdges π fc blocks (map.args n))).eval (dialect (σ := KernelData) cm) v k) := by
  simp only [Terminator.eval]
  cases h : (VM.tableEdges π fc blocks (map.args n)).lookup ((dialect (σ := KernelData) cm).key v[key]) with
  | none => trivial
  | some edge =>
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp (mem_of_lookup_edge h)
    have hpair := Prod.mk.inj heq
    rw [← hpair.2]
    simpa only [Edge.eval, ExitGeometry, allDep b hb, BitVec.add_sub_cancel] using eqn

theorem switchCall_fn_values {f b d cm before sp π names} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {key : Fin n} {cont : Cont Target Target.sig Reg.count n}
    (target : cont.target = .local b)
    (dep : chatDepth f b = d)
    (allMem : ∀ g ∈ names, chatMember g)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp - 8)
    (write : Writable cm before (sp - 8) 8) :
    ExitGeometry chatDepth chatMember f cm before sp d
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

theorem read_gpr4_opState_head {p : BitVec 64} {reads : List Reg} {n m idx : Nat}
    {v : Values Value n} {indices : Vector (Fin n) m} {k : KernelData}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < m)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n) :
    ((Reg.gpr 4).read (Op.state p reads (v.select indices) k)).get 64 =
      (v[idx]'hbound).get 64 := by
  cases reads with
  | nil => simp at hr
  | cons r rest =>
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    have hhd : (v.select indices).toList = (v.select indices)[0] :: (v.select indices).toList.tail := by
      cases hl : (v.select indices).toList with
      | nil =>
        have hlen : 0 < (v.select indices).toList.length := by simpa using hm
        simp [hl] at hlen
      | cons a as =>
        have h0 : (v.select indices).toList[0]'(by simp [hl]) = (v.select indices)[0] :=
          Vector.getElem_toList (by simpa using hm)
        simp only [hl, List.getElem_cons_zero] at h0
        simp [h0]
    rw [Op.state, hhd, List.zip_cons_cons, read_stateOf_cons_kernel, ite_eq_left rfl,
      Reg.read_write_gpr_kernel, Value.get_mk, Values.getElem_select]
    cases hidx; rfl

theorem exit_let_out {f d cm before sp p eff reads part n tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (next : ∀ val, ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Block.letOp (.out p eff reads part) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  exact next _

theorem exit_let_callRsp {f d cm before sp p target ret reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val, val.get 64 = (v[idx]'hbound).get 64 - 8 →
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry chatDepth chatMember f cm before sp d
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
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry chatDepth chatMember f cm before sp d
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
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry chatDepth chatMember f cm before sp d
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

theorem exit_let_callMemRex {f d cm before sp p am reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val k', Writable cm k ((v[idx]'hbound).get 64 - 8) 8 →
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Block.letOp (.exec p (ForAllInputs (DataCallMemRexPre p am))
        (callEffect (callMemRexPtr p am) (p + BitVec.ofNat 64 (callMemRexLen am))) reads) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, exec_callMemRex_kernel_ptr]
  by_cases h : (Writable cm k (((Reg.gpr 4).read (Op.state p reads (v.select indices) k)).get 64 - 8) 8 ∧
      (callMemRexPtr p am (Op.state p reads (v.select indices) k)).toNat < LinuxUserProofs.Memory.userLimit) ∧
      Readable k (am.addr (Op.state p reads (v.select indices) k)
        (p + BitVec.ofNat 64 (callMemRexLen am))) 8
  · simp only [h]; exact next _ _ (by rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]; exact h.1.1)
  · simp only [h, ite_false]; trivial

theorem directCall_values {f g b d cm before sp} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {cont : Cont Target Target.sig Reg.count n}
    (target : cont.target = .local b)
    (dep : chatDepth f b = d)
    (mem : chatMember g)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp - 8)
    (write : Writable cm before (sp - 8) 8) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Terminator.call ⟨.fn g, map.args n⟩ cont).eval (dialect (σ := KernelData) cm) v k) := by
  cases cont
  cases target
  exact ⟨eqn, dep, mem, write⟩

theorem exit_let_callPush {f d cm before sp p target ret reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val k', Writable cm k ((v[idx]'hbound).get 64 - 8) 8 →
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k')) :
    ExitGeometry chatDepth chatMember f cm before sp d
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
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Block.letOp (.out p retEffect reads (.reg (.gpr 4))) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  apply next
  rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]
  simp [EffectPart.value, retEffect, stackPtr_get, Value.get_mk,
    writtenValue, Reg.ofWrite?, Option.getD, Reg.read]

theorem ret_values {f cm before sp} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData} {tag : Option (Fin n)}
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp + 8) :
    ExitGeometry chatDepth chatMember f cm before sp 0
      ((Terminator.ret (map.args n) tag).eval (dialect (σ := KernelData) cm) v k) :=
  ⟨eqn, rfl⟩

macro "chat_edge_kept" i:num : tactic => `(tactic|
  (apply congrArg (Value.get 64)
   refine (args_rsp (i := $i) (by decide) rfl).trans ?_
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   all_goals rfl))

macro "chat_neutral_edge" i:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   repeat' (apply exit_let; intro val k')
   simp -failIfUnchanged only [Block.eval]
   first
   | (apply switchBr_fn_values
      · exact all_chatMember (by decide +kernel)
      · chat_edge_kept $i)
   | (apply switchBr_local_values
      · exact all_chatDepth (by decide +kernel)
      · chat_edge_kept $i)
   | (simp -failIfUnchanged only [Terminator.eval]
      try split
      all_goals first
        | (apply local_values (by rfl); chat_edge_kept $i)
        | (apply tail_values (by decide +kernel); chat_edge_kept $i)
        | (apply sys_values rfl rfl; chat_edge_kept $i)
        | trivial)))

macro "chat_call_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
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

macro "chat_switch_call_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   apply exit_let_out; intro _tgt
   refine exit_let_callRsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   first
   | refine exit_let_callReg (idx := $i) rfl (by decide) rfl (by decide) ?_
   | refine exit_let_callMem (idx := $i) rfl (by decide) rfl (by decide) ?_
   | refine exit_let_callMemRex (idx := $i) rfl (by decide) rfl (by decide) ?_
   intro _ex _k1 hwr
   apply exit_let; intro _ret _k2
   simp only [Block.eval]
   apply switchCall_fn_values rfl
   · rfl
   · exact all_chatMember (by decide +kernel)
   · rw [args_rsp (i := $published) (by decide) rfl]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
     rw [Vector.getElem_push_last, hrsp]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   · simpa -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt] using hwr))

macro "chat_return_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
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

macro "chat_stack_block" ds:term " ends " edge:tacticSeq : tactic => `(tactic|
  (intro _
   refine ⟨$ds, ?_, rfl, short_list (by decide +kernel), ?_⟩
   · instruction_depths
   · $edge))

end ProvableZdr.Llama2c.Certificates.ChatCode.Block
