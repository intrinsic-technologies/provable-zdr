import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge
import ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge
import ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt
import ProvableZdr.Llama2c.Musl.Stdio.Interior

/-! Generalized block-level depth and edge-transfer certificates parameterized over
    `maxDepth : Nat` (instantiated at `chatMaxDepth = 8360`), backed directly by
    the framework's `Mallocng.ScratchDepth.Interior.CheckedBlockAt` and
    `ProvableZdr.Llama2c.Musl.Stdio.Interior.BlockCertificateFor`.
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure
open ProvableZdr.Llama2c.Certificates.ChatCode.Block
open ProvableZdr.Llama2c.Certificates.ChatCode.DeadBlockExt

/-- Alias for the framework's `CheckedBlockAt`. -/
abbrev CheckedBlockExt := ProvableZdr.Mallocng.ScratchDepth.Interior.CheckedBlockAt

/-- Lift any `maxDepth = 248` `CheckedBlock` into a larger `maxDepth` bound. -/
theorem checkedBlock_toExt {maxDepth : Nat} (hle : 248 ≤ maxDepth)
    {depthAt member fn b cm is ds}
    (h : CheckedBlock depthAt member fn b cm is ds) :
    CheckedBlockExt maxDepth depthAt member fn b cm is ds :=
  ⟨h.depths, h.beginAt, fun d hd => Nat.le_trans (h.within d hd) hle, h.terminal⟩

/-- Block certificate for `chat`'s closure at `chatMaxDepth` (8360), backed
    directly by `ProvableZdr.Llama2c.Musl.Stdio.Interior.BlockCertificateFor`. -/
abbrev BlockCertificateExt (F : Func KernelData) (f : Sym) (b : Nat)
    (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop :=
  ProvableZdr.Llama2c.Musl.Stdio.Interior.BlockCertificateFor chatMaxDepth chatDepth chatMember F f b is

/-- Lift an existing 248-bounded `Mallocng.ScratchDepth.Interior.BlockCertificate` into `BlockCertificateExt`. -/
theorem blockCertificate_toExt {F f b is} (h : Block.BlockCertificate f b is) :
    BlockCertificateExt F f b is := fun live _ =>
  let ⟨ds, hds⟩ := h live
  ⟨ds, checkedBlock_toExt (by decide) hds⟩

inductive SequenceExt (F : Func KernelData) (f : Sym) :
    Nat → List (InstrsOn KernelData Target Target.sig Reg.count) → Prop where
  | nil {offset} : SequenceExt F f offset []
  | cons {offset head tail} (checked : BlockCertificateExt F f offset head)
      (rest : SequenceExt F f (offset+1) tail) :
      SequenceExt F f offset (head :: tail)

theorem SequenceExt.get {F f offset blocks} (seq : SequenceExt F f offset blocks) (i : Nat)
    (inside : i < blocks.length) (default : InstrsOn KernelData Target Target.sig Reg.count) :
    BlockCertificateExt F f (offset+i) (blocks.getD i default) := by
  induction seq generalizing i with
  | nil => simp at inside
  | cons head rest ih =>
    cases i with
    | zero => exact head
    | succ i =>
      simpa only [List.getD_cons_succ, Nat.add_right_comm, Nat.add_assoc, Nat.succ_eq_add_one] using
        ih i (by simpa using inside)

theorem SequenceExt.atBlock {F f head rest} (checked : SequenceExt F f 0 (head :: rest))
    {b} (inside : b < (head :: rest).length) : BlockCertificateExt F f b ((head :: rest).getD b head) := by
  simpa only [Nat.zero_add] using checked.get b inside head

theorem short_list_ext {ds : List Nat}
    (short : ds.all (fun d => decide (d ≤ chatMaxDepth)) = true) :
    ∀ d ∈ ds, d ≤ chatMaxDepth :=
  fun d included => of_decide_eq_true (List.all_eq_true.mp short d included)

/-! ## Fast `Depths` helper avoiding `whnf` unfolding of `Delta` on `d ≠ e` -/

abbrev chatStackSlot (map : RegMap) : Nat := (map.lookup 4).getD 0

theorem chat_keptAt {n m src dst d e} {ops : Ops (OpOn KernelData) n m}
    (eq : d = e) (before : (4, chatStackSlot src) ∈ src) (after : (4, chatStackSlot src) ∈ dst) :
    Delta src dst ops d e := eq ▸ Delta.kept before after

theorem chat_subAt {n m src dst d e} {ops : Ops (OpOn KernelData) n m}
    (ordered : d ≤ e) (before : (4, chatStackSlot src) ∈ src) (after : (4, chatStackSlot dst) ∈ dst)
    (effect : ∀ {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData},
      ops.eval (dialect cm) v k = some (w, u) → ∀ (hi : chatStackSlot src < n) (hj : chatStackSlot dst < m),
        w[chatStackSlot dst].get 64 = v[chatStackSlot src].get 64 - BitVec.ofNat 64 (e - d)) :
    Delta src dst ops d e := by
  apply Delta.updated before after
  intro cm v w k u ran hi hj
  exact (effect ran hi hj).trans (sub_eq_delta _ _ d e (by rw [← BitVec.ofNat_add, Nat.add_sub_of_le ordered]))

theorem chat_addAt {n m src dst d e} {ops : Ops (OpOn KernelData) n m}
    (ordered : e ≤ d) (before : (4, chatStackSlot src) ∈ src) (after : (4, chatStackSlot dst) ∈ dst)
    (effect : ∀ {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData},
      ops.eval (dialect cm) v k = some (w, u) → ∀ (hi : chatStackSlot src < n) (hj : chatStackSlot dst < m),
        w[chatStackSlot dst].get 64 = v[chatStackSlot src].get 64 + BitVec.ofNat 64 (d - e)) :
    Delta src dst ops d e := by
  apply Delta.updated before after
  intro cm v w k u ran hi hj
  exact (effect ran hi hj).trans (add_eq_delta _ _ d e (by rw [← BitVec.ofNat_add, Nat.sub_add_cancel ordered]))

macro "chat_fast_depths" : tactic => `(tactic|
  (repeat' (apply Depths.cons
            · first
              | (apply chat_keptAt (by decide)
                 · simp -failIfUnchanged only [InstrsOn.map]; decide +kernel
                 · simp -failIfUnchanged only [InstrsOn.map]; decide +kernel)
              | (apply chat_subAt (by decide)
                 · simp -failIfUnchanged only [InstrsOn.map]; decide +kernel
                 · simp -failIfUnchanged only [InstrsOn.map]; decide +kernel
                 · allocator_stack_update)
              | (apply chat_addAt (by decide)
                 · simp -failIfUnchanged only [InstrsOn.map]; decide +kernel
                 · simp -failIfUnchanged only [InstrsOn.map]; decide +kernel
                 · allocator_stack_update))
   exact Depths.last _))

/-! ## Additional terminal-edge helpers (`sub rsp, imm32` fall-through & `cutBlock`) -/

theorem local_sub_values {f b d delta cm before sp} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData}
    (dep : chatDepth f b = d + delta)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp - BitVec.ofNat 64 delta) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Terminator.br ⟨.local b, map.args n⟩).eval (dialect (σ := KernelData) cm) v k) := by
  simp only [Terminator.eval, Edge.eval, ExitGeometry, dep, eqn]
  rw [BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.add_sub_cancel]

theorem exit_let_subImm32Rsp {f d cm before sp p imm reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val, val.get 64 = (v[idx]'hbound).get 64 - BitVec.signExtend 64 imm →
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Block.letOp (.out p (subR64Imm32Effect p 4 imm) reads (.reg (.gpr 4))) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  apply next
  rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]
  simp only [cfg_eval, Value.get_mk]

macro "chat_sub_edge" i:num body:ident p:term " delta " delta:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   refine exit_let_subImm32Rsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   apply exit_let; intro _ex _k1
   simp only [Block.eval]
   apply local_sub_values (delta := $delta) rfl
   rw [args_rsp (i := $published) (by decide) rfl]
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   rw [Vector.getElem_push_last, hrsp]
   rfl))

macro "chat_cut_edge" i:num body:ident p:term : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   simp only [cutBlock, Block.eval, dialect, OpOn.eval, ExitGeometry]))

macro "chat_stack_block_ext" ds:term " ends " edge:tacticSeq : tactic => `(tactic|
  (intro _ _
   refine ⟨$ds, ?_, rfl, short_list_ext (by decide +kernel), ?_⟩
   · chat_fast_depths
   · $edge))

end ProvableZdr.Llama2c.Certificates.ChatCode.BlockExt
