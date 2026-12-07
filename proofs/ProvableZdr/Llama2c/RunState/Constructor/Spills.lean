import ProvableZdr.Llama2c.RunState.Constructor.Ranges
import ProvableZdr.Llama2c.RunState.Constructor.Transition
import ProvableZdr.Llama2c.RunState.Constructor.ByteFrame

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes)
open Mallocng

/-- Caller ranges explicitly named in the calloc context. Frame and object bytes may change in the caller between calls. -/
def keep (c : Call) (fixed : List Range) := frameRange c :: objectRange c :: configRange c :: fixed

theorem pushed_cells {c v m ptr} {f : Field} (geo : Geometry c) (sp : word v 4=c.rsp-120) (obj : word v 3=word c.args 7)
    (wr : WritableCells c m) (inj : AllInjective m) (regs : RegisterFacts c ptr (atLabel f.label) v)
    (cells : CellFacts c ptr (atLabel f.label).cells m) :
    CellFacts c ptr (spilled (atLabel f.label) f) (f.pushed v m) := by
  have facts := stores_correct (ws:=stores f) geo regs cells wr inj
  rw [actual_stores obj sp] at facts
  have base : (c.rsp-128).toNat=c.rsp.toNat-128 := ProvableZdr.Llama2c.rsp_sub_toNat geo.floor
  have addr : word v 4-8=c.rsp-128 := by rw [sp];bv_omega
  have low := geo.floor;have top := geo.above;have high := geo.limit
  intro a e found
  apply Eq.trans _ (facts a e found)
  apply (KeptBytes.store (f.spill v m) (word v 4-8) f.pc).load_disj (inj.of_space (f.spillFrame v m).space)
  · rw [a.bytes];exact (wr a).1
  · intro w hw;obtain rfl := List.mem_singleton.mp hw
    rw [a.bytes,addr]
    change (c.rsp-128).toNat+8≤Memory.userLimit ∧ _
    refine ⟨by omega,Or.inr ?_⟩
    change (c.rsp-128).toNat+8≤(a.addr c).toNat
    rw [a.position geo,base]
    split <;> omega

theorem kept_cells {c ptr cells m m' fixed} (h : CellFacts c ptr cells m)
    (kept : BytesKept m m' (keep c fixed)) : CellFacts c ptr cells m' := by
  intro a e eq
  apply Eq.trans _ (h a e eq)
  have b := a.bounds
  unfold Cell.addr
  cases tag : a.span.1 with
  | true =>
    simp only [tag,ite_true] at b ⊢
    exact ByteFrame.keptLoad kept (b:=word c.args 7) (n:=128) (by simp [keep,objectRange]) (by rw [a.bytes];omega)
  | false =>
    simp only [tag,Bool.false_eq_true,ite_false] at b ⊢
    exact ByteFrame.keptLoad kept (b:=c.rsp-120) (n:=128) (by simp [keep,frameRange]) (by rw [a.bytes];omega)

end ProvableZdr.Llama2c.RunState.Constructor
