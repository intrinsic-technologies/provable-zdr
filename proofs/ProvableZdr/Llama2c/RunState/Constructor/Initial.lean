import ProvableZdr.Llama2c.RunState.Constructor.Memory

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes)
open Mallocng Llama2c.Calls Musl.Stdio

def savedRanges (c : Call) := StackWords.ranges c (savedWords c)

theorem savedInside {c upper} (l : Layout c upper) {r} (member : r∈savedRanges c) :
    InWindow c.rsp 1184 upper r ∧ NumDisjoint (configRange c) r := by
  obtain ⟨⟨i,value⟩,mem,rfl⟩ := List.mem_map.mp member
  have nonzero : i≠0 := by
    simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with h|h|h|h|h|h <;> rw [h.1] <;> decide
  have hi := i.isLt
  have nz : 0<i.val := Nat.pos_of_ne_zero (fun eq => nonzero (Fin.ext eq))
  have deep := l.deep
  have base : (StackWords.slot c i).toNat=c.rsp.toNat-8*i.val := l.base (by omega)
  have cfg := l.configAbove
  refine ⟨⟨8*i.val,by omega,by change 8≤8*i.val+upper;omega,rfl⟩,Or.inr ?_⟩
  change (StackWords.slot c i).toNat+8≤(word c.args 6).toNat
  omega

theorem savedConfig {p : Caller} (l : Layout p.call p.above) (r : p.here p.call.mem p.initial)
    (cfg : Config p.call p.call.mem) : Config p.call (saved p.call) := by
  have edit := StackWords.save_kept p.call (savedWords p.call) p.call.mem
  have bytes : BytesKept p.call.mem (saved p.call) [configRange p.call] := by
    apply ByteFrame.keptApart edit r.window.injective
    · intro a ha;obtain rfl := List.mem_singleton.mp ha
      exact Nat.le_trans l.configEnd (Nat.le_trans (Nat.le_add_right _ _) l.limit)
    · intro a mem
      exact Nat.le_trans (HeapHere.within r.window (savedInside l mem).1).2 r.window.read.1
    · intro a ha;obtain rfl := List.mem_singleton.mp ha
      exact fun _ hr => (savedInside l hr).2
  intro off value member
  have fit : off+4≤28 := by simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member;omega
  exact ⟨edit.readable (cfg _ _ member).1,
    (ByteFrame.keptLoad (b:=word p.call.args 6) (n:=28) bytes List.mem_cons_self fit).trans (cfg _ _ member).2⟩

theorem savedHeap {p : Caller} (l : Layout p.call p.above) (r : p.here p.call.mem p.initial) :
    p.here (saved p.call) p.initial :=
  r.kept (StackWords.save_kept p.call (savedWords p.call) p.call.mem) (fun _ hr => (savedInside l hr).1)

end ProvableZdr.Llama2c.RunState.Constructor
