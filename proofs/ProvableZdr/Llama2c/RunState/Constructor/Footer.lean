import ProvableZdr.Llama2c.RunState.Constructor.Spills

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Call Regs word savedControls Range)
open Mallocng Llama2c.Calls

theorem footer {c : Call} {v m above} (layout : Layout c above)
    (sp : word v 4=c.rsp-120) (ctrl : savedControls v=savedControls c.args)
    (window : Window m c.rsp 1184 above) (saves : StackWords.Room 6 c)
    (bounded : c.ret.toNat<Memory.userLimit) (bytes : BytesKept (saved c) m [saveRange c]) :
    Footer c v m := by
  have positive : ∀ pair∈savedWords c, pair.1≠0 := by
    intro pair member
    simp only [savedWords,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> decide
  have read (i : Fin 7) := StackWords.save_load c saves i (savedWords c) c.mem rfl positive
  have kept (k : Nat) (fit : k+8≤56) :
      memLoad m (c.rsp-48+BitVec.ofNat 64 k) 64=memLoad (saved c) (c.rsp-48+BitVec.ofNat 64 k) 64 :=
    ByteFrame.keptLoad bytes (b:=c.rsp-48) (n:=56) (by simp [saveRange]) fit
  have pc (k : Nat) (i : Fin 7) (idx : Nat) (fit : idx+8≤56)
      (slotEq : c.rsp-120+BitVec.ofNat 64 k=StackWords.slot c i)
      (keptEq : c.rsp-48+BitVec.ofNat 64 idx=StackWords.slot c i) :
      memLoad m (c.rsp-120+BitVec.ofNat 64 k) 64=StackWords.readSaved i (savedWords c) (memLoad c.mem (StackWords.slot c i) 64) := by
    rw [slotEq]
    exact ((keptEq ▸ kept idx fit)).trans (read i)
  constructor
  · intro k member
    have floor := layout.deep;have high := layout.objectEnd;have past := layout.above
    have bound : k≤120 ∧ 72≤k := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member;omega
    have base := layout.base120
    have addr : (c.rsp-120+BitVec.ofNat 64 k).toNat=(c.rsp-120).toNat+k := toNat_add_small (by have := layout.high;unfold Memory.userLimit at *;omega)
    rw [sp]
    apply window.read.sub <;> rw [addr,window.base] <;> omega
  · rw [sp];bv_omega
  · rw [sp]
    exact (by simpa [StackWords.slot,StackWords.readSaved,savedWords,Call.ret] using pc 120 0 48 (by decide) (by change c.rsp-120+120=c.rsp-0;bv_omega) (by change c.rsp-48+48=c.rsp-0;bv_omega))
  · exact bounded
  · rw [sp];exact pc 72 6 0 (by decide) (by change c.rsp-120+72=c.rsp-48;bv_omega) (by change c.rsp-48+0=c.rsp-48;bv_omega)
  · rw [sp];exact pc 80 5 8 (by decide) (by change c.rsp-120+80=c.rsp-40;bv_omega) (by change c.rsp-48+8=c.rsp-40;bv_omega)
  · rw [sp];exact pc 88 4 16 (by decide) (by change c.rsp-120+88=c.rsp-32;bv_omega) (by change c.rsp-48+16=c.rsp-32;bv_omega)
  · rw [sp];exact pc 96 3 24 (by decide) (by change c.rsp-120+96=c.rsp-24;bv_omega) (by change c.rsp-48+24=c.rsp-24;bv_omega)
  · rw [sp];exact pc 104 2 32 (by decide) (by change c.rsp-120+104=c.rsp-16;bv_omega) (by change c.rsp-48+32=c.rsp-16;bv_omega)
  · rw [sp];exact pc 112 1 40 (by decide) (by change c.rsp-120+112=c.rsp-8;bv_omega) (by change c.rsp-48+40=c.rsp-8;bv_omega)
  · exact ctrl

end ProvableZdr.Llama2c.RunState.Constructor
