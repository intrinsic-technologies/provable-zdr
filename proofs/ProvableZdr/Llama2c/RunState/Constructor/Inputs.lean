import ProvableZdr.Llama2c.RunState.Constructor.Contents

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Call Regs word AllInjective KeptBytes)

set_option maxRecDepth 12000

def Config (c : Call) (m : KernelData) : Prop :=
  ∀ off val, (off,val)∈([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat × Nat)) →
    Field.Has32 m (word c.args 6+BitVec.ofNat 64 off) (BitVec.ofNat 32 val)

def ReadableCells (c : Call) (m : KernelData) : Prop :=
  ∀ a : Cell, Readable m (a.addr c) a.span.2.2

theorem site_input {c v m ptr} {f : Field} (sp : word v 4=c.rsp-120) (obj : word v 3=word c.args 7)
    (geo : Geometry c) (wr : WritableCells c m) (rd : ReadableCells c m) (inj : AllInjective m)
    (config : Config c m) (regs : RegisterFacts c ptr (atLabel f.label) v)
    (cells : CellFacts c ptr (atLabel f.label).cells m) : f.Input v m := by
  have cfg (r : Register) (h : (atLabel f.label).regs r=some .config) := regs r .config h
  have konst (r : Register) (n : Nat) (h : (atLabel f.label).regs r=some (.constant n)) := regs r (.constant n) h
  have local32 (a : Cell) (n : Nat) (h : (atLabel f.label).cells a=some (.constant n))
      (bytes : a.span.2.2=4) : Field.Has32 m (a.addr c) (BitVec.ofNat 32 n) := by
    have he := cells a _ h
    have width : a.width=32 := by rw [Cell.width,bytes]
    rw [width] at he
    exact ⟨bytes ▸ rd a,he.trans (BitVec.setWidth_ofNat_of_le (by decide : 32≤64) n)⟩
  cases f with
  | x =>
    have arg : word v 6=word c.args 6 := cfg .rsi rfl
    exact ⟨konst .rbp _ rfl,arg ▸ config 16 32 (by decide),arg ▸ config 12 32 (by decide)⟩
  | xb | xb2 | xq | xs | q | v => exact konst .rbp _ rfl
  | hb =>
    have eq : word v 12=word c.args 6 := cfg .r12 rfl
    rw [Field.Input,eq];exact config 4 11008 (by decide)
  | hb2 | hq | hs => exact konst .r13 _ rfl
  | k => rw [Field.Input,sp];exact local32 .kv 4096 rfl rfl
  | att =>
    have eq : word v 12=word c.args 6 := cfg .r12 rfl
    refine ⟨eq ▸ config 24 4096 (by decide),?_⟩
    rw [sp]
    have h := local32 .heads 32 rfl rfl
    change Field.Has32 m (c.rsp-120+0) 32 at h
    rw [show c.rsp-120+0=c.rsp-120 by bv_omega] at h
    exact h
  | logits =>
    have eq : word v 12=word c.args 6 := cfg .r12 rfl
    rw [Field.Input,eq];exact config 20 32000 (by decide)
  | keyCache =>
    have eq : word v 12=word c.args 6 := cfg .r12 rfl
    have bp : word v 5=4096 := konst .rbp _ rfl
    refine ⟨by rw [bp];rfl,eq ▸ config 8 32 (by decide),?_⟩
    have spilled := stores_correct (ws:=stores .keyCache) geo regs cells wr inj
    rw [actual_stores obj sp] at spilled
    have kv := spilled .kv (.constant 4096) rfl
    rw [sp]
    exact ⟨(Field.spillFrame .keyCache v m).readable (rd .kv),kv⟩
  | valueCache => exact konst .rbp _ rfl

end ProvableZdr.Llama2c.RunState.Constructor
