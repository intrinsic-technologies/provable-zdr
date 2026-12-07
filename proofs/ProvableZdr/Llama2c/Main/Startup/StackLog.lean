import ProvableZdr.Llama2c.Main.Startup.Constructor

namespace ProvableZdr.Llama2c.Main.Startup.Constructor
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Word indices count down from the launch RSP. The deepest constructor
    write is the scratch push in `_init`, twelve words below launch RSP. -/
abbrev Index := Fin 12
def addr (raw : BitVec 64) (i : Index) := raw-BitVec.ofNat 64 (8*(i.val+1))
abbrev Log := List (Index × BitVec 64)

noncomputable def written (raw : BitVec 64) (m : KernelData) : Log → KernelData
  | [] => m
  | (i,w)::xs => memStore (written raw m xs) (addr raw i) w

structure Window (raw : BitVec 64) (m : KernelData) : Prop where
  stack : Musl.Fmt.Region m (raw-65536) 65536
  inj : AllInjective m
  high : 0x415de8+65536≤raw.toNat
  top : raw.toNat≤Memory.userLimit

namespace Window

variable {raw : BitVec 64} {m : KernelData} (h : Window raw m)

include h

theorem address (i : Index) : (addr raw i).toNat=raw.toNat-8*(i.val+1) := by
  have := h.high
  have := i.isLt
  exact Span.stackNat (by omega)

theorem access (i : Index) : Readable m (addr raw i) 8 ∧ Writable Img.image.code m (addr raw i) 8 := by
  let d := 8*(i.val+1)
  have small : 8≤d ∧ d≤96 := by have := i.isLt; dsimp [d]; omega
  have eq : raw-65536+BitVec.ofNat 64 (65536-d)=addr raw i :=
    (Musl.Fmt.Region.sub_as_offset (j:=65536) (k:=d) (by omega) (by decide) (by have := h.high; omega)).symm
  rw [←eq]
  exact ⟨h.stack.readAt _ _ (by omega) (by decide),h.stack.writeAt _ _ (by omega) (by decide)⟩

omit h in
theorem writes (xs : Log) : KeptBytes m (written raw m xs) (xs.reverse.map fun e => (addr raw e.1,8)) := by
  induction xs with
  | nil => exact KeptBytes.refl _ _
  | cons head xs ih =>
    rcases head with ⟨i,w⟩
    simpa only [written,Nat.reduceDiv,List.reverse_cons,List.map_append,List.map_cons,List.map_nil] using
      ih.trans (KeptBytes.store _ (addr raw i) w)

theorem atWrites (xs : Log) : Window raw (written raw m xs) :=
  ⟨h.stack.ofSpace (writes xs).space,h.inj.of_space (writes xs).space,h.high,h.top⟩

theorem load (xs : Log) (i : Index) :
    memLoad (written raw m xs) (addr raw i) 64=(xs.lookup i).getD (memLoad m (addr raw i) 64) := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨j,w⟩ := head
    have win := h.atWrites xs
    by_cases eq : i=j
    · subst j
      simpa [written,List.lookup] using memLoad_memStore_kernel Img.image.code (written raw m xs)
        (addr raw i) (by decide) (by decide) w (win.access i).2
    · have apart : Apart (written raw m xs) (addr raw i) 8 (addr raw j) 8 := by
        apply win.inj.apart (win.access i).1.1 (win.access j).1.1
        have diff : i.val≠j.val := fun e => eq (Fin.ext e)
        have := h.high
        have := i.isLt
        have := j.isLt
        simp only [NumDisjoint,h.address]
        omega
      simpa [written,List.lookup,show (i == j)=false from beq_eq_false_iff_ne.mpr eq] using
        (memLoad_memStore_apart_kernel (written raw m xs) w (win.access i).1.1 apart).trans ih

theorem bounds {xs : Log} {r : Range} (mem : r∈xs.reverse.map fun e => (addr raw e.1,8)) :
    0x416fa8≤r.1.toNat ∧ r.1.toNat+r.2≤raw.toNat := by
  obtain ⟨⟨i,w⟩,_,rfl⟩ := List.mem_map.mp mem
  change 0x416fa8≤(addr raw i).toNat ∧ (addr raw i).toNat+8≤raw.toNat
  rw [h.address]
  have := h.high
  have := i.isLt
  omega

theorem argv {ptr} (args : Argv.LaunchArgs m raw ptr) (xs : Log) : Argv.LaunchArgs (written raw m xs) raw ptr :=
  args.afterWrites h.inj (writes xs) fun _ mem => (h.bounds mem).2

theorem literals (lit : Argv.Literals m) (xs : Log) : Argv.Literals (written raw m xs) := by
  apply lit.afterWrites h.inj (writes xs)
  intro r mem
  obtain ⟨lo,hi⟩ := h.bounds mem
  exact ⟨by omega,Nat.le_trans hi h.top⟩

theorem callback (xs : Log) : memLoad (written raw m xs) 0x416fa0 64=memLoad m 0x416fa0 64 := by
  apply (writes xs).load_disj h.inj (by decide)
  intro r mem
  obtain ⟨lo,hi⟩ := h.bounds mem
  exact ⟨Nat.le_trans hi h.top,Or.inl lo⟩

end Window
end ProvableZdr.Llama2c.Main.Startup.Constructor
