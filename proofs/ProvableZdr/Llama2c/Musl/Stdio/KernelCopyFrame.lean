import ProvableZdr.Llama2c.Musl.Stdio.WinsizeKernel

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem copyCell {sp : AddressSpace} {p o : Nat} (inside : o<BackingStore.pageSize)
    (b : BackingStore) (address : Nat) (byte : UInt8) (outside : Memory.location sp address≠some (p,o)) :
    (sp.writeByte b address byte).read p o=b.read p o := by
  unfold AddressSpace.writeByte
  cases hr : sp.resolve address with
  | none => rfl
  | some r =>
    obtain ⟨m,page,off⟩ := r
    have loc : Memory.location sp address=some (page,off) := by simp [Memory.location,hr]
    have other : (page,off)≠(p,o) := fun eq => outside (loc.trans (congrArg some eq))
    simp only [Memory.read_write _ _ _ _ _ _ (Memory.location_offset _ _ _ _ loc) inside,other,↓reduceIte]

private theorem copiedCells {sp : AddressSpace} {p o a : Nat} (inside : o<BackingStore.pageSize)
    (xs : List (UInt8 × Nat)) (b : BackingStore) (outside : ∀ e∈xs, Memory.location sp (a+e.2)≠some (p,o)) :
    (xs.foldl (fun store e => sp.writeByte store (a+e.2) e.1) b).read p o=b.read p o := by
  induction xs generalizing b with
  | nil => rfl
  | cons e xs ih =>
    exact (ih _ (fun x hx => outside x (List.mem_cons_of_mem _ hx))).trans (copyCell inside _ _ _ (outside e List.mem_cons_self))

/-- A kernel copy into ordinary user pages preserves the allocation cursor and
all physical backing cells outside the destination, including unmapped cells. -/
theorem copyFrame {k : KernelData} {sp : AddressSpace} {p : Ptr} {bytes : List UInt8} {b : BackingStore} {n : Nat}
    (sel : k.currentSpace?=some sp) (low : p.toNat+n≤Memory.userLimit) (length : bytes.length≤n)
    (store : sp.writeBytes k.backing p.toNat bytes=some b) : KeptBytes k {k with backing:=b} [(p,n)] := by
  have space : Memory.space k=sp := congrArg (fun z : Option AddressSpace => z.getD {}) sel
  refine ⟨⟨b,rfl⟩,?_,writeBytes_nextPage store,?_⟩
  · intro x hx apart
    rw [memByte_kernel _ _ hx,memByte_kernel _ _ hx]
    change Memory.byte (Memory.space k) b x.toNat=Memory.byte (Memory.space k) k.backing x.toNat
    apply byte_writeBytes_other store
    intro i hi cell loc xloc
    have hn : i<n := by omega
    apply (apart (p,n) (by simp)) 0 (by decide) i hn cell (by simpa using xloc)
    simpa only [toNat_add_ofNat low hn,space] using loc
  · intro page off inside apart
    have separate (e : UInt8 × Nat) (he : e∈bytes.zipIdx) : Memory.location sp (p.toNat+e.2)≠some (page,off) := by
      have hi := List.snd_lt_of_mem_zipIdx he
      have hn : e.2<n := by omega
      simpa only [space,toNat_add_ofNat low hn] using apart (p,n) (by simp) e.2 hn
    unfold AddressSpace.writeBytes at store
    simp only [Option.bind_eq_bind,guard] at store
    split at store
    · simp only [Option.bind_some,Option.pure_def,Option.some.injEq] at store
      subst b
      exact copiedCells inside _ _ separate
    · simp [failure] at store

theorem Winsize.Effect.frame {k sp p raw out} (h : Winsize.Buffer k sp p) (e : Winsize.Effect k sp p raw out) :
    KeptBytes k out [(p,8)] := by
  cases e with
  | hungUp => exact KeptBytes.refl _ _
  | reported size n b count wrote =>
    have bound : AddressSpace.userAddressLimit≤Memory.userLimit := by decide
    exact copyFrame h.selected (Nat.le_trans h.low bound) (Nat.le_trans (List.length_take_le ..) count) wrote

end ProvableZdr.Llama2c.Musl.Stdio

