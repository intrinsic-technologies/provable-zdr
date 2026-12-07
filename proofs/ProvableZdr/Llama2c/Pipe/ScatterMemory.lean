import LinuxUserProofs.VM.SyscallCommon
import LinuxUser.Syscalls.Files.Iovec

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Virtual address and value of each successive byte store to a single iovec. -/
def bufferWrites (address : Nat) (bytes : List UInt8) : List (Nat × UInt8) :=
  bytes.zipIdx.map fun (byte,i) => (address+i,byte)

/-- The physical iterator consumes the given prefix across buffers in array order. -/
def scatterWrites : List UserBuffer → List UInt8 → List (Nat × UInt8)
  | [], _ => []
  | b :: bs, bytes => bufferWrites b.address (bytes.take b.length) ++ scatterWrites bs (bytes.drop b.length)

@[simp] theorem scatterWrites_empty (bs : List UserBuffer) : scatterWrites bs [] = [] := by
  induction bs <;> simp [scatterWrites,bufferWrites, *]

theorem scatterWrites_values (bs : List UserBuffer) (bytes : List UInt8)
    (fit : bytes.length ≤ (bs.map (·.length)).sum) : (scatterWrites bs bytes).map Prod.snd = bytes := by
  induction bs generalizing bytes with
  | nil => cases bytes <;> simp_all [scatterWrites]
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons] at fit
    have tail := ih (bytes.drop b.length) (by simp only [List.length_drop]; omega)
    simp only [scatterWrites,List.map_append,tail,bufferWrites,List.map_map]
    have first (xs : List UInt8) : xs.zipIdx.map (fun e => e.1) = xs := List.zipIdx_map_fst ..
    change (bytes.take b.length).zipIdx.map Prod.fst ++ bytes.drop b.length = bytes
    rw [first,List.take_append_drop]

/-- Clipping the offered list first gives the same writes as consuming the
current iovec's share and passing the remaining allowance to the next iovec. -/
theorem scatterWrites_step (b : UserBuffer) (bs : List UserBuffer) (xs : List UInt8)
    (left : Nat) (cap : left ≤ xs.length) :
    let size := min b.length xs.length
    let here := min left size
    scatterWrites (b::bs) (xs.take left) =
      bufferWrites b.address ((xs.take size).take here) ++
        scatterWrites bs ((xs.drop size).take (left-here)) := by
  intro size here
  simp only [scatterWrites,List.take_take,List.drop_take]
  congr 2
  · congr 1; dsimp [size,here]; omega
  · by_cases fits : b.length ≤ xs.length
    · rw [show size = b.length from Nat.min_eq_left fits]
      congr 1
      dsimp [here,size]; omega
    · have done : left - b.length = 0 := by omega
      have zero : left - here = 0 := by dsimp [here,size]; omega
      simp [done,zero]

/-- Exact backing store obtained by applying the listed one-byte writes in order. -/
def applyWrites (sp : AddressSpace) (bk : BackingStore) (writes : List (Nat × UInt8)) : BackingStore :=
  writes.foldl (fun acc w => sp.writeByte acc w.1 w.2) bk

theorem applyWrites_append (sp bk) (xs ys : List (Nat × UInt8)) :
    applyWrites sp bk (xs ++ ys) = applyWrites sp (applyWrites sp bk xs) ys := List.foldl_append

theorem applyWrites_buffer {sp : AddressSpace} {bk out : BackingStore} {a : Nat} {xs : List UInt8}
    (stored : sp.writeBytes bk a xs = some out) : applyWrites sp bk (bufferWrites a xs) = out := by
  unfold AddressSpace.writeBytes at stored
  simp only [Option.bind_eq_bind,guard] at stored
  split at stored
  · simp only [Option.bind_some,Option.pure_def,Option.some.injEq] at stored
    simpa [applyWrites,bufferWrites,List.foldl_map] using stored
  · simp [failure] at stored

/-- If two virtual addresses refer to the same cell, the write is observable through either. -/
private theorem observed_write {sp view : AddressSpace} {a x : Nat} {cell} (bk : BackingStore) (v : UInt8)
    (w : LinuxUserProofs.Memory.location sp a = some cell) (atX : LinuxUserProofs.Memory.location view x = some cell) :
    LinuxUserProofs.Memory.byte view (sp.writeByte bk a v) x = v := by
  obtain ⟨page,off⟩ := cell
  unfold AddressSpace.writeByte
  cases resolved : sp.resolve a with
  | none => simp [LinuxUserProofs.Memory.location,resolved] at w
  | some r =>
    obtain ⟨m,p,o⟩ := r
    have eq : (p,o) = (page,off) := by simpa [LinuxUserProofs.Memory.location,resolved] using w
    cases eq
    simp only [LinuxUserProofs.Memory.byte,atX]
    rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ (LinuxUserProofs.Memory.location_offset _ _ _ _ w) (LinuxUserProofs.Memory.location_offset _ _ _ _ atX)]
    simp

/-- The backing-store frame includes cells with no virtual mapping in the caller. -/
theorem applyWrites_outsideCell (sp : AddressSpace) (bk : BackingStore) (ws : List (Nat × UInt8))
    (page : BackingStore.PageId) (off : Fin BackingStore.pageSize)
    (apart : ∀ w ∈ ws, LinuxUserProofs.Memory.location sp w.1 ≠ some (page,off.val)) :
    (applyWrites sp bk ws).read page off = bk.read page off := by
  induction ws generalizing bk with
  | nil => rfl
  | cons w ws ih =>
    change (applyWrites sp (sp.writeByte bk w.1 w.2) ws).read page off = _
    rw [ih _ (fun u h => apart u (List.mem_cons_of_mem _ h))]
    unfold AddressSpace.writeByte
    cases loc : sp.resolve w.1 with
    | none => rfl
    | some hit =>
      obtain ⟨m,p,o⟩ := hit
      have found : LinuxUserProofs.Memory.location sp w.1 = some (p,o) := by simp [LinuxUserProofs.Memory.location,loc]
      have diff : (p,o) ≠ (page,off.val) := fun eq => apart w (by simp) (found.trans (congrArg some eq))
      rw [LinuxUserProofs.Memory.read_write _ _ _ _ _ _ (LinuxUserProofs.Memory.location_offset _ _ _ _ found) off.isLt,
        ite_eq_right diff]

/-- All virtual addresses, including those in another address space, keep their
byte when their physical cell is outside every destination store. -/
theorem applyWrites_outside (sp view : AddressSpace) (bk : BackingStore) (ws : List (Nat × UInt8))
    (x : Nat) (outside : ∀ w ∈ ws, ∀ cell, LinuxUserProofs.Memory.location sp w.1 = some cell → LinuxUserProofs.Memory.location view x ≠ some cell) :
    LinuxUserProofs.Memory.byte view (applyWrites sp bk ws) x = LinuxUserProofs.Memory.byte view bk x := by
  induction ws generalizing bk with
  | nil => rfl
  | cons w ws ih =>
    exact (ih _ (fun u mem => outside u (List.mem_cons_of_mem _ mem))).trans
      (byte_writeByte_other sp view bk w.1 x w.2 (outside w (by simp)))

/-- The last store to a cell determines the observable byte, also for overlapping iovecs. -/
theorem applyWrites_last (sp view : AddressSpace) (bk : BackingStore) (before after : List (Nat × UInt8))
    (a x : Nat) (v : UInt8) {cell} (w : LinuxUserProofs.Memory.location sp a = some cell) (atX : LinuxUserProofs.Memory.location view x = some cell)
    (last : ∀ u ∈ after, LinuxUserProofs.Memory.location sp u.1 ≠ some cell) :
    LinuxUserProofs.Memory.byte view (applyWrites sp bk (before ++ (a,v) :: after)) x = v := by
  rw [applyWrites_append]
  change LinuxUserProofs.Memory.byte view (applyWrites sp (sp.writeByte _ a v) after) x = _
  rw [applyWrites_outside]
  · exact observed_write _ _ w atX
  · intro u mem place atU same
    have eq := Option.some.inj (same.symm.trans atX)
    exact last u mem (atU.trans (congrArg some eq))

end ProvableZdr.Llama2c.Pipe
