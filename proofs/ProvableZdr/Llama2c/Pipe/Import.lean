import ProvableZdr.Llama2c.Pipe.Range

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

/-- A physical iovec consumes one success or EFAULT answer per entry reached. Linux
checks its signed length immediately after copying it, before visiting the next entry. -/
def copyAnswers : List UserBuffer → List Answer → Except ReplyError (Option Errno × List Answer)
  | [], as => .ok (none,as)
  | _ :: _, [] => .error .missing
  | b :: bs, a :: as =>
    match a.succeedsOr? Errno.EFAULT with
    | none => .error .invalid
    | some false => .ok (some Errno.EFAULT,as)
    | some true => if 2^63 ≤ b.length then .ok (some Errno.EINVAL,as) else copyAnswers bs as

/-- A signed physical array consumes one successful copy answer per entry,
leaving the payload answers for the subsequent scatter. -/
theorem copyAnswers_ok_prefix (bs : List UserBuffer) (tail : List Answer)
    (signed : ∀ b ∈ bs, b.length < 2^63) :
    copyAnswers bs (List.replicate bs.length .ok ++ tail) = .ok (none,tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have small := signed b (by simp)
    simpa [List.replicate_succ,copyAnswers,Answer.succeedsOr?,Nat.not_le_of_gt small] using
      ih (fun x h => signed x (List.mem_cons_of_mem _ h))

def finishCopy {α : Type} (v : α) (as : List Answer) (ctx : Context) :
    Except Stop (α × Context) := .ok (v,{ctx with answers := as})

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- This is the byte load in copyIovecs.loop, with no appeal to a global backing
allocation invariant. The address is checked before the input answer. -/
private theorem loadEntry {k : KernelData} {sp : AddressSpace} {a : BitVec 64} {bytes : List UInt8}
    (sel : k.currentSpace? = some sp) (range : AddressSpace.isUserRange a.toNat 16 = true)
    (data : sp.readBytes k.backing a.toNat 16 = some bytes)
    (as : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    let ctx : Context := ⟨k,as,[],g,cpu⟩
    (readUserBytes a 16).run ctx = match as with
      | [] => .error (.input .missing)
      | h :: t => match h.succeedsOr? Errno.EFAULT with
        | none => .error (.input .invalid)
        | some b => finishCopy (if b then some bytes else none) t ctx := by
  have full : sp.accessiblePrefix k.backing .read a.toNat 16 = 16 := by
    by_cases h : sp.accessiblePrefix k.backing .read a.toNat 16 = 16
    · exact h
    · simp [AddressSpace.readBytes, h, guard, failure] at data
  intro ctx
  have access := checkUserAccess_run (growths := g) (cpu := cpu) k sp .read a.toNat 16 as sel full
  have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, sel]; rfl
  simp only [readUserBytes, ctx, StateT.run_bind, access, ok_bind] at *
  cases as with
  | nil => simp [StateT.run_bind, space, readSucceedsOr, readAnswer, range, data, ok_bind]; rfl
  | cons x xs =>
    cases chosen : x.succeedsOr? Errno.EFAULT with
    | none => simp [StateT.run_bind, space, readSucceedsOr, readAnswer, range, data, ok_bind, chosen]; rfl
    | some b =>
      cases b <;> simp [StateT.run_bind, space, readSucceedsOr, readAnswer, range, data, ok_bind, chosen, finishCopy]
      <;> rfl

/-- The actual iovec array, including zero arity and a possibly oversized signed length. -/
def ArrayAt (k : KernelData) (sp : AddressSpace) (addr : Nat) (raw : List UserBuffer) : Prop :=
  ∀ i (h : i < raw.length), ∃ bytes,
    sp.readBytes k.backing (addr+16*i) 16 = some bytes ∧ decodeIovec bytes = raw[i]

private theorem copyLoop (k : KernelData) (sp : AddressSpace) (vector : Nat)
    (rest done : List UserBuffer) (as : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (sel : k.currentSpace? = some sp)
    (range : AddressSpace.isUserRange vector (16*(done.length+rest.length)) = true)
    (arr : ArrayAt k sp (vector+16*done.length) rest) :
    let ctx : Context := ⟨k,as,[],g,cpu⟩
    (copyIovecs.loop vector rest.length done).run ctx = match copyAnswers rest as with
      | .error err => .error (.input err)
      | .ok (some err,tail) => finishCopy (.error err) tail ctx
      | .ok (none,tail) => finishCopy (.ok (done.reverse ++ rest)) tail ctx := by
  intro ctx
  induction rest generalizing done as with
  | nil => simp [copyIovecs.loop, copyAnswers, finishCopy, ctx]; rfl
  | cons b bs ih =>
    let address := vector+16*done.length
    have bounds : AddressSpace.isUserRange address 16 = true :=
      range_slice range (by dsimp [address]; omega) (by simp only [List.length_cons] at *; dsimp [address]; omega)
    have small : (BitVec.ofNat 64 address).toNat = address := by
      apply Nat.mod_eq_of_lt
      simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at bounds
      change address < 2^64; change address ≤ 2^47-4096 ∧ _ at bounds; omega
    obtain ⟨bytes, data, decode⟩ := arr 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at data decode
    have run := loadEntry (a := BitVec.ofNat 64 address) sel (by rw [small]; exact bounds) (by rw [small]; exact data) as g cpu
    dsimp only at run
    -- The loop first checks the entry's length word (lean-x86), inside the entry just read.
    have full : sp.accessiblePrefix k.backing .read address 16 = 16 := by
      by_cases h : sp.accessiblePrefix k.backing .read address 16 = 16
      · exact h
      · simp [AddressSpace.readBytes, h, guard, failure, address] at data
    have lengthFull : sp.accessiblePrefix k.backing .read (address + Iovec.lengthOffset) wordSize = wordSize :=
      full_slice full (by simp only [Iovec.lengthOffset]; omega) (by simp only [Iovec.lengthOffset, wordSize]; omega)
    have lengthRead : (sp.readBytes k.backing (address + Iovec.lengthOffset) wordSize).isSome = true := by
      simp [AddressSpace.readBytes, lengthFull, guard]
    have lengthAccess := checkUserAccess_run (growths := g) (cpu := cpu) k sp .read
      (address + Iovec.lengthOffset) wordSize as sel lengthFull
    have space : getAddressSpace.run (⟨k,as,[],g,cpu⟩ : Context) = .ok (sp,⟨k,as,[],g,cpu⟩) := by
      simp [getAddressSpace, StateT.run_bind, sel]; rfl
    have next (tail) := ih (b :: done) tail
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using range)
      (by
        intro i hi
        obtain ⟨bytes, mem, elem⟩ := arr (i+1) (by simpa using hi)
        refine ⟨bytes, ?_, elem⟩
        have offset : vector+16*(b :: done).length+16*i = vector+16*done.length+16*(i+1) := by simp only [List.length_cons]; omega
        rw [offset]; exact mem)
    change (copyIovecs.loop vector (bs.length+1) done).run _ = _
    simp only [copyIovecs.loop, StateT.run_bind, Iovec.size, ← show address = vector+16*done.length from rfl,
      ctx, lengthAccess, ok_bind, space, StateT.run_get, pure_bind, lengthRead, ↓reduceIte, run]
    cases as with
    | nil => rfl
    | cons x xs =>
      cases choice : x.succeedsOr? Errno.EFAULT with
      | none => simp [choice, copyAnswers]; rfl
      | some accepted =>
        cases accepted with
        | false => simp [choice, copyAnswers, finishCopy, ok_bind]; rfl
        | true =>
          by_cases over : 2^63 ≤ b.length
          · simp [choice, copyAnswers, finishCopy, ok_bind, decode, over]; rfl
          · simp only [choice, ite_true, copyAnswers, over, ite_false, finishCopy, ok_bind, decode]
            cases scan : copyAnswers bs xs with
            | error err => simpa [ctx, scan] using next xs
            | ok pair => obtain ⟨err, tail⟩ := pair; cases err <;> simpa [ctx, List.append_assoc, scan, finishCopy] using next xs

/-- The import at both musl vector entry points, over every answer and both CPU profiles.
A failed array copy or signed-length check precedes data transfer. -/
theorem import_mapped (k : KernelData) (sp : AddressSpace) (vector : BitVec 64)
    (raw : List UserBuffer) (as : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (sel : k.currentSpace? = some sp) (fast : raw.length ≤ fastIovCount)
    (range : raw ≠ [] → AddressSpace.isUserRange vector.toNat (16*raw.length) = true)
    (arr : ArrayAt k sp vector.toNat raw) :
    let ctx : Context := ⟨k,as,[],g,cpu⟩
    (importUserIovecs vector raw.length).run ctx = match copyAnswers raw as with
      | .error err => .error (.input err)
      | .ok (some err,tail) => finishCopy (.failed err) tail ctx
      | .ok (none,tail) => finishCopy (match importIovecs raw with
          | .error err => .failed err
          | .ok io => if io.request = 0 then .empty else .imported io) tail ctx := by
  intro ctx
  by_cases empty : raw = []
  · subst raw; rfl
  have pos := List.length_pos_iff.mpr empty
  have small : ¬maxIovCount < raw.length := Nat.not_lt_of_ge (Nat.le_trans fast (by decide))
  have bounds := range empty
  have loop := copyLoop k sp vector.toNat raw [] as g cpu sel (by simpa using bounds) (by simpa using arr)
  simp only [importUserIovecs, small, Nat.ne_of_gt pos, ite_false, IovecAllocationChoice.read,
    Nat.not_lt_of_ge fast, dite_false, StateT.run_bind, pure_bind, copyIovecs, Iovec.size, bounds,
    ite_true, ctx]
  dsimp only at loop
  rw [loop]
  cases scan : copyAnswers raw as with
  | error err => rfl
  | ok pair =>
    obtain ⟨err, tail⟩ := pair
    cases err with
    | some e => rfl
    | none =>
      simp only [finishCopy, List.reverse_nil, List.nil_append, ok_bind]
      cases importIovecs raw <;> rfl

theorem copyAnswers_reject {bs as err} (h : copyAnswers bs as = .error err) :
    err = .missing ∨ err = .invalid := by
  induction bs generalizing as with
  | nil => cases h
  | cons b bs ih =>
    cases as with
    | nil => cases h; exact .inl rfl
    | cons x xs =>
      simp only [copyAnswers] at h
      split at h
      · cases h; exact .inr rfl
      · cases h
      · split at h
        · cases h
        · exact ih h

theorem copyAnswers_errno {bs as e tail} (h : copyAnswers bs as = .ok (some e,tail)) :
    e = Errno.EFAULT ∨ e = Errno.EINVAL := by
  induction bs generalizing as with
  | nil => cases h
  | cons b bs ih =>
    cases as with
    | nil => cases h
    | cons x xs =>
      simp only [copyAnswers] at h
      split at h
      · cases h
      · cases h; exact .inl rfl
      · split at h
        · cases h; exact .inr rfl
        · exact ih h

end ProvableZdr.Llama2c.Pipe
