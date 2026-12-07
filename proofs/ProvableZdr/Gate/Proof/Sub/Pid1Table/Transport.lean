import ProvableZdr.Gate.Census.Prov.Facts

/-! # What a PID-1 table fact reads

A `Case` reads three things: the register context it is stated at, the outstanding call stack of
the history (for `.argument` bases), and 8-byte words of PID 1's own memory at the slots of its
`.spill` locations and `.loaded` origins. `caseSlots` lists those slots. `Case.Holds.transport`
moves a case to another history and state with the same call stack and the same words at those
slots, for the same context. Nothing else is read: a store bound reads only the context's
general registers through `ctx.install`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

namespace Sub.Pid1Table

/-- The memory slot a range origin loads, if any. -/
def originSlots : Origin → List Slot
  | .base _ => []
  | .loaded slot => [slot]

/-- The memory slot a location reads, if any. -/
def locationSlots : Location → List Slot
  | .reg _ => []
  | .spill slot => [slot]

/-- The slots one value fact reads. -/
def valueSlots (f : ValueFact) : List Slot :=
  locationSlots f.destination ++ f.alternatives.flatMap fun r => originSlots r.origin

/-- Every slot whose 8-byte word the case's facts read from PID 1's memory. -/
def caseSlots (c : Case) : List Slot :=
  c.values.flatMap valueSlots ++ c.buffers.flatMap fun p => locationSlots p.2.pointer

theorem base_transport {h h' : List Edge} (stack : callStack h' = callStack h) {b : Base} {v : Nat}
    (old : b.Denotes h v) : b.Denotes h' v := by
  cases b with
  | constant address => exact old
  | phase => exact old
  | argument depth callPC reg =>
    obtain ⟨f, hit, ip, value⟩ := old
    exact ⟨f, stack ▸ hit, ip, value⟩

theorem slot_transport {h h' : List Edge} (stack : callStack h' = callStack h) {slot : Slot}
    {a : Nat} (old : slot.At h a) : slot.At h' a := by
  obtain ⟨b, base, offset⟩ := old
  exact ⟨b, base_transport stack base, offset⟩

/-- A store bound reads only the context's general registers. -/
theorem mayWrite_install (wk : WriteCensus.WriteKind) (ctx : ThreadContext) (s s' : KernelState)
    (a : Nat) : wk.MayWrite (ctx.install s') a ↔ wk.MayWrite (ctx.install s) a := by
  cases wk <;> exact Iff.rfl

theorem covers_transport {h h' : List Edge} (stack : callStack h' = callStack h)
    {obj : ObjectBound} {wk : WriteCensus.WriteKind} {s s' : KernelState} {ctx : ThreadContext}
    (old : obj.Covers wk h s ctx) : obj.Covers wk h' s' ctx := by
  obtain ⟨a, start, fits, inside⟩ := old
  exact ⟨a, slot_transport stack start, fits,
    fun byte write => inside byte ((mayWrite_install wk ctx s s' byte).mp write)⟩

/-- The words at the listed slots survive from `(h, s)` to `s'`. -/
def WordsKept («slots» : List Slot) (h : List Edge) (s s' : KernelState) : Prop :=
  ∀ slot ∈ «slots», ∀ a v, slot.At h a → WordAt s a v → WordAt s' a v

theorem WordsKept.mono {«slots» more : List Slot} {h s s'} (kept : WordsKept more h s s')
    (sub : ∀ slot ∈ «slots», slot ∈ more) : WordsKept «slots» h s s' :=
  fun slot mem => kept slot (sub slot mem)

theorem wordsKept_nil (h : List Edge) (s s' : KernelState) : WordsKept [] h s s' :=
  fun _ mem => (List.not_mem_nil mem).elim

theorem location_transport {h h' : List Edge} (stack : callStack h' = callStack h)
    {loc : Location} {s s' : KernelState} {ctx : ThreadContext} {v : Nat}
    (words : WordsKept (locationSlots loc) h s s') (old : loc.HasValue h s ctx v) :
    loc.HasValue h' s' ctx v := by
  cases loc with
  | reg r => exact old
  | spill slot =>
    obtain ⟨a, at_, word⟩ := old
    exact ⟨a, slot_transport stack at_, words slot List.mem_cons_self a v at_ word⟩

theorem origin_transport {h h' : List Edge} (stack : callStack h' = callStack h)
    {origin : Origin} {s s' : KernelState} {v : Nat}
    (words : WordsKept (originSlots origin) h s s') (old : origin.Denotes h s v) :
    origin.Denotes h' s' v := by
  cases origin with
  | base b => exact base_transport stack old
  | loaded slot =>
    obtain ⟨a, at_, word⟩ := old
    exact ⟨a, slot_transport stack at_, words slot List.mem_cons_self a v at_ word⟩

theorem value_transport {h h' : List Edge} (stack : callStack h' = callStack h)
    {f : ValueFact} {s s' : KernelState} {ctx : ThreadContext}
    (words : WordsKept (valueSlots f) h s s') (old : f.Holds h s ctx) : f.Holds h' s' ctx := by
  obtain ⟨v, dest, r, alt, b, origin, lo, hi⟩ := old
  refine ⟨v, location_transport stack (words.mono fun _ mem => List.mem_append_left _ mem) dest,
    r, alt, b, origin_transport stack (words.mono fun slot mem => ?_) origin, lo, hi⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, alt, mem⟩)

theorem buffer_transport {h h' : List Edge} (stack : callStack h' = callStack h)
    {b : Buffer} {s s' : KernelState} {ctx : ThreadContext}
    (words : WordsKept (locationSlots b.pointer) h s s') (old : b.Holds h s ctx) :
    b.Holds h' s' ctx := by
  obtain ⟨obj, ptr, start, pointer, rest⟩ := old
  exact ⟨obj, ptr, slot_transport stack start, location_transport stack words pointer, rest⟩

/-- A case moves to any history and state with the same outstanding call stack and the same
words at its slots, for the same register context. -/
theorem Case.Holds.transport {c : Case} {h h' : List Edge} {s s' : KernelState}
    {ctx : ThreadContext} (stack : callStack h' = callStack h)
    (words : WordsKept (caseSlots c) h s s') (old : c.Holds h s ctx) : c.Holds h' s' ctx := by
  obtain ⟨values, stores, buffers⟩ := old
  refine ⟨fun f mem => ?_, fun p mem => covers_transport stack (stores p mem), fun p mem => ?_⟩
  · refine value_transport stack (words.mono fun slot hit => ?_) (values f mem)
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, mem, hit⟩)
  · refine buffer_transport stack (words.mono fun slot hit => ?_) (buffers p mem)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, mem, hit⟩)

/-- The same for a table row. -/
theorem HoldsAt.transport {table : Table} {h h' : List Edge} {s s' : KernelState}
    {ctx : ThreadContext} (stack : callStack h' = callStack h)
    (words : ∀ cases, table ctx.RIP.toNat = some cases → ∀ c ∈ cases,
      WordsKept (caseSlots c) h s s')
    (old : HoldsAt table h s ctx) : HoldsAt table h' s' ctx := by
  obtain ⟨cases, row, c, mem, holds⟩ := old
  exact ⟨cases, row, c, mem, Case.Holds.transport stack (words cases row c mem) holds⟩

end Sub.Pid1Table
end ProvableZdr.Gate.Proof
