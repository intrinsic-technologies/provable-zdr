import ProvableZdr.Gate.Census.Prov.FixedTable
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Transport

/-! # The rows of the PID-1 gate table

Three facts about `gateTable` itself, the only table-specific inputs of the step theorems in
`Step.lean`.
* `gateTable_slots`: the only memory a row reads is a fixed 8-byte word inside PID 1's private
  BSS (`BssSlot`) or the return slot of an outstanding call (`ReturnSlot`). The base rows
  (`casesAt_slots`) read only BSS words of the phase frame: the session spill word at
  `phaseSP + 0x5e0` (`sessionWord_slot`) and the reply-buffer spill word at `phaseSP + 0x1c8`
  (`sealWord_slot`); every other value fact is an exact register value, and no row has a
  buffer fact. The pointer-store columns (`pointerCases`) add `returnGuard 0`, whose slot is the
  caller's pre-call `RSP - 8`: the return slot of the innermost live frame.
* `issueRow_slots`: the row of a measured `SYSCALL` site is a wrapper row and reads no memory,
  so a saved call keeps its row whatever the kernel writes while the call is pending or blocked.
* `returnPoint_table`: the return point `pc + 2` of every measured `SYSCALL` site is a reached
  row that asks nothing of its source (`needsSource = false`), so it holds for the completed
  context whatever the kernel returned or copied out.

`gateTable_slots`, `issueRow_slots`, and `casesAt_slots` use `first` alternatives to dispatch
over the pointer-store columns and reply-buffer rows (`sealValues`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

namespace Sub.Pid1Table

/-- A slot that denotes, in every history, one 8-byte word inside PID 1's private BSS. -/
def BssSlot (slot : Slot) : Prop :=
  ∀ (h : List Edge) (a : Nat), slot.At h a → 0x408000 ≤ a ∧ a + 8 ≤ 0x554728

/-- A slot that denotes, in every history, the return slot of an outstanding call. -/
def ReturnSlot (slot : Slot) : Prop :=
  ∀ (h : List Edge) (a : Nat), slot.At h a → ∃ f ∈ callStack h, f.slot.toNat = a

/-- A caller's pre-call `RSP` minus 8 is the return slot of that call. -/
theorem returnSlot_argument (depth site : Nat) : ReturnSlot ⟨.argument depth site .rsp, -8⟩ := by
  rintro h a ⟨b, ⟨f, hit, _, rfl⟩, offset⟩
  refine ⟨f, List.mem_of_getElem? hit, ?_⟩
  have eq : (f.edge.before.regValue .rsp - 8).toNat =
      ((f.edge.before.regValue .rsp).toNat + (2 ^ 64 - 8)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, Nat.add_comm]
    rfl
  have lt := (f.edge.before.regValue .rsp).isLt
  change (f.edge.before.regValue .rsp - 8).toNat = a
  change (a : Int) = ((f.edge.before.regValue .rsp).toNat : Int) + -8 at offset
  rw [eq]
  omega

/-- A case with only slot-free value facts reads no memory. -/
theorem values_slots {values : List ValueFact} (free : ∀ f ∈ values, valueSlots f = []) :
    caseSlots {values} = [] := by
  simp only [caseSlots, List.flatMap_nil, List.append_nil]
  exact List.flatMap_eq_nil_iff.mpr free

theorem fixedCase_fields (pc : Nat) : (fixedCase pc).values = [] ∧ (fixedCase pc).buffers = [] := by
  cases row : fixedRows.find? (fun p => p.1 == pc) with
  | none => simp [fixedCase, row]
  | some p =>
    obtain ⟨ip, a, width⟩ := p
    cases objAt : fixedObjects.find? (fun o => o.fits a width) with
    | none => simp [fixedCase, row, objAt]
    | some obj => simp [fixedCase, row, objAt]

theorem fixedCase_slots (pc : Nat) : caseSlots (fixedCase pc) = [] := by
  simp only [caseSlots, (fixedCase_fields pc).1, (fixedCase_fields pc).2, List.flatMap_nil,
    List.append_nil]

/-- A region row reads what its value facts read: the fixed-store part has no buffer. -/
theorem regionCase_slots (pc : Nat) (values : List ValueFact) :
    caseSlots (regionCase pc values) = values.flatMap valueSlots := by
  change values.flatMap valueSlots ++ (fixedCase pc).buffers.flatMap _ = _
  rw [(fixedCase_fields pc).2]
  simp

/-- A slot of the phase frame whose eight bytes lie inside PID 1's BSS. The frame base is
`Control.phaseSP = 0x4479d0`. -/
theorem bssSlot_phase {offset : Int} (lo : 0x408000 ≤ 0x4479d0 + offset)
    (hi : 0x4479d0 + offset + 8 ≤ 0x554728) : BssSlot ⟨.phase, offset⟩ := by
  rintro h a ⟨b, base, sum⟩
  change b = Control.phaseSP at base
  subst base
  change (a : Int) = ((0x4479d0 : Nat) : Int) + offset at sum
  omega

/-- The session-record spill word at `phaseSP + 0x5e0` (address `0x447fb0`) lies inside PID 1's
BSS. -/
theorem sessionWord_slot : BssSlot ⟨.phase, 0x5e0⟩ := bssSlot_phase (by omega) (by omega)

/-- The reply-buffer spill word at `phaseSP + 0x1c8` (address `0x447b98`) lies inside PID 1's
BSS. It is written by `mov [rsp+0x1c8], r15` at `0x4038a3` and reloaded at `0x405d70`. -/
theorem sealWord_slot : BssSlot ⟨.phase, 0x1c8⟩ := bssSlot_phase (by omega) (by omega)

/-- Value facts that read only words inside PID 1's BSS. -/
def BssValues (values : List ValueFact) : Prop :=
  ∀ f ∈ values, ∀ slot ∈ valueSlots f, BssSlot slot

theorem BssValues.nil : BssValues [] := fun _ hit => (List.not_mem_nil hit).elim

theorem BssValues.cons {f : ValueFact} {rest : List ValueFact}
    (head : ∀ slot ∈ valueSlots f, BssSlot slot) (tail : BssValues rest) :
    BssValues (f :: rest) := by
  intro g hit
  rcases List.mem_cons.mp hit with rfl | later
  · exact head
  · exact tail g later

theorem BssValues.append {xs ys : List ValueFact} (left : BssValues xs) (right : BssValues ys) :
    BssValues (xs ++ ys) := fun f hit =>
  (List.mem_append.mp hit).elim (left f) (right f)

theorem BssValues.ite {c : Prop} {inst : Decidable c} {xs ys : List ValueFact}
    (yes : BssValues xs) (no : BssValues ys) : BssValues (@ite _ c inst xs ys) := by
  split
  · exact yes
  · exact no

/-- Facts that read no memory, such as exact register values. -/
theorem BssValues.none {values : List ValueFact} (free : values.flatMap valueSlots = []) :
    BssValues values := fun f hit _ inside =>
  (List.not_mem_nil (free ▸ List.mem_flatMap.mpr ⟨f, hit, inside⟩)).elim

/-- An exact word at a BSS slot reads only that slot. -/
theorem exactWord_bss {slot : Slot} (word : Nat) (bss : BssSlot slot) :
    ∀ x ∈ valueSlots (exactWord slot word), BssSlot x := by
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  exact bss

/-- A case whose value facts read only BSS words and which has no buffer fact. -/
theorem bssCase {c : Case} (values : BssValues c.values) (buffers : c.buffers = []) :
    ∀ slot ∈ caseSlots c, BssSlot slot := by
  intro slot hit
  unfold caseSlots at hit
  rw [buffers, List.flatMap_nil, List.append_nil] at hit
  obtain ⟨f, member, inside⟩ := List.mem_flatMap.mp hit
  exact values f member slot inside

/-- A region row whose value facts read only BSS words reads only BSS words. -/
theorem regionCase_bss (pc : Nat) {values : List ValueFact} (inside : BssValues values) :
    ∀ slot ∈ caseSlots (regionCase pc values), BssSlot slot :=
  bssCase (c := regionCase pc values) inside (fixedCase_fields pc).2

/-- The session spill word lies inside PID 1's BSS. -/
theorem sessionWord_slots : ∀ slot ∈ valueSlots sessionWord, BssSlot slot :=
  exactWord_bss _ sessionWord_slot

/-- The reply-buffer spill fact reads only its BSS word, whatever value it records. -/
theorem sealWord_slots (word : Nat) :
    ∀ slot ∈ valueSlots (exactWord ⟨.phase, 0x1c8⟩ word), BssSlot slot :=
  exactWord_bss word sealWord_slot

theorem wrapperCases_slots (w : WrapperState) : ∀ c ∈ wrapperCases w, caseSlots c = [] := by
  intro c mem
  unfold wrapperCases at mem
  split at mem
  · cases mem
  · obtain rfl := List.mem_singleton.mp mem
    apply values_slots
    intro f hit
    obtain ⟨r, _, observed⟩ := List.mem_filterMap.mp hit
    split at observed
    · cases observed
      rfl
    · cases observed

theorem casesAt_slots (pc : Nat) : ∀ c ∈ casesAt pc, ∀ slot ∈ caseSlots c, BssSlot slot := by
  intro c mem
  have free : caseSlots c = [] → ∀ slot ∈ caseSlots c, BssSlot slot :=
    fun none slot hit => (List.not_mem_nil (none ▸ hit)).elim
  unfold casesAt at mem
  repeat' split at mem
  all_goals
    first
    | exact free (wrapperCases_slots _ c mem)
    | (obtain rfl := List.mem_singleton.mp mem
       first
       | exact free rfl
       | exact free (fixedCase_slots pc)
       | exact free (values_slots fun f hit => by
           obtain ⟨p, _, rfl⟩ := List.mem_map.mp hit
           rfl)
       | exact free ((regionCase_slots pc _).trans rfl)
       | exact regionCase_bss pc (BssValues.cons sessionWord_slots BssValues.nil)
       | (have reply : BssValues (sealValues pc) :=
            BssValues.append (BssValues.ite (BssValues.none rfl) BssValues.nil)
              (BssValues.ite (BssValues.cons (sealWord_slots _) BssValues.nil) BssValues.nil)
          first
          | exact regionCase_bss pc
              (BssValues.append (BssValues.cons sessionWord_slots BssValues.nil) reply)
          | exact regionCase_bss pc (BssValues.append (BssValues.none rfl) reply)
          | exact bssCase (c := sessionCaseAt pc) (BssValues.append (BssValues.none rfl) reply)
              rfl))

/-- The only memory a gate-table row reads is a fixed word inside PID 1's BSS or the return slot
of an outstanding call. -/
theorem gateTable_slots {pc : Nat} {cases : List Case} (row : gateTable pc = some cases) :
    ∀ c ∈ cases, ∀ slot ∈ caseSlots c, BssSlot slot ∨ ReturnSlot slot := by
  unfold gateTable at row
  split at row
  · cases row
    first
    | exact fun c mem slot hit => .inl (casesAt_slots pc c mem slot hit)
    | (intro c mem slot hit
       unfold pointerCases at mem
       split at mem
       · exact .inl (casesAt_slots pc c mem slot hit)
       · obtain ⟨base, member, more⟩ := List.mem_flatMap.mp mem
         obtain ⟨alt, _, rfl⟩ := List.mem_map.mp more
         have parts : slot ∈ caseSlots base ∨
             slot ∈ (alt.caller.toList.map (returnGuard 0)).flatMap valueSlots := by
           simp only [caseSlots, Case.join, PointerAlternative.Case, List.flatMap_append,
             List.mem_append, List.append_nil] at hit ⊢
           rcases hit with (inBase | inGuard) | inBuffers
           · exact .inl (.inl inBase)
           · exact .inr inGuard
           · exact .inl (.inr inBuffers)
         rcases parts with inBase | inGuard
         · exact .inl (casesAt_slots pc base member slot inBase)
         · obtain ⟨f, listed, inside⟩ := List.mem_flatMap.mp inGuard
           obtain ⟨call, _, rfl⟩ := List.mem_map.mp listed
           obtain rfl : slot = ⟨.argument 0 call.1 .rsp, -8⟩ := List.mem_singleton.mp inside
           exact .inr (returnSlot_argument 0 call.1))
  · cases row

private def wrapperRow (pc : Nat) : Bool :=
  decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458) && (wrapperState pc).isSome

set_option maxRecDepth 8192 in
private theorem issueRows : (Coverage.syscallRows.map Prod.fst).all wrapperRow = true := by
  decide +kernel

/-- The row of a measured `SYSCALL` site is a wrapper row: it reads no memory. -/
theorem issueRow_slots {pc : BitVec 64} (site : pc ∈ syscallPCs) {cases : List Case}
    (row : gateTable pc.toNat = some cases) : ∀ c ∈ cases, caseSlots c = [] := by
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst := by
    rw [Coverage.syscallRows_pcs]
    exact List.mem_map.mpr ⟨pc, site, rfl⟩
  have wrapper := List.all_eq_true.mp issueRows _ mem
  simp only [wrapperRow, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at wrapper
  obtain ⟨⟨first, last⟩, w, found⟩ := wrapper
  unfold gateTable at row
  split at row
  · cases row
    intro c hit
    first
    | (simp only [casesAt, first, last, or_self, ite_false, found] at hit
       exact wrapperCases_slots w c hit)
    | (simp only [pointerCases, noPointerAtIssue site, casesAt, first, last, or_self, ite_false,
         found] at hit
       exact wrapperCases_slots w c hit)
  · cases row

set_option maxRecDepth 8192 in
/-- The return point of every measured `SYSCALL` site is a reached row with no source demand. -/
private theorem returnRows : (Coverage.syscallRows.map Prod.fst).all (fun n =>
    ReleasePC.reached (n + 2) && !needsSource (n + 2)) = true := by
  decide +kernel

/-- The table row at a measured syscall's return point holds for every context there. -/
theorem returnPoint_table {pc : BitVec 64} (site : pc ∈ syscallPCs) {ctx : ThreadContext}
    (rip : ctx.RIP = BitVec.add pc 2) (h : List Edge) (s : KernelState) :
    HoldsAt gateTable h s ctx := by
  have mem : pc.toNat ∈ Coverage.syscallRows.map Prod.fst := by
    rw [Coverage.syscallRows_pcs]
    exact List.mem_map.mpr ⟨pc, site, rfl⟩
  have row := List.all_eq_true.mp returnRows _ mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at row
  have at_ : ctx.RIP.toNat = pc.toNat + 2 := by
    rw [rip]
    exact (Sub.Pid1Stack.retPoint_row site).1
  exact landing (at_ ▸ row.1) (at_ ▸ row.2)

end Sub.Pid1Table
end ProvableZdr.Gate.Proof
