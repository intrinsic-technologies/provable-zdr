import Crypto.Compat.Lift.Rules

/-!
# The machine implements a lifted program

A lifted program (`Lift/IR.lean`) is implemented by the machine at any return boundary outside its
code (`Lifted.simulation`): a simulation of its level by the machine returning either way
(`machineAnyReturn`), through the relations `Rel` and `RetRel`; and keeping what no
instruction's effect writes (`fixedPart`: the segment registers, FS among them, the control
registers, …) as in a given state, through `FixedRel` and `FixedRetRel`
(`Lifted.simulationFixed`), so that a routine's run keeps it from its first state. It needs no input but the blocks:

- `LiftedBlock code P label`: `Program.BlockSimulation` of the block through `FixedRel` and
  `FixedRetRel` of any state, wrapped with the label's address: code is placed at the label's address, and for every boundary outside the code whose
  return address is off every label's address, the block's simulation obligation, whatever the
  stack: a jump or a call is matched by an advance to a
  state related to the next location (a call's frame is one the lifted IR pushes); a return into a
  frame by an advance to the frame's continuation, which its guard puts at the address the `ret`
  popped; a return with no frame left by the runner's return or an advance off the boundary, with
  `RetRel`. A stuck block asks nothing.
- `Rest.liftedBlock`: a block lifted in lockstep (`Rest` of the whole block from its label's
  address, with the label's live registers as its register map) is a `LiftedBlock`: each
  instruction's effect keeps `fixedPart` (`AgreesExcept.rest`), so a block's run does
  (`Finish.fixed`).
- `legacyCodeRange_sub_section`, `legacyCodeRange_sub_section_append`: a block's code inside the program's
  code sections (`Prelude.ImageSections`, as lean-x86's extraction writes a program's image), a
  part of its bytes at a time, each compared in the kernel with the section's as `chunkedRead`
  gives them, at the cost of its length and of one or two chunk lookups, which grow with the
  chunk's index, then the rest of the block's; `sectionCode_sub`: pieces of a section, read by
  `chunkedRead` (`sectionCode`, a function's code), inside them, with nothing to compare.

A routine's simulation by the machine at its boundary follows with `Simulation.toMachine` when the
output relation puts the machine at the boundary, and a callee's by the machine's segments with
`Simulation.toSegment` (`CFG/Machine.lean`). Its first state: `Lifted.locationOf l s`, the
location of label `l` at a machine state `s` (every register its value in `s`), related to `s` with
no frame by `Rel.locationOf`.
-/

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-- `Rel`, with what no instruction's effect writes (`fixedPart`: the segment registers, the
control registers, …) as in the machine state `s₀`: a lifted program's run keeps it from its first
state. -/
structure FixedRel [Bindings] (code : CodeMap) (P : Lifted) (s₀ : RamState) (st : P.State)
    (s : RamState) : Prop where
  rel : Rel code P st s
  fixed : fixedPart s = fixedPart s₀

/-- `RetRel`, with what no instruction's effect writes as in the machine state `s₀`
(`FixedRel`). -/
structure FixedRetRel [Bindings] (code : CodeMap) (P : Lifted) (s₀ : RamState)
    (o : Output Value Ram legacyRegCount) (t : RamState) : Prop where
  rel : RetRel code P o t
  fixed : fixedPart t = fixedPart s₀

/-- Block `label` of a lifted program is placed in the code and implemented by the machine at any
boundary whose return address is outside the code and off every label's address: its
`Program.BlockSimulation` through `FixedRel` and `FixedRetRel` of any `s₀`, with the label's address
(`addr`). A structure, so that unification never unfolds it into the block's evaluation. -/
structure LiftedBlock [Bindings] (code : CodeMap) (P : Lifted) (label : P.Label) : Prop where
  addr : CodeAt code (P.address label)
  sim : ∀ boundary : ReturnBoundary, ReturnOutside boundary code →
    (∀ l, P.address l ≠ boundary.rip) → ∀ s₀ : RamState,
      Program.BlockSimulation (machineAnyReturn boundary) P.program (dialect code)
        (FixedRel code P s₀) (FixedRetRel code P s₀) label

/-- The machine implements a lifted program at any boundary whose return address is outside the
code, from its blocks, keeping what no instruction's effect writes as in `s₀` (its first state, for
a routine's run). -/
theorem Lifted.simulationFixed [Bindings] {code : CodeMap} {P : Lifted}
    (blocks : ∀ l, LiftedBlock code P l) {boundary : ReturnBoundary}
    (hout : ReturnOutside boundary code) (s₀ : RamState) :
    Simulation (machineAnyReturn boundary) (P.program.sem (dialect code)) (FixedRel code P s₀)
      (FixedRetRel code P s₀) :=
  Simulation.of_blocks fun l => (blocks l).sim boundary hout (fun l' =>
    ReturnOutside.ne hout (blocks l').addr) s₀

/-- The machine implements a lifted program at any boundary whose return address is outside the
code, from its blocks (`Lifted.simulationFixed` from the related machine state). -/
theorem Lifted.simulation [Bindings] {code : CodeMap} {P : Lifted}
    (blocks : ∀ l, LiftedBlock code P l) {boundary : ReturnBoundary}
    (hout : ReturnOutside boundary code) :
    Simulation (machineAnyReturn boundary) (P.program.sem (dialect code)) (Rel code P)
      (RetRel code P) where
  step := fun {_ _ a} h hs =>
    let ⟨b, hab, hb⟩ := (Lifted.simulationFixed blocks hout a).step ⟨h, rfl⟩ hs
    ⟨b, hab, hb.rel⟩
  ret := fun {_ _ a} h hr =>
    let ⟨o', he, hp⟩ := (Lifted.simulationFixed blocks hout a).ret ⟨h, rfl⟩ hr
    ⟨o', he, hp.rel⟩

/-- `len` bytes of the section `s` from byte `off` on, at most a chunk's size, `bytes`, placed at
`p`: code of a program whose sections `sections` hold `s` (the generated module decides `h` in the kernel,
at the cost of the bytes' length and of looking up the one or two chunks they span). -/
theorem legacyCodeRange_sub_section {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (off len : Nat) {bytes : List UInt8} {p : BitVec 64}
    (h : chunkedRead s.bytes off len = bytes) (hc : len ≤ s.bytes.chunkSize)
    (hle : off + len ≤ s.bytes.size) (hp : s.address + BitVec.ofNat 64 off = p) :
    ∀ x ∈ codeRange p bytes, x ∈ sections.toCodeMap := by
  subst h hp
  rw [← chunked_toListFrom_eq_read _ hc hle, ← chunked_toList_slice _ _ _ hle]
  exact fun x hx => List.mem_flatMap.2 ⟨s, hs, codeRange_slice_subset _ _ off len x hx⟩

/-- `legacyCodeRange_sub_section` for `bytes` followed by code `rest`, placed right after them: so that a
long block's bytes are compared with the section's a part at a time (the kernel's comparison
recurses once per byte). -/
theorem legacyCodeRange_sub_section_append {sections : Prelude.ImageSections} {s : Prelude.ImageSection}
    (hs : s ∈ sections) (off len : Nat) {bytes rest : List UInt8} {p q : BitVec 64}
    (h : chunkedRead s.bytes off len = bytes) (hc : len ≤ s.bytes.chunkSize)
    (hle : off + len ≤ s.bytes.size) (hp : s.address + BitVec.ofNat 64 off = p)
    (hq : p + BitVec.ofNat 64 len = q) (hrest : ∀ x ∈ codeRange q rest, x ∈ sections.toCodeMap) :
    ∀ x ∈ codeRange p (bytes ++ rest), x ∈ sections.toCodeMap := by
  have hlen : bytes.length = len := by
    rw [← h, ← chunked_toListFrom_eq_read _ hc hle, chunked_toListFrom_length]
  intro x hx
  rw [codeRange_append, hlen, hq] at hx
  exact (List.mem_append.1 hx).elim (legacyCodeRange_sub_section hs off len h hc hle hp x) (hrest x)

/-- The location of label `l` at machine state `s`: every register its value in `s`, the store
its memory. -/
def Lifted.locationOf (P : Lifted) (l : P.Label) (s : RamState) : P.Location :=
  ⟨l, Vector.ofFn fun i => (Reg.ofIndex i).read s, s.external⟩

section

variable [Bindings] {code : CodeMap} {P : Lifted}

/-- A machine state at a label's address, ready with the code in memory, is the label's location
there, with no frame. -/
theorem Rel.locationOf {l : P.Label} {s : RamState} (h : EntryReady code s)
    (hrip : s.RIP = P.address l) : Rel code P ⟨P.locationOf l s, []⟩ s :=
  ⟨hrip, fun _ _ _ => Vector.getElem_ofFn _, rfl, nofun, h.ready, h.sse, h.code⟩

/-- A block lifted in lockstep: `Rest` of the whole block, from its label's address with the
label's live registers as the register map and its code `bytes` there, not empty, inside the
program's code. -/
theorem Rest.liftedBlock {label : P.Label} {k : Nat} {bytes : List UInt8}
    (rest : Rest code P (codeRange (P.address label) bytes) (entryMap53 (P.live label)) k
      (P.address label) bytes (P.program.blocks label))
    (hne : bytes ≠ []) (inCode : ∀ x ∈ codeRange (P.address label) bytes, x ∈ code) :
    LiftedBlock code P label := by
  refine ⟨(codeAt_codeRange (List.length_pos_iff.mpr hne)).mono inCode,
    fun boundary hout hoff s₀ arguments store stack s rel => ?_⟩
  obtain ⟨⟨hrip, hregs, hstore, hframes, hready, hsse, hcode⟩, hfixed⟩ := rel
  have hout' : ReturnOutside boundary (codeRange (P.address label) bytes) :=
    ReturnOutside.mono hout inCode
  have start : Start code (codeRange (P.address label) bytes) (entryMap53 (P.live label))
      (P.address label) bytes arguments store s := by
    refine ⟨hrip, ?_, hstore, hready, hsse, hcode, fun _ h => h, inCode⟩
    intro i j hj
    obtain ⟨rfl, hi, hlive⟩ := mem_entryMap53 hj
    exact ⟨hi, hregs j hi hlive⟩
  change (((P.program.blocks label).eval (dialect code) arguments store).next (dialect code)
    stack).MatchedBy _ _ _ s
  cases htr : (P.program.blocks label).eval (dialect code) arguments store with
  | stuck => trivial
  | jump next =>
    obtain ⟨u, fin⟩ := rest.run arguments store s start (by rw [htr]; nofun)
    rw [htr] at fin
    obtain ⟨hrip', hargs', hstore'⟩ := fin.reached
    obtain ⟨m, hrun, -⟩ := fin.run
    exact ⟨u, .single ⟨m, hrun.advances_to_label hout' (hrip' ▸ hoff _)⟩,
      ⟨⟨hrip', hargs', hstore', hframes, fin.ready, fin.sse, fin.codeIn⟩, fin.fixed.trans hfixed⟩⟩
  | call next fr =>
    obtain ⟨u, fin⟩ := rest.run arguments store s start (by rw [htr]; nofun)
    rw [htr] at fin
    obtain ⟨hrip', hargs', hstore', hfr⟩ := fin.reached
    obtain ⟨m, hrun, -⟩ := fin.run
    refine ⟨u, .single ⟨m, hrun.advances_to_label hout' (hrip' ▸ hoff _)⟩,
      ⟨⟨hrip', hargs', hstore', ?_, fin.ready, fin.sse, fin.codeIn⟩, fin.fixed.trans hfixed⟩⟩
    intro fr' hfr'
    rcases List.mem_cons.mp hfr' with rfl | hfr'
    · exact hfr
    · exact hframes fr' hfr'
  | returned o =>
    obtain ⟨u, fin⟩ := rest.run arguments store s start (by rw [htr]; nofun)
    rw [htr] at fin
    obtain ⟨htag, hvals, hstore'⟩ := fin.reached
    obtain ⟨m, hrun, -⟩ := fin.run
    cases stack with
    | nil =>
      refine ⟨u, .ret ⟨m, ?_⟩, ⟨⟨htag, hvals, hstore', fin.ready, fin.sse, fin.codeIn⟩,
        fin.fixed.trans hfixed⟩⟩
      by_cases hat : AtBoundary boundary u
      · have hm : m ≠ 0 := by
          rintro rfl
          rw [← hrun.eq_of_zero] at hat
          exact hoff label (hrip.symm.trans hat.1)
        exact .inr (hrun.returns hout' hm hat)
      · refine .inl ⟨hrun.advances hout' fun _ => ?_, hat⟩
        by_cases h : u.RIP = boundary.rip
        · exact .inr fun h' => hat ⟨h, h'⟩
        · exact .inl h
    | cons fr rest' =>
      simp only [Transfer.next]
      split
      · rename_i hacc
        obtain ⟨hsize, hguard, hret⟩ := hframes fr List.mem_cons_self
        have hrip' : u.RIP = P.address fr.target := by
          simp only [StackFrame.Accepts, hguard, htag, dialect, decide_eq_true_eq] at hacc
          exact (eq_of_heq (Value.mk.inj hacc).2).symm
        refine ⟨u, .single ⟨m, hrun.advances_to_label hout' (hrip' ▸ hoff _)⟩,
          ⟨⟨hrip', ?_, hstore', fun fr' hfr' => hframes fr' (List.mem_cons_of_mem _ hfr'),
            fin.ready, fin.sse, fin.codeIn⟩, fin.fixed.trans hfixed⟩⟩
        intro i hi hlive
        show ((o.values ++ fr.kept).cast fr.arity)[i] = _
        rw [Vector.getElem_cast, Vector.getElem_append_left hi]
        exact hvals i hi (hret i hi hlive)
      · trivial

end

end X86Proofs.Lift
