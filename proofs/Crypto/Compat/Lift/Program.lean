import X86Proofs.Lift.IR

namespace X86Proofs.Lift

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG

/-- Number of arguments in a block of the pre-VM generator. Register numbers 0–52
agree with the corresponding registers in the current machine model. -/
abbrev legacyRegCount : Nat := 53


/-- The arguments of every block and the results of every return: the tracked registers. -/
abbrev signature {Label : Type} : Label → Nat := fun _ => legacyRegCount

/-- The rest of a block from an instruction at `p` that the generator does not lift: stuck (the
return after the `cut` operation is never reached). -/
def legacyCutBlock {Label : Type} {n : Nat} (p : BitVec 64) : Block Op Label signature legacyRegCount n :=
  .letOp (.cut p) #v[] (.terminate (.ret (Vector.replicate legacyRegCount (Fin.last n))))

/-- A lifted program: its labels, each label's address, the registers each label's relation to the
machine fixes (`live`, a bit mask over register positions) and those a return fixes (`retLive`),
and the program. -/
structure Lifted where
  Label : Type
  address : Label → BitVec 64
  live : Label → Nat
  retLive : Nat
  program : Program Op Label signature legacyRegCount

namespace Lifted

variable (P : Lifted)

/-- A location of a lifted program. -/
abbrev Location := CFG.Location Value Ram P.Label signature

/-- A state of a lifted program. -/
abbrev State := CFG.State Value Ram P.Label signature legacyRegCount

/-- A stack frame of a lifted program. -/
abbrev StackFrame := CFG.StackFrame Value P.Label signature legacyRegCount

/-- A frame the lifted IR pushes: it keeps nothing, a return resumes it only at its continuation's
address, and the registers live at the continuation are among those a return fixes. -/
def FrameOk (fr : P.StackFrame) : Prop :=
  fr.size = 0 ∧ fr.guard = some ⟨64, P.address fr.target⟩ ∧
    ∀ i < legacyRegCount, (P.live fr.target).testBit i = true → P.retLive.testBit i = true

end Lifted

/-- At a block entry, the machine state is the location: RIP is the label's address, each live
register is its argument, memory is the store, every frame is one the lifted IR pushes, and the
state is ready to step with SSE supported and the code in memory. -/
structure Rel [Bindings] (code : CodeMap) (P : Lifted) (st : P.State) (s : RamState) : Prop where
  rip : s.RIP = P.address st.location.label
  regs : ∀ i (h : i < legacyRegCount), Live (P.live st.location.label) i →
    st.location.arguments[i] = (Reg.ofIndex i).read s
  store : st.location.store = s.external
  frames : ∀ fr ∈ st.stack, P.FrameOk fr
  ready : ReadyToStep s
  sse : Prelude.SupportedSSE Bindings.processor s
  code : CodeIn code s

/-- A returned output and the machine after the `ret`: the tag is RIP, each register live at a
return is the machine's, memory is the store, and the state is ready to step with SSE supported and
the code in memory. -/
structure RetRel [Bindings] (code : CodeMap) (P : Lifted) (o : Output Value Ram legacyRegCount)
    (t : RamState) : Prop where
  rip : o.tag = some ⟨64, t.RIP⟩
  regs : ∀ i (h : i < legacyRegCount), Live P.retLive i → o.values[i] = (Reg.ofIndex i).read t
  store : o.store = t.external
  ready : ReadyToStep t
  sse : Prelude.SupportedSSE Bindings.processor t
  code : CodeIn code t

end X86Proofs.Lift
