import Crypto.RawPrefix
import Hkdf.Proofs.Common.SHA256.Compression.Assembly

namespace Hkdf.Proofs.Common.SHA256.Compression

open Hkdf.Spec.Program X86 X86.Machine X86.UserProcess X86Proofs
open Safety

/-- Properties of the actual raw state immediately before one compression instruction. -/
structure AtInstruction [Bindings] (initial : RamState) (ins : CheckedInstruction)
    (actual : RamState) : Prop where
  ready : ReadyToStep actual
  code : CodeIn (codeRange ins.address ins.bytes) actual
  rsp : stackPtr actual = stackPtr initial
  access : ∃ model, Obs model actual ∧ model.RIP = actual.RIP ∧
    MemoryGrows initial actual ∧ ins.access initial model
  bounded : ∀ wr ∈ (ins.effect actual).writes, ∀ addr, wr.component.Covers addr →
    ∃ i < 288, addr = stackPtr initial + BitVec.ofNat 64 i

/-- RSI aliases listed by the safety certificate still point into this
compression call's original input block at the selected instruction. -/
def InputPointers (initial : RamState) (positions : List Position) (tick : Nat) (actual : RamState) : Prop :=
  ∃ pos, positions[tick]? = some pos ∧ pos.rip = actual.RIP ∧ ∀ reg ∈ pos.pointers,
    (Operand.reg reg : Operand 64).read actual = initial.regValue .rsi

private theorem prefixOfCertificate [Bindings] {initial : RamState} {instructions before after positions}
    (cert : Safety.Certificate initial instructions before after positions) {model actual boundary}
    (state : Safety.State initial model before)
    (ready : ReadyToStep actual) (loaded : CodeIn Extracted.programSections.toCodeMap actual)
    (obs : Obs model actual) (rip : model.RIP = actual.RIP) (grows : MemoryGrows initial actual)
    (safe : InstructionTrace.Safe initial Extracted.programSections.toCodeMap boundary instructions model)
    {tick ins} (atTick : instructions[tick]? = some ins) :
    _root_.Crypto.RawPrefix boundary actual tick (fun r =>
      AtInstruction initial ins r ∧ InputPointers initial (before :: positions) tick r) := by
  induction cert generalizing tick model actual with
  | nil => simp at atTick
  | @cons head rest first middle last ps step tail ih =>
    obtain ⟨access, covered, avoids, outside, tailSafe⟩ := safe
    cases tick with
    | zero =>
      cases Option.some.inj atTick
      refine ⟨actual, (advances_zero _ _ _).2 rfl, ⟨ready, loaded.mono covered, ?_,
        ⟨model, obs, rip, grows, access⟩, ?_⟩, first, rfl, state.rip.symm.trans rip, ?_⟩
      · exact (congrArg (fun regs => regs[gprIndex 4]) obs.gpr).symm.trans state.rsp
      · intro wr mem addr hit
        have w := ins.locality.writes model actual obs
        rw [← w] at mem
        obtain ⟨c, hc, cov⟩ := (step.footprint model state).memory addr wr.component
          (Effect.mem_components.mpr (.inl ⟨wr, mem, rfl⟩)) hit
        exact Safety.block_covers hc cov
      · intro reg member
        exact (congrArg (fun regs => regs[gprIndex reg]) obs.gpr).symm.trans (state.pointers reg member)
    | succ tick =>
      obtain ⟨next, bare, nextReady, held⟩ :=
        head.execute initial model actual ready (loaded.mono covered) obs rip grows access
      have nextRip := (head.locality.rip model actual obs).trans held.rip.symm
      have advance : Advances boundary 1 actual next := Advances.of_step bare (.inl (nextRip ▸ outside))
      have nextObs := (head.next_obs model actual obs).trans (held.obsAfter (head.locality.full actual) true)
      have restPrefix := ih (step.next _ state) nextReady
        (held.codeIn (head.locality.avoids obs avoids) loaded) nextObs nextRip
        (fun a ha => held.agrees.grow a (grows a ha)) tailSafe atTick
      have result := (restPrefix.prepend advance).map (fun r h =>
        And.intro h.1 (show InputPointers initial (first :: middle :: ps) (tick+1) r by
          simpa only [InputPointers, List.getElem?_cons_succ] using h.2))
      simpa only [Nat.add_comm 1, Nat.add_one] using result

/-- The measured tick supplies both the original write frame and all input
pointer aliases from the instruction's pre-state. -/
theorem compressionWithPointers [Bindings] {initial : RamState} {boundary hash block}
    (ready : ReadyToStep initial) (loaded : ProgramLoaded initial) (outside : ¬ InProgram boundary.rip)
    (pre : BlockPre initial hash block) {tick ins} (atTick : Decoded.instructions[tick]? = some ins) :
    _root_.Crypto.RawPrefix boundary initial tick (fun r =>
      AtInstruction initial ins r ∧ InputPointers initial Safety.positions tick r) := by
  have cert := Safety.certificate pre
  have safe := cert.safe initial pre.initial_state boundary outside Decoded.instructions_code_subset
  exact prefixOfCertificate cert pre.initial_state ready
    (Hkdf.Proofs.Common.Machine.programLoaded_codeIn loaded) (Obs.refl _) rfl
    (fun _ h => h) safe atTick

/-- Every write of the instruction at this tick of a compression call falls inside
that call's 288-byte frame, including same-value stores. -/
theorem compressionPrefix [Bindings] {initial : RamState} {boundary hash block}
    (ready : ReadyToStep initial) (loaded : ProgramLoaded initial) (outside : ¬ InProgram boundary.rip)
    (pre : BlockPre initial hash block) {tick ins} (atTick : Decoded.instructions[tick]? = some ins) :
    _root_.Crypto.RawPrefix boundary initial tick (AtInstruction initial ins) := by
  exact (compressionWithPointers ready loaded outside pre atTick).map (fun _ h => h.1)

end Hkdf.Proofs.Common.SHA256.Compression
