import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandBlockCount
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandHashCall
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandSizeBranch

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The quotient test may leave only ZF live until the ADD of the full-block count. -/
abbrev CountCovered {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (s : RamState) :=
  Advances (returnBoundary initial) tick initial s ∧ PairedPrefix HkdfBody.table (callFrame .expand e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick sizeFlag

theorem Covered.countCovered {e : Edge} {initial tick s} {v : EntryView e.after initial}
    (covered : Covered v tick s) : CountCovered v tick s := by
  refine ⟨covered.1,covered.2.1,?_⟩
  intro r p k here
  have ready := covered.2.2 here
  have keep (f) : sizeFlag f → GuardOp.live f := by cases f <;> simp [sizeFlag,GuardOp.live]
  exact ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f (keep f h),
    fun f h => ready.shadowFlags f (keep f h)⟩

private theorem bulkArgs : RegisterEffect.Sequence HkdfBody.table 2 0x2000f79e GuardOp.live 0x2000f7a9 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f7a6) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private theorem filledArgs : RegisterEffect.Sequence HkdfBody.table 3 0x2000f768 GuardOp.live 0x2000f77d GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f76d) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f775) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

private def argumentSteps : BlockCount → Nat
  | .filled => 4
  | .bulk => 3

/-- Update the block count at RSP+368 and load the SHA arguments. The fill and bulk paths
have different flag inputs and both leave the SHA call with the same live flags. -/
theorem hashArguments {e : Edge} {h ret state initial args tick s u live} (site : BlockCount)
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state)
    (path : Advances (returnBoundary initial) tick initial s)
    (paired : PairedPrefix HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live) (carry : site = .filled → live .CF)
    (sp : stackPtr s = stackPtr initial-920) (pc : s.RIP = site.row.pc)
    (run : Advances (returnBoundary initial) (argumentSteps site) s u) :
    Covered v (tick+(argumentSteps site)) u := by
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  have base : StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live site.row.pc 920 := by
    refine ⟨paired,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact ⟨pc,sp⟩
  have updated := site.step v facts src base carry
  refine ⟨path.trans run,?_⟩
  cases site with
  | filled => exact (filledArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src updated).paired
  | bulk => exact (bulkArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint src updated).paired

/-- A positive number of full descriptor blocks is hashed directly from the watched sub-slice. -/
theorem bulkHash {e : Edge} {h ret state initial args tick s u hash bytes count ptr offset size}
    (v : EntryView e.after initial) (facts : CallFacts .expand args v h ret state) (base : CountCovered v tick s)
    (pc : s.RIP = 0x2000f796) (sp : stackPtr s = stackPtr initial-920)
    (positive : 0 < count) (setup : Advances (returnBoundary initial) 3 s u) (spU : stackPtr u = stackPtr s)
    (callPC : u.RIP = 0x2000f7a9) (dst : u.regValue .rdi = stackPtr u+336)
    (input : u.regValue .rsi = ptr+BitVec.ofNat 64 offset)
    (watch : ∀ j < size, v.watch (ptr+BitVec.ofNat 64 j)) (endPos : offset+64*count ≤ size) :
    NewExpand.Expand.SelectCompression (returnBoundary initial) u hash bytes count
      (fun t => ∃ j, CountCovered v j t) := by
  have argsReady := hashArguments .bulk v facts base.1 base.2 (by intro bad; cases bad) sp pc setup
  have addr : u.regValue .rdi = stackPtr initial-584 := by rw [dst,spU,sp]; bv_omega
  obtain ⟨_,wrapper⟩ := facts.valid
  intro c one write stack regs inputC pre
  obtain ⟨t,result,paired⟩ := selectHash (hash := hash) (bytes := bytes) v facts argsReady callPC (spU.trans sp) positive
    (back := 0x2000f7ae) (StackPush.register rfl rfl rfl)
    (fun _ hit => stackBytesInsideEntry (im := .hkdf) .expand v wrapper.stack (offset := 584) (bytes := 32) (by decide)
      (by decide) (addr ▸ hit)) (by
      intro j hj
      rw [input,BitVec.add_assoc,← BitVec.ofNat_add]
      exact watch (offset+j) (by omega)) one write stack regs inputC pre
  exact ⟨t,result,_,paired.countCovered⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
