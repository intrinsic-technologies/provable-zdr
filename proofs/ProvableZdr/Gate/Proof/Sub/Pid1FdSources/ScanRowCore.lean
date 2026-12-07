import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanProgram

/-! # Interpreting one measured scan instruction -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def Follows (a : Nat) (s u : KernelState) : Prop :=
  ∃ condition, (u.RIP.toNat,condition) ∈ (action a).edges ∧ guarded (ThreadContext.capture s) condition

def WritesAt (a : Nat) : Bool :=
  (regsAt a).any (fun rs => rs.all (fun r => (action a).writes.contains r))

theorem same_regs {h s w i u es a} (inv : Invariant installed h s w) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (pc : s.RIP.toNat = a) (cert : WritesAt a = true) :
    ∀ r ∉ (action a).writes, (ThreadContext.capture u).get r = (ThreadContext.capture s).get r := by
  intro r off
  apply reg_kept _ inv on pc step
  cases m : regsAt a with
  | none => simp [WritesAt,m] at cert
  | some rs =>
    simp only [WritesAt,m,Option.any_some] at cert
    simp only [Option.any_some,decide_eq_true_eq]
    exact fun hit => off (List.contains_iff_mem.mp (List.all_eq_true.mp cert _ hit))

def Executes (a : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → s.RIP.toNat = a → u.RIP.toNat ∈ nodes →
    Follows a s u ∧ (effect (action a).writes (action a).assignments).Preserves fields
      (ThreadContext.capture s) (ThreadContext.capture u)

theorem fall {s u : KernelState} {a : Nat} {next : BitVec 64}
    (edge : (next.toNat,none) ∈ (action a).edges) (rip : u.RIP = next) : Follows a s u :=
  ⟨none,rip ▸ edge,trivial⟩

/-- The encoded branch guard selects the edge. Both signs of a descriptor are
allowed, while a zero-flag branch records the exact flag in the pattern. -/
theorem conditional (cc : BitVec 4) {a : Nat} {taken fall : BitVec 64} {s u : KernelState}
    (branch : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then taken else fall)
    (targets : ∀ b : Bool, ((if b then taken else fall).toNat,
      if cc = 4 ∨ cc = 5 then some (Field.zero,flagWord (if cc = 4 then b else !b)) else none) ∈ (action a).edges) :
    Follows a s u := by
  let flags := StatusFlags.ofRFLAGS s.RFLAGS
  let b := condHolds cc flags
  have rip : u.RIP = if b then taken else fall := branch
  refine ⟨_,rip ▸ targets b,?_⟩
  split
  · rename_i isZF
    rcases isZF with rfl | rfl
    · rfl
    · change flagWord flags.ZF = flagWord (!(condHolds 5 flags))
      simp [condHolds]
  · trivial

theorem selected_step (bss : BssFdStepSrc) {h s w i u es g a}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u)
    (pc : s.RIP.toNat = a) (member : a ∈ sources) (inside : u.RIP.toNat ∈ nodes)
    (row : Executes a) (old : HasPattern (patterns a) (ThreadContext.capture s) s) :
    HasPattern (patterns u.RIP.toNat) (ThreadContext.capture u) u := by
  obtain ⟨⟨guard,hit,ok⟩,regs⟩ := row inv on step pc inside
  have cert := List.all_eq_true.mp (List.all_eq_true.mp transfers _ member) _ hit
  have present := List.contains_iff_mem.mpr inside
  simp only [present,Bool.true_or,↓reduceIte] at cert
  apply advance cert ok regs _ old
  intro p mem source
  have st := List.all_eq_true.mp (List.all_eq_true.mp stores _ member) _ mem
  cases store : (action a).store with
  | none =>
    simp only [store] at st
    have small : p.cleared ≤ 6 := of_decide_eq_true st
    have writers : sources.all (fun n => (action n).store.isSome || !bssFdWriterPCs.contains (BitVec.ofNat 64 n)) = true := by decide +kernel
    have safe := List.all_eq_true.mp writers _ member
    simp only [store,Option.isSome_none,Bool.false_or,Bool.not_eq_true'] at safe
    have rip : s.RIP = BitVec.ofNat 64 a := by rw [← pc]; simp
    have same := bss inv src step (fun _ _ _ m => by
      have yes := List.contains_iff_mem.mpr (show BitVec.ofNat 64 a ∈ bssFdWriterPCs from rip ▸ m)
      rw [safe] at yes; contradiction) (fun _ _ no => nomatch no)
    simpa [store] using source.1.keep small same
  | some c =>
    simp only [store,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at st
    obtain ⟨⟨loc,small⟩,address⟩ := st
    have ra := Pattern.known source address
    change s.regValue .rax = _ at ra
    have loop : ∀ a ∈ sources, ∀ c, (action a).store = some c →
        c = .requestLoop ∨ c = .stopLoop ∨ c = .overflowLoop := by
      intro n m close h
      have valid : sources.all (fun n => ((action n).store).all (fun c =>
        [WordClose.requestLoop,.stopLoop,.overflowLoop].contains c)) = true := by decide +kernel
      have v := List.all_eq_true.mp valid _ m
      simpa [h] using v
    have addr : c.address s = s.regValue .rax := by
      rcases loop a member c store with rfl | rfl | rfl <;> rfl
    have fits : 0x451080+4*p.cleared < 2^64 := by omega
    have which : (c.address s).toNat = 0x451080+4*p.cleared := by
      rw [addr,ra,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    simpa only [store,Option.isSome_some,Bool.toNat_true] using
      source.1.reset c inv src on (pc.trans loc) step after small which

theorem measured_nil (b a : ThreadContext) : measured [] b a := fun _ _ no => nomatch no

theorem measured_cons {b a : ThreadContext} {f : Field} {e : Expr} {tail}
    (head : f.get a = e.eval (Field.get b)) (rest : measured tail b a) :
    measured ((f,e)::tail) b a := by
  intro g x mem
  rcases List.mem_cons.mp mem with same | later
  · cases same; exact head
  · exact rest _ _ later

theorem compare_zero (a b : W) : (a - b == 0) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using (Pid1Entries.Tail.sub_eq_zero_iff (x := a) (y := b))

theorem low_test (x : W) : (x.extractLsb' 0 8 &&& 1 == 0) =
    (((x.setWidth 8).setWidth 64) &&& 1 == 0) := by
  apply Bool.eq_iff_iff.mpr
  have eq : (x.extractLsb' 0 8).toNat = ((x.setWidth 8).setWidth 64).toNat := by
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_setWidth]
    omega
  simp only [beq_iff_eq,BitVec.toNat_eq,BitVec.toNat_and,eq]
  rfl

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
