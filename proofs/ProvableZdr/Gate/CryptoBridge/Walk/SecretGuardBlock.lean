import ProvableZdr.Gate.CryptoBridge.Walk.SecretGuardRows
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Prelude Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The ten argument-check instructions preserve both SysV table pointers.
A valid invocation follows the two untaken zero branches and the untaken length
branch. The raw proof identifies every visited PC across this whole interval. -/
theorem secret_guard_prefix {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (reached : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    let reachedAt := KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    (∀ {j r p k}, reachedAt j r p k → 13 ≤ j → j ≤ 23 → KeyReady GuardOp.live r p k) ∧
    (∀ {j r p k}, reachedAt j r p k → 13 ≤ j → j < 23 → ∀ i, ∃ t q u,
      KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u) := by
  obtain ⟨slices, raw⟩ := valid
  have valid : secretOp.valid initial input := ⟨slices, raw⟩
  obtain ⟨start, _, prior, init, sites, _⟩ := guards_marked machine.1 machine.2 raw
  let I := fun (r p : RamState) (k : KernelState) => KeyReady GuardOp.live r p k ∧
    r.regValue .rdi = initial.regValue .rdi ∧ r.regValue .rdx = initial.regValue .rdx
  have advance {j r p k} (lo : 13 ≤ j) (hi : j < 23)
      (here : KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
      (inv : I r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u ∧ I t q u := by
    obtain ⟨tick, rfl⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    have rawSite := here.blockObservation prior (sites tick (by omega))
    rw [cur.fullCPU.rip] at rawSite
    have marked : k.RIP ∈ argumentGuardPCs := rawSite
    have finish {t q u} (owned : KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u)
        (ready : KeyReady GuardOp.live t q u) : I t q u := by
      obtain ⟨measured, pos, stable⟩ := secret_guard_keeps_tables marked
      exact ⟨ready, (owned.keepsRegister cur.fullCPU pos 7 (stable _).1).trans inv.2.1,
        (owned.keepsRegister cur.fullCPU pos 2 (stable _).2).trans inv.2.2⟩
    rcases secret_guard_cases marked with ⟨op, link⟩ | ⟨regNo, x, position, link, bits, kind, addr⟩
    · obtain ⟨t, q, u, owned, ready⟩ := GuardOp.reached (w := .secretKey) (by decide) v reached ep call machine valid fp
        src here link rfl inv.1 i
      exact ⟨t, q, u, owned, finish owned ready⟩
    · obtain ⟨initialBytes, allWatched⟩ := secret_descriptors v fp valid obs kind
      have unchanged : r.regValue regNo = initial.regValue regNo := by
        rcases kind with rfl | rfl
        · exact inv.2.1
        · exact inv.2.2
      have source := (addr r).trans unchanged
      have rd : MemReadable r (x.addr r) (x.bits/8) := by
        rw [source, bits]
        exact ⟨initialBytes.low, fun j hj => (here.backed _).1 (initialBytes.mem j hj)⟩
      have watch : ∀ a < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 a) := by
        rw [bits, source]
        exact allWatched
      obtain ⟨t, q, u, owned, a, b, c, d, f, _⟩ := ScalarLoad.reached (w := .secretKey) (by decide) v reached ep call
        machine valid fp src here link position.symm rd watch inv.1.flags inv.1.shadowFlags inv.1.ram inv.1.shadow inv.1.kernel i
      exact ⟨t, q, u, owned, finish owned ⟨a,b,c,d,f⟩⟩
  have invariant {j r p k} (here : KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
      (lo : 13 ≤ j) (hi : j ≤ 23) : I r p k := by
    apply here.blockInduction src (fun _ => I) _ _ advance lo hi
    · intro r p k here
      obtain ⟨ready, _⟩ := (secret_arena_prefix v reached ep call entry machine valid obs fp src).1 here (by decide) (by decide)
      have eq := Option.some.inj (here.rawAdvances.1.symm.trans prior)
      cases eq
      exact ⟨⟨ready.ram, ready.shadow, ready.kernel, fun f _ => ready.flags f trivial,
        fun f _ => ready.shadowFlags f trivial⟩,
        init.agrees.read (n := 64) (r := 7) (by simp [saveComponents, saveFrame, arenaComponents]),
        init.agrees.read (n := 64) (r := 2) (by simp [saveComponents, saveFrame, arenaComponents])⟩
    · intro _ r p k u same old
      exact ⟨old.1.peer same, old.2⟩
  refine ⟨fun here lo hi => (invariant here lo hi).1, ?_⟩
  intro j r p k here lo hi i
  obtain ⟨t, q, u, owned, _⟩ := advance lo hi here (invariant here lo (by omega)) i
  exact ⟨t, q, u, owned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
