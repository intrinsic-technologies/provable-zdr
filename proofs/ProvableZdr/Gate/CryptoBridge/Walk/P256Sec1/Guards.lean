import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.GuardRows
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Prelude Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.Sec1.Wrapper P256.Spec.Program.Routines
attribute [local instance] bodyBindings

abbrev Sec1.inside (e : Edge) := Wrapper.sec1.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

abbrev Sec1At {e : Edge} {r} (v : EntryView e.after r) (tick : Nat) (pc : BitVec 64)
    (flags : StatusFlag → Prop := GuardOp.live) :=
  RegisterEffect.AtPC table (Sec1.inside e) (returnBoundary r) v.watch r (runnerRAM v) e.after tick pc flags

/-- Pair both zero tests, the two descriptor loads and the register saves
through the first decoder argument instruction. -/
theorem sec1_guard_prefix {h e ret state initial input f g n m start}
    (v : EntryView e.after initial) (reached : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (prior : Advances (returnBoundary initial) 10 initial start) (init : Initialized initial start)
    (base : Sec1At v 10 0x101813) :
    ∃ t, Advances (returnBoundary initial) 18 initial t ∧ GuardedEntry initial t input ∧ Sec1At v 18 0x101831 := by
  obtain ⟨t, eight, guarded, sites⟩ := guards_after machine.1 machine.2 valid.choose_spec prior init
  let I := fun (r p : RamState) (k : KernelState) => KeyReady GuardOp.live r p k ∧
    r.regValue .rdi = initial.regValue .rdi ∧ r.regValue .rdx = initial.regValue .rdx
  have advance {j r p k} (lo : 10 ≤ j) (hi : j < 18)
      (here : KeyReach table (Sec1.inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
      (inv : I r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned table (returnBoundary initial) v.watch (Sec1.inside e) r p k i t q u ∧ I t q u := by
    obtain ⟨tick, rfl⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    have rawSite := here.blockObservation prior (sites tick (by omega))
    rw [cur.fullCPU.rip] at rawSite
    have marked : k.RIP ∈ argumentGuardPCs := rawSite
    have finish {t q u} (owned : KeyOwned table (returnBoundary initial) v.watch (Sec1.inside e) r p k i t q u)
        (ready : KeyReady GuardOp.live t q u) : I t q u := by
      obtain ⟨measured, pos, stable⟩ := Sec1.guardKeepsTables marked
      exact ⟨ready, (owned.keepsRegister cur.fullCPU pos 7 (stable _).1).trans inv.2.1,
        (owned.keepsRegister cur.fullCPU pos 2 (stable _).2).trans inv.2.2⟩
    rcases Sec1.guardCases marked with ⟨op, link⟩ | ⟨regNo, x, position, link, bits, kind, addr⟩
    · obtain ⟨t, q, u, owned, ready⟩ := GuardOp.reached (w := .sec1) (by decide) v reached ep call machine valid fp
        src here link rfl inv.1 i
      exact ⟨t, q, u, owned, finish owned ready⟩
    · obtain ⟨initialBytes, allWatched⟩ := Sec1.descriptors v fp valid obs kind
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
      obtain ⟨t, q, u, owned, a, b, c, d, f, _⟩ := ScalarLoad.reached (w := .sec1) (by decide) v reached ep call
        machine valid fp src here link position.symm rd watch inv.1.flags inv.1.shadowFlags inv.1.ram inv.1.shadow inv.1.kernel i
      exact ⟨t, q, u, owned, finish owned ⟨a,b,c,d,f⟩⟩
  have invariant {j r p k} (here : KeyReach table (Sec1.inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
      (lo : 10 ≤ j) (hi : j ≤ 18) : I r p k := by
    apply here.blockInduction src (fun _ => I) _ _ advance lo hi
    · intro r p k here
      have ready := base.paired.2 here
      have eq := Option.some.inj (here.rawAdvances.1.symm.trans prior)
      cases eq
      exact ⟨ready,
        init.agrees.read (n := 64) (r := 7) (by simp [saveComponents, pushSequenceFrame, P256.Proofs.Sec1.Wrapper.savedRegisters, arenaComponents]),
        init.agrees.read (n := 64) (r := 2) (by simp [saveComponents, pushSequenceFrame, P256.Proofs.Sec1.Wrapper.savedRegisters, arenaComponents])⟩
    · intro _ r p k u same old
      exact ⟨old.1.peer same, old.2⟩
  have path := prior.trans eight
  refine ⟨t, path, guarded, ⟨⟨?_, fun here => (invariant here (by decide) (by decide)).1⟩, ?_⟩⟩
  · intro j r p k here hi i
    by_cases earlier : j < 10
    · exact base.paired.1 here earlier i
    obtain ⟨u, q, a, owned, _⟩ := advance (by omega) hi here (invariant here (by omega) (by omega)) i
    exact ⟨u, q, a, owned⟩
  · intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact guarded.rip

end ProvableZdr.Gate.CryptoBridge.P256Body
