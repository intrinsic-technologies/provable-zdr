import ProvableZdr.Gate.Proof.EngineProjection.ReadDestination
import ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

private abbrev if_check := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.if_check)
private abbrev from_read := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.from_read)
private abbrev shortCopy := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.shortCopy)
private abbrev answer := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer)
private abbrev of_bind := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.of_bind)
private abbrev of_forIn := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.of_forIn)

/-- A copy-out's end, through the engine's file protections. -/
theorem ended {k : KernelData} {t : Task} {sp : AddressSpace} (regions : FileRegions sp)
    (row : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (addr : BitVec 64) (bytes : List UInt8) (n : Nat) (full : Bool) :
    WriteStep k (writeUserBytesEnd addr bytes n full) := by
  unfold writeUserBytesEnd
  dsimp +zetaHave only
  apply if_check _ _ (fun _ => ?_)
  · apply from_read
    intro u saved
    apply ReadStep.access
    intro other hit
    have lookup : u.currentTask? = k.currentTask? := by rw [show u = {k with backing := u.backing} from saved]; rfl
    have same := Option.some.inj ((lookup.trans row).symm.trans hit)
    subst other
    apply write_pastEnd _ regions
    rw [show u = {k with backing := u.backing} from saved]
    change k.space? t.space = some sp
    simpa only [KernelData.currentSpace?,row,Option.bind_some] using space
  · intro c saved growth
    have kept : c.kernel.currentSpace? = k.currentSpace? := by rw [show c.kernel = {k with backing := c.kernel.backing} from saved]; rfl
    have found := kept.trans space
    have selected : c.kernel.currentTask? = some t := by rw [show c.kernel = {k with backing := c.kernel.backing} from saved]; exact row
    have still : WriteFrame k c c := ⟨saved,growth,Nat.le_refl _⟩
    have invalid : ReadStop k c (.input .invalid) :=
      ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩
    simp [getAddressSpace, found, get, getThe, MonadStateOf.get, StateT.get, StateT.run, bind,
      StateT.bind, pure, StateT.pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw]
    by_cases outside : Memory.Range.taskSize < addr.toNat ∨ full = true ∧ AddressSpace.isUserRange addr.toNat bytes.length = false
    · by_cases zero : n = 0 <;> simp only [outside, zero, ite_true, ite_false]
      · exact still
      · exact invalid
    simp only [outside, ite_false]
    by_cases many : min bytes.length (Memory.Range.taskSize - addr.toNat) < n
    · simp only [many, ite_true]
      exact invalid
    simp only [many, ite_false]
    cases ok : c.kernel.copyToUser addr.toNat (bytes.take n) with
    | none => exact invalid
    | some copied =>
      have vm : c.kernel.space? t.space = some sp := by
        simpa only [KernelData.currentSpace?,selected,Option.bind_some] using found
      rw [regions.privateReadOnly.copyToUser selected vm] at ok
      obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      let accessible := sp.accessiblePrefix c.kernel.backing .write addr.toNat (min bytes.length (Memory.Range.taskSize - addr.toNat))
      dsimp only [StateT.bind, bind, Except.bind]
      cases answer : (checkShortCopyFault n accessible).run c with
      | error why =>
        have h := from_read (k := k) (fun u _ => shortCopy u n accessible) c saved growth
        rw [answer] at h
        change (checkShortCopyFault n accessible) c = .error why at answer
        rw [answer]
        exact h
      | ok pair =>
        obtain ⟨_,mid⟩ := pair
        have h := shortCopy c.kernel n accessible c rfl growth
        rw [answer] at h
        change (checkShortCopyFault n accessible) c = .ok ((),mid) at answer
        rw [answer]
        dsimp only [setKernel, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind,
          Except.bind, pure, StateT.pure, Except.pure]
        refine ⟨?_,h.activeGrowth,h.length⟩
        change {c.kernel with backing := b} = {k with backing := b}
        rw [show c.kernel = {k with backing := c.kernel.backing} from saved]

local macro "write_walk" : tactic => `(tactic| (try dsimp +zetaHave only) <;> first
  | with_reducible exact from_read (fun _ _ => ReadStep.of_pure _ _)
  | with_reducible exact from_read (fun _ _ => ReadStep.of_invalid _)
  | with_reducible exact from_read (fun _ _ => answer _)
  | with_reducible refine of_bind ?_ (fun _ => ?_)
  | split)

/-- The scatter loop can stop midway through any segment or finish the chosen
prefix. The engine’s file protections keep the mappings used by subsequent growth checks. -/
theorem scatter {k : KernelData} {t : Task} {sp : AddressSpace} (regions : FileRegions sp)
    (row : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (bs : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    WriteStep k (LinuxUser.Syscalls.Files.scatterWithCount bs bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first
    | (with_reducible apply of_forIn; intro b member st)
    | with_reducible apply ended regions row space
    | write_walk

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
