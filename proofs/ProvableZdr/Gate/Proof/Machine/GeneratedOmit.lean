import LinuxUserProofs.Generated.Unary
import LinuxUserProofs.Memory.Location

/-!
# Backing-page omission frame for one generated x86 step

If the current address space omits backing page `pb` (no resident page entry refers to `pb`), then
any generated x86 step that ends normally preserves `backing.read pb off` for every in-page offset
`off < BackingStore.pageSize`, in addition to `LinuxUserProofs.Generated.ExternalFrame`.

The proof mirrors `LinuxUserProofs.Generated.Unary`: it instantiates `PairD.X86.Helpers.Step` at
the diagonal relation `EuOmit pb k₀ omit`, whose single extra proof obligation is that
`Platform.writeByte` through a space omitting `pb` never writes to `pb`.
-/

namespace ProvableZdr.Gate.Proof.GeneratedOmit
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Generated

/-- No resident page table entry in `sp` refers to backing page `pb`.
Definitionally identical to `ProvableZdr.Gate.Proof.OmitsBacking`. -/
def OmitsPage (sp : AddressSpace) (pb : Nat) : Prop :=
  ∀ q : Nat, (sp.pages[q]?).bind (·.backing) ≠ some pb

private theorem resolve_backing_ne {sp : AddressSpace} {pb x p off : Nat}
    {m : AddressSpace.Mapping} (homit : OmitsPage sp pb)
    (res : sp.resolve x = some (m, p, off)) :
    p ≠ pb ∧ off < BackingStore.pageSize := by
  unfold AddressSpace.resolve at res
  cases mapped : sp.mappingAt? x with
  | none => simp [mapped] at res
  | some mapping =>
    cases backed : mapping.backing with
    | none => simp [mapped, backed] at res
    | some backingPage =>
      simp only [mapped, backed, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at res
      obtain ⟨_, rfl, rfl⟩ := res
      unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at mapped
      obtain ⟨d, hd, ⟨_, _, _, rfl⟩⟩ := mapped
      refine ⟨?_, Nat.mod_lt _ (by decide)⟩
      intro eq
      subst eq
      have hd' : sp.pages[x / BackingStore.pageSize]? = some d := by
        simpa [Std.TreeMap.get?_eq_getElem?] using hd
      exact homit (x / BackingStore.pageSize) (by rw [hd']; exact backed)

private theorem writeByte_read_omit {sp : AddressSpace} {b : BackingStore} {x pb off : Nat}
    {v : UInt8} (homit : OmitsPage sp pb) (hoff : off < BackingStore.pageSize) :
    (sp.writeByte b x v).read pb off = b.read pb off := by
  unfold AddressSpace.writeByte
  cases res : sp.resolve x with
  | none => rfl
  | some tup =>
    rcases tup with ⟨m, p, o⟩
    obtain ⟨hne, ho⟩ := resolve_backing_ne homit res
    simpa [hne] using LinuxUserProofs.Memory.read_write b p o pb off v ho hoff

/-- Unary frame of one generated step, additionally preserving backing page `pb`. -/
structure ExternalFrameOmit (pb : Nat) (k u : KernelData) : Prop where
  frame : ExternalFrame k u
  page : ∀ off, off < BackingStore.pageSize → u.backing.read pb off = k.backing.read pb off

theorem ExternalFrameOmit.refl (pb : Nat) (k : KernelData) : ExternalFrameOmit pb k k :=
  ⟨ExternalFrame.refl k, fun _ _ => rfl⟩

private theorem externalFrame_currentSpace_eq {k u : KernelData} (h : ExternalFrame k u) :
    u.currentSpace? = k.currentSpace? := by
  obtain ⟨⟨b, hc⟩, _⟩ := h
  rcases hc with rfl | ⟨tid, t, trap, hcu, hfound, _, rfl⟩
  · rfl
  · exact VM.currentSpace_setTask {k with backing := b} tid t {t with phase := .trapped trap}
      hcu hfound rfl

theorem ExternalFrameOmit.writeByte {pb : Nat} {k u : KernelData}
    (homit : ∀ sp, k.currentSpace? = some sp → OmitsPage sp pb)
    (h : ExternalFrameOmit pb k u) (x : Nat) (v : UInt8) :
    ExternalFrameOmit pb k (Platform.writeByte u x v) := by
  refine ⟨h.frame.writeByte x v, ?_⟩
  intro off hoff
  have hcur : u.currentSpace? = k.currentSpace? := externalFrame_currentSpace_eq h.frame
  unfold Platform.writeByte
  cases hsp : u.currentSpace? with
  | none => exact h.page off hoff
  | some sp =>
    have hsp' : k.currentSpace? = some sp := hcur.symm.trans hsp
    have hwb := writeByte_read_omit (b := u.backing) (x := x) (v := v) (homit sp hsp') hoff
    exact hwb.trans (h.page off hoff)

theorem ExternalFrameOmit.trap {pb : Nat} {k₀ k : KernelData} (h : ExternalFrameOmit pb k₀ k)
    {tid : Tid} {task : Task} (hc : k.current = some tid) (hf : k.task? tid = some task)
    (hu : task.phase = .user) (trap : Trap) :
    ExternalFrameOmit pb k₀ (k.setTask tid {task with phase := .trapped trap}) :=
  ⟨h.frame.trap hc hf hu trap, h.page⟩

/-- Diagonal relation carrying `ExternalFrameOmit pb k₀`. -/
def EuOmit (pb : Nat) (k₀ : KernelData) (a b : KernelData) : Prop :=
  a = b ∧ ExternalFrameOmit pb k₀ a

open X86.Runtime X86.Helpers

theorem EuOmit.laws (pb : Nat) (k₀ : KernelData) : DeliveryLaws (EuOmit pb k₀) where
  current h := h.1 ▸ rfl
  phase h _ := h.1 ▸ rfl
  fault h _ := h.1 ▸ rfl
  trap := by
    rintro x y tid xt yt ⟨rfl, hfr⟩ hc hx hy hu _ trap
    rw [hx] at hy
    cases hy
    exact ⟨rfl, hfr.trap hc hx hu trap⟩

theorem deliver_omit (pb : Nat) (k₀ : KernelData) (ev : Vectored_Event_Type) (v : Int)
    (err : BitVec 32) (ip : BitVec 64) :
    SRel (EuOmit pb k₀) (deliverReq ev v) Flags.none (Machine.Platform.deliver ev v err ip) :=
  deliver_rel (EuOmit.laws pb k₀) ev v err ip

section Profile

open LinuxUserProofs.EngineProjection
open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType

set_option Elab.async false

theorem profile_omit (tsc : BitVec 64) (present : Bool) (pb : Nat) (k₀ : KernelData)
    (homit : ∀ sp, k₀.currentSpace? = some sp → OmitsPage sp pb) :
    PRel (EuOmit pb k₀) ⟨false, true, false⟩ ⟨false, false, true⟩
      (profileSource Machine.Profile.platform tsc present) := by
  have hEq : ∀ x y : KernelData, EuOmit pb k₀ x y → x = y := fun _ _ h => h.1
  have hR : ∀ a b : KernelData, EuOmit pb k₀ a b → ∀ x,
      PhysicalMemory.read a x = PhysicalMemory.read b x := fun _ _ h _ => h.1 ▸ rfl
  have hW : ∀ a b : KernelData, EuOmit pb k₀ a b → ∀ x v,
      EuOmit pb k₀ (PhysicalMemory.write a x v) (PhysicalMemory.write b x v) := by
    rintro a b ⟨rfl, h⟩ x v
    exact ⟨rfl, h.writeByte homit x.toNat v⟩
  have hrd : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64),
      SRel (EuOmit pb k₀) Flags.none Flags.none
        (readPhysicalByte (exception := ε) addr : SpecM ε (X86.State KernelData) UInt8) :=
    fun addr => readPhysicalByte_rel hR addr
  have hwr : ∀ {ε : Type} [MemoryType.Config] (addr : BitVec 64) (byte : UInt8),
      SRel (EuOmit pb k₀) Flags.none Flags.none
        (writePhysicalByte (exception := ε) addr byte : SpecM ε (X86.State KernelData) Unit) :=
    fun addr byte => writePhysicalByte_rel hR hW addr byte
  genpair_apply PairD.X86.Helpers.Step
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call => exact deliver_omit pb k₀
  case h_X86_Helpers_Unimplemented_Feature_Binding_call => exact unimplemented_rel
  all_goals genpair_hook

theorem Rel.diag_omit (pb : Nat) (s : KernelState) :
    Rel (EuOmit pb s.external) ⟨false, true, false⟩ s s :=
  ⟨rfl, ⟨rfl, ExternalFrameOmit.refl pb _⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun h => by cases h⟩

/-- Any generated x86 step executed in an address space omitting backing page `pb` preserves
`backing.read pb off` for all `off < BackingStore.pageSize` (and satisfies `ExternalFrame`). -/
theorem generated_omit_page (s u : KernelState) (tsc : BitVec 64) (fault : Bool) (pb : Nat)
    (homit : ∀ sp, s.external.currentSpace? = some sp → OmitsPage sp pb)
    (h : (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc
      X86.Machine.step s (Attempt.translation fault) Attempt.delivery) = some (.next u)) :
    ExternalFrameOmit pb s.external u.external := by
  rw [model_step_eq] at h
  have hp := profile_omit tsc fault pb s.external homit ⟨false, true, false⟩ s s (Flags.le_refl _)
    (Rel.diag_omit pb s)
  change Option.map _ (profileSource Machine.Profile.platform tsc fault s) = _ at h
  rcases hx : profileSource Machine.Profile.platform tsc fault s with _ | ⟨r, u'⟩
  · rw [hx] at h
    cases h
  · rw [hx] at h hp
    obtain ⟨_, rel⟩ := hp
    rcases r with e | ⟨⟩
    · cases e <;> cases h
    · cases h
      exact rel.ext.2

end Profile

end ProvableZdr.Gate.Proof.GeneratedOmit
