import ProvableZdr.Gate.Proof.Sub.GenModel.StoreStep
import LinuxUserProofs.Generated.Delivery
import ProvableZdr.Gate.Proof.Sub.GenModel.Apply
import LinuxUserProofs.Process.GeneratedStep
import LinuxUserProofs.Platform.Profile
import LinuxUser.Signal.Frame

/-!
# The store frame of the generated step under the LinuxUser profile

For a relation `R` of the kernel data that is reflexive and transitive, survives the trap of the
current user task, and holds across a store through the record of a write translation
(`TranslatedStore`): a generated step relates its kernel data by `R` (`generated_step_relation`),
and so does the generated `FXSAVE` of a signal frame's FP area (`fxsave_relation`).

The store frame of the step (`SF.X86.Helpers.Step`, `StoreStep.lean`) is applied at the profile's
hooks with the parameter `profileParam R k₀`: its predicate is `R k₀`, and its grant says that the
record came from a write translation of the platform, up to the memory type, which the platform's
store does not read.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated.Store

open X86 X86.Machine X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType
open X86.Helpers X86Proofs X86.Runtime LinuxUser LinuxUser.Machine LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

/-- A relational law on the diagonal of `E` gives the external-frame law. -/
theorem srel_of_rel {σ ε α : Type} {E : σ → Prop} {r t : Flags} {x : M ε σ α}
    (h : LinuxUserProofs.Generated.SRel (fun a b => a = b ∧ E a) r t x) : XFrame.SRel E r t x := by
  intro F a le inv
  have rel : Rel (fun a b => a = b ∧ E a) F a a :=
    ⟨rfl, ⟨rfl, inv.1⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, inv.2⟩
  obtain ⟨_, post⟩ := h F a a le rel
  exact ⟨post.ext.2, post.user⟩

/-- `R` holds from before a write translation of the platform to after a store of `n` bits through
the record it returned, whatever the store's outcome, when the linear record covers the store's
bytes. -/
def TranslatedStore (R : KernelData → KernelData → Prop) : Prop :=
  ∀ (tsc : BitVec 64) {s mid u : KernelState} {l p : Address_Translation}
    {mode : Memory_Access_Type} {pf : Bool},
    Machine.Platform.access mode = .write →
    (Machine.Platform.translate l mode pf).run s = (.ok p, mid) →
    ∀ {n : Nat}, n % 8 = 0 → l.num_bytes.toNat = n / 8 → ∀ (value : BitVec n)
      {r : Except (X86.Runtime.Error X86.Exception) Unit},
    (letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings tsc
     (Physical_Mem_Write (σ := KernelData) p n value).run mid = (r, u)) →
    R s.external u.external

/-- The platform's store. The timestamp binding does not enter it. -/
abbrev pstore (p : Address_Translation) (size : Int) (value : Bits size) :
    SpecM X86.Exception KernelState Unit :=
  letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
  Physical_Mem_Write (σ := KernelData) p size value

/-- The platform's store does not read the memory type of the record. -/
theorem pstore_retag (p : Address_Translation) (m : Memory_Type) (size : Int) (value : Bits size) :
    pstore (retag p m) size value = pstore p size value := rfl

/-- A store of a negative size fails at once. -/
theorem pstore_negative (p : Address_Translation) {size : Int} (value : Bits size)
    (h : ¬ 0 ≤ size) (a : KernelState) : (pstore p size value a).2 = a := by
  have hd : decide (0 ≤ size) = false := by simpa using h
  show ((Physical_Mem_Write (σ := KernelData) p size value) a).2 = a
  unfold Physical_Mem_Write
  rw [run_bind]
  simp only [X86Proofs.assert_eq_ite, hd, Bool.false_eq_true, ↓reduceIte]
  rfl

variable (R : KernelData → KernelData → Prop)

/-- The frame's parameter at the profile, from the kernel data `k₀`: the predicate is `R k₀`, and a
record is granted when a write translation from a state in `R k₀` returned a record with the same
store. -/
def profileParam (k₀ : KernelData) : Param KernelData where
  I k := R k₀ k
  G l p a := ∃ (s : KernelState) (mode : Memory_Access_Type) (pf : Bool) (p0 : Address_Translation),
    R k₀ s.external ∧ Machine.Platform.access mode = .write ∧
    (Machine.Platform.translate l mode pf).run s = (.ok p0, a) ∧
    ∀ (size : Int) (value : Bits size), pstore p size value = pstore p0 size value
  retag := by
    rintro l p m a ⟨s, mode, pf, p0, hR, hw, ht, hp⟩
    exact ⟨s, mode, pf, p0, hR, hw, ht, fun size value =>
      (pstore_retag p m size value).trans (hp size value)⟩

variable {R}

/-- The store law: a store through a granted record of the store's byte count keeps `R k₀`. -/
theorem profile_write (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (store : TranslatedStore R)
    (k₀ : KernelData) (l p : Address_Translation) (size : Int) (value : Bits size)
    (a : KernelState) (g : (profileParam R k₀).G l p a) (count : Counted l size)
    (ia : (profileParam R k₀).I a.external) :
    (profileParam R k₀).I ((pstore p size value) a).2.external := by
  obtain ⟨s, mode, pf, p0, hR, hw, ht, hp⟩ := g
  obtain ⟨hn, h8⟩ := count
  rw [hp size value]
  by_cases h0 : 0 ≤ size
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    refine trans hR (store 0 hw ht (n := n) (by omega) (by rw [hn]; omega) value
      (r := ((pstore p0 n value) a).1) (u := ((pstore p0 n value) a).2) rfl)
  · rw [pstore_negative p0 value h0 a]
    exact ia

/-- The grant law: a write translation grants its result. -/
theorem profile_grant (k₀ : KernelData) (present : Bool) (l : Address_Translation) (a : KernelState)
    (p : Address_Translation) (a' : KernelState) (ia : (profileParam R k₀).I a.external)
    (run : (Machine.Platform.translate l Memory_Access_Type.Memory_Write present) a = (.ok p, a')) :
    (profileParam R k₀).G l p a' :=
  ⟨a, .Memory_Write, present, p, ia, rfl, run, fun _ _ => rfl⟩

/-- The unimplemented-feature marker leaves the processor alone. -/
theorem profile_unimplemented_stays : UnimplementedStays KernelData := by
  intro name c f a v a' run
  have e : (Unimplemented_Feature (σ := KernelData) name c f) a =
      (((Unimplemented_Feature.Binding.call (σ := KernelData) name c f) a).1.mapError
        X86.Runtime.Error.widen, ((Unimplemented_Feature.Binding.call (σ := KernelData) name c f) a).2) := rfl
  have same : ((Unimplemented_Feature.Binding.call (σ := KernelData) name c f) a).2 = a := by
    dsimp only [Unimplemented_Feature.Binding.call]
    split <;> rfl
  rw [e, same] at run
  exact (congrArg Prod.snd run).symm

/-- The port read of the platform fails. -/
theorem profile_portRead_fails (port : Bits 32) (size : Int) (a : KernelState) (v : Bits size)
    (a' : KernelState) :
    (letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
     (IO_Read (σ := KernelData) port size) a) ≠ (.ok v, a') := by
  intro run
  letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
  change (IO_Read (σ := KernelData) port size) a = (.ok v, a') at run
  unfold IO_Read at run
  rw [run_bind] at run
  rcases h : (X86.Runtime.assert (decide (0 ≤ size)) : SpecM X86.Exception KernelState Unit) a with ⟨r, b⟩
  rw [h] at run
  cases r with
  | error e => cases run
  | ok u => cases run

/-- The laws of event delivery on the diagonal of `R k₀`. -/
theorem deliveryLaws (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (trap : ∀ (k : KernelData) (tid : Tid) (t : Task) (trap : Trap), k.current = some tid →
      k.task? tid = some t → t.phase = .user → R k (k.setTask tid {t with phase := .trapped trap}))
    (k₀ : KernelData) : DeliveryLaws (fun a b => a = b ∧ (profileParam R k₀).I a) where
  current h := h.1 ▸ rfl
  phase h _ := h.1 ▸ rfl
  fault h _ := h.1 ▸ rfl
  trap := by
    rintro x y tid xt yt ⟨rfl, hI⟩ hc hx hy hu _ tr
    rw [hx] at hy
    cases hy
    exact ⟨rfl, trans hI (trap x tid xt tr hc hx hu)⟩

section Profile

set_option Elab.async false
#gmpair_store LinuxUserProofs.Generated.SF

/-- The store frame of the generated step under the profile's hooks. -/
theorem profile_step_store (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (trap : ∀ (k : KernelData) (tid : Tid) (t : Task) (trap : Trap), k.current = some tid →
      k.task? tid = some t → t.phase = .user → R k (k.setTask tid {t with phase := .trapped trap}))
    (store : TranslatedStore R) (k₀ : KernelData) (tsc : BitVec 64) (present : Bool) :
    XFrame.PRel (profileParam R k₀).I ⟨false, false, false⟩ ⟨false, false, true⟩
      (profileSource Machine.Profile.platform tsc present) := by
  gmpair_apply SF.X86.Helpers.Step
  case h_X86_Helpers_Handle_Vectored_Event_Semantics_call =>
    exact fun ev v err ip => srel_of_rel (deliver_rel (deliveryLaws trans trap k₀) ev v err ip)
  case h_X86_Helpers_Unimplemented_Feature_Binding_call =>
    exact fun name c fuzz => srel_of_rel (unimplemented_rel name c fuzz)
  case h_X86_Helpers_Unimplemented_Feature_Binding_call__stays => exact profile_unimplemented_stays
  case h_X86_Helpers_IO_Read_Binding_call__stays =>
    exact fun port size a v a' run => absurd run (profile_portRead_fails port size a v a')
  case h_X86_Helpers_Physical_Mem_Write_Binding_call__write => exact profile_write trans store k₀
  case h_X86_Helpers_Translate_Linear_To_Physical_Semantics_call__grant =>
    exact profile_grant k₀ present
  all_goals gmpair_hook

/-- The store frame of the generated `FXSAVE` under the platform's bindings and translation. -/
theorem profile_fxsave_store (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (store : TranslatedStore R)
    (k₀ : KernelData) (segment : Segment) (address : BitVec 64) :
    letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
    letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
    XFrame.SRel (profileParam R k₀).I ⟨false, false, false⟩ ⟨false, false, true⟩
      (X86.Instructions.Operations.FXSAVE true segment address 64) := by
  letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  gmpair_apply SF.X86.Instructions.Operations.FXSAVE
  case h_X86_Helpers_Unimplemented_Feature_Binding_call =>
    exact fun name c fuzz => srel_of_rel (unimplemented_rel name c fuzz)
  case h_X86_Helpers_Unimplemented_Feature_Binding_call__stays => exact profile_unimplemented_stays
  case h_X86_Helpers_Physical_Mem_Write_Binding_call__write => exact profile_write trans store k₀
  case h_X86_Helpers_Translate_Linear_To_Physical_Semantics_call__grant =>
    exact profile_grant k₀ true
  all_goals gmpair_hook

#gmpair_frame_off

end Profile

/-- **The generated step relates its kernel data by `R`.** -/
theorem generated_step_relation (refl : ∀ k, R k k) (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (trap : ∀ (k : KernelData) (tid : Tid) (t : Task) (trap : Trap), k.current = some tid →
      k.task? tid = some t → t.phase = .user → R k (k.setTask tid {t with phase := .trapped trap}))
    (store : TranslatedStore R) (s u : KernelState) (tsc : BitVec 64) (fault : Bool)
    (h : (letI : X86.Machine.Bindings := attemptBindings Machine.Profile.platform tsc
      X86.Machine.step s (Attempt.translation fault) Attempt.delivery) = some (.next u)) :
    R s.external u.external := by
  rw [model_step_eq] at h
  have hp := profile_step_store trans trap store s.external tsc fault ⟨false, false, false⟩ s
    (Flags.le_refl _) ⟨refl _, fun h => nomatch h⟩
  change Option.map _ (profileSource Machine.Profile.platform tsc fault s) = _ at h
  rcases hx : profileSource Machine.Profile.platform tsc fault s with _ | ⟨r, u'⟩
  · rw [hx] at h
    cases h
  · rw [hx] at h hp
    rcases r with e | ⟨⟩
    · cases e <;> cases h
    · cases h
      exact hp.1

/-- **The generated `FXSAVE` relates its kernel data by `R`**, whatever its outcome. -/
theorem fxsave_relation (refl : ∀ k, R k k) (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (store : TranslatedStore R) (s u : KernelState) (address : BitVec 64)
    (r : Except (X86.Runtime.Error X86.Exception) Unit)
    (h : (letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
      letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
      (X86.Instructions.Operations.FXSAVE true s.DS address 64).run s) = (r, u)) :
    R s.external u.external := by
  letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  have post := profile_fxsave_store trans store s.external s.DS address Flags.none s
    (Flags.none_le _) ⟨refl _, fun h => nomatch h⟩
  have h' : X86.Instructions.Operations.FXSAVE true s.DS address 64 s = (r, u) := h
  rw [h'] at post
  exact post.1

/-- A successful save of a signal frame's FP area relates its kernel data by `R`. -/
theorem saveFpArea_relation (refl : ∀ k, R k k) (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (store : TranslatedStore R) {s u : KernelState} {address : BitVec 64}
    (h : Signal.Frame.saveFpArea Machine.Profile.platform s address = .ok u) :
    R s.external u.external := by
  letI : X86.Machine.Bindings := Machine.Profile.platform.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  unfold Signal.Frame.saveFpArea at h
  rcases ran : (X86.Instructions.Operations.FXSAVE true s.DS address 64).run s with ⟨result, after⟩
  rw [ran] at h
  cases result with
  | ok v =>
    cases h
    exact fxsave_relation refl trans store s _ address (.ok v) ran
  | error reason => cases reason <;> cases h

end LinuxUserProofs.Generated.Store
