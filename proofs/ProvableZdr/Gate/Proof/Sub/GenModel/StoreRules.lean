import LinuxUserProofs.Generated.XFrameRules
import X86.Helpers.Physical_Mem_Write
import X86.Helpers.Translate_Linear_To_Physical
import X86.Helpers.Create_Linear_Address
import X86.Helpers.Create_Logical_Address
import X86.Helpers.Translate_Logical_To_Linear
import X86.Helpers.Unimplemented_Feature
import X86.Helpers.IO_Read

/-!
# Store frames of generated computations

For the inode frame of a generated step: a predicate `I` of the external state that a physical
store keeps only when its target record came from a write translation. The external-frame rules
(`XFrameRules.lean`) cover everything except the store, whose law cannot hold for an arbitrary
record. So the frame carries a grant `G l p a`: at processor `a`, the record `p` is what the write
translation of the linear record `l` returned. The translation hook grants it (`GrantLaw`), and the
store wrapper keeps `I` under a grant for a record of the store's byte count (`WriteLaw`).

Between a write translation and its store the generated code only retags the record's memory type
(`retag`), calls `Unimplemented_Feature` or reads a port; the last two leave the processor alone
when they succeed (`Stays`). The byte count of the linear record comes from
`Create_Linear_Address` or `Create_Logical_Address` (`Counted`), and `Translate_Logical_To_Linear`
keeps it.
-/

namespace LinuxUserProofs.Generated.Store

open X86 X86.Runtime X86.Helpers LinuxUserProofs.Generated

variable {σ ε α β : Type}

/-- The record with the memory type of its first fragment replaced. -/
def retag (p : Address_Translation) (m : Memory_Type) : Address_Translation :=
  { p with translation1 := { p.translation1 with memory_type := m } }

/-- The frame's predicate of the external state and its grant. -/
structure Param (σ : Type) where
  /-- What every generated computation keeps. -/
  I : σ → Prop
  /-- `G l p a`: at `a`, `p` is the write translation of `l`. -/
  G : Address_Translation → Address_Translation → X86.State σ → Prop
  /-- A grant does not depend on the memory type of the record's first fragment. -/
  retag : ∀ l p m a, G l p a → G l (Store.retag p m) a

/-- The linear record `l` covers the bytes of a `size`-bit access. -/
def Counted (l : Address_Translation) (size : Int) : Prop :=
  l.num_bytes = size / 8 ∧ size % 8 = 0

/-- The computation keeps `I`, whether it succeeds or fails. -/
def Keeps (I : σ → Prop) (x : M ε σ α) : Prop :=
  ∀ a, I a.external → I (x a).2.external

/-- The computation keeps `I` from a processor that holds the grant of `p` for `l`. -/
def GKeeps (P : Param σ) (l p : Address_Translation) (x : M ε σ α) : Prop :=
  ∀ a, P.G l p a → P.I a.external → P.I (x a).2.external

/-- Every value the computation returns satisfies `Q`. -/
def Res (x : M ε σ α) (Q : α → Prop) : Prop :=
  ∀ a v a', x a = (.ok v, a') → Q v

/-- A successful run leaves the processor alone. -/
def Stays (x : M ε σ α) : Prop :=
  ∀ a v a', x a = (.ok v, a') → a' = a

/-- The translation hook grants what a write translation returns. -/
def GrantLaw (P : Param σ) [Translate_Linear_To_Physical.Semantics σ] : Prop :=
  ∀ (l : Address_Translation) (a : X86.State σ) (p : Address_Translation) (a' : X86.State σ),
    P.I a.external →
    (Translate_Linear_To_Physical.interpreted (σ := σ) l Memory_Access_Type.Memory_Write) a = (.ok p, a') →
    P.G l p a'

/-- The store wrapper keeps `I` under a grant for a record of the store's byte count. -/
def WriteLaw (P : Param σ) [Physical_Mem_Write.Binding σ] : Prop :=
  ∀ (l p : Address_Translation) (size : Int) (value : Bits size) (a : X86.State σ),
    P.G l p a → Counted l size → P.I a.external →
    P.I ((Physical_Mem_Write (σ := σ) p size value) a).2.external

/-- A successful `Unimplemented_Feature` leaves the processor alone. -/
def UnimplementedStays (σ : Type) [Unimplemented_Feature.Binding σ] : Prop :=
  ∀ (name : String) (c f : Bool), Stays (Unimplemented_Feature (σ := σ) name c f)

/-- A successful port read leaves the processor alone. -/
def PortReadStays (σ : Type) [IO_Read.Binding σ] : Prop :=
  ∀ (port : Bits 32) (size : Int), Stays (IO_Read (σ := σ) port size)

/-! ## Between the external frame and `Keeps` -/

theorem keeps_of_srel {I : σ → Prop} {r t : Flags} {x : M ε σ α} (h : XFrame.SRel I r t x)
    (hr : r.user = false) : Keeps I x := by
  intro a ia
  have le : Flags.le r ⟨true, true, false⟩ :=
    ⟨fun _ => rfl, fun _ => rfl, fun hu => by rw [hr] at hu; cases hu⟩
  exact (h ⟨true, true, false⟩ a le ⟨ia, fun hu => nomatch hu⟩).1

theorem srel_of_keeps {I : σ → Prop} {x : M ε σ α} (h : Keeps I x) :
    XFrame.SRel I Flags.none ⟨false, false, true⟩ x := by
  intro F a _ inv
  refine ⟨h a inv.1, fun hu => ?_⟩
  exfalso
  revert hu
  generalize (x a).1 = res
  cases res <;> simp [okF, Flags.union, Flags.err]

/-! ## `Keeps` through a store site -/

theorem keeps_bind {I : σ → Prop} {x : M ε σ α} {k : α → M ε σ β} (hx : Keeps I x)
    (hk : ∀ v, Keeps I (k v)) : Keeps I (x >>= k) := by
  intro a ia
  have h1 := hx a ia
  rw [run_bind]
  rcases hxa : x a with ⟨r, a'⟩
  rw [hxa] at h1
  cases r with
  | error e => exact h1
  | ok v => exact hk v a' h1

/-- A bind whose continuation uses a fact about the bound value. -/
theorem keeps_bind_val {I : σ → Prop} {x : M ε σ α} {k : α → M ε σ β} {Q : α → Prop}
    (hx : Keeps I x) (hv : Res x Q) (hk : ∀ v, Q v → Keeps I (k v)) : Keeps I (x >>= k) := by
  intro a ia
  have h1 := hx a ia
  rw [run_bind]
  rcases hxa : x a with ⟨r, a'⟩
  rw [hxa] at h1
  cases r with
  | error e => exact h1
  | ok v => exact hk v (hv a v a' hxa) a' h1

theorem keeps_get_bind {I : σ → Prop} {k : X86.State σ → M ε σ β} (hk : ∀ a, Keeps I (k a)) :
    Keeps I ((get : M ε σ (X86.State σ)) >>= k) := by
  intro a ia
  have run : ((get : M ε σ (X86.State σ)) >>= k) a = k a a := by rw [run_bind]; rfl
  rw [run]
  exact hk a a ia

theorem keeps_ite {I : σ → Prop} {c : Prop} [inst : Decidable c] {x y : M ε σ α} (hx : Keeps I x)
    (hy : Keeps I y) : Keeps I (if c then x else y) := by
  split <;> assumption

/-! ## The translation and what follows it -/

/-- A write translation: what follows it runs with the grant. -/
theorem grant_bind {P : Param σ} {l : Address_Translation} {x : M ε σ Address_Translation}
    {k : Address_Translation → M ε σ β} (hx : Keeps P.I x)
    (hg : ∀ (a : X86.State σ) (p : Address_Translation) (a' : X86.State σ),
      P.I a.external → x a = (.ok p, a') → P.G l p a')
    (hk : ∀ p, GKeeps P l p (k p)) : Keeps P.I (x >>= k) := by
  intro a ia
  have h1 := hx a ia
  rw [run_bind]
  rcases hxa : x a with ⟨r, a'⟩
  rw [hxa] at h1
  cases r with
  | error e => exact h1
  | ok p => exact hk p a' (hg a p a' ia hxa) h1

/-- A computation that leaves the processor alone keeps the grant. -/
theorem gkeeps_stays_bind {P : Param σ} {l p : Address_Translation} {x : M ε σ α}
    {k : α → M ε σ β} (hx : Keeps P.I x) (hs : Stays x) (hk : ∀ v, GKeeps P l p (k v)) :
    GKeeps P l p (x >>= k) := by
  intro a ga ia
  have h1 := hx a ia
  rw [run_bind]
  rcases hxa : x a with ⟨r, a'⟩
  rw [hxa] at h1
  cases r with
  | error e => exact h1
  | ok v =>
    have same : a' = a := hs a v a' hxa
    subst same
    exact hk v _ ga ia

/-- After the store the grant is not needed. -/
theorem gkeeps_bind_keeps {P : Param σ} {l p : Address_Translation} {x : M ε σ α}
    {k : α → M ε σ β} (hx : GKeeps P l p x) (hk : ∀ v, Keeps P.I (k v)) :
    GKeeps P l p (x >>= k) := by
  intro a ga ia
  have h1 := hx a ga ia
  rw [run_bind]
  rcases hxa : x a with ⟨r, a'⟩
  rw [hxa] at h1
  cases r with
  | error e => exact h1
  | ok v => exact hk v a' h1

theorem gkeeps_ite {P : Param σ} {l p : Address_Translation} {c : Prop} [inst : Decidable c]
    {x y : M ε σ α} (hx : GKeeps P l p x) (hy : GKeeps P l p y) :
    GKeeps P l p (if c then x else y) := by
  split <;> assumption

/-- The store of the granted record. -/
theorem gkeeps_write [wr : Physical_Mem_Write.Binding σ] {P : Param σ} {l p : Address_Translation}
    {size : Int} (value : Bits size) (hw : WriteLaw P) (hc : Counted l size) :
    GKeeps P l p (@Physical_Mem_Write σ wr p size value) :=
  fun a ga ia => hw l p size value a ga hc ia

/-- The store of the granted record with another memory type. -/
theorem gkeeps_write_retag [wr : Physical_Mem_Write.Binding σ] {P : Param σ}
    {l p : Address_Translation} {size : Int} (value : Bits size) (m : Memory_Type)
    (hw : WriteLaw P) (hc : Counted l size) :
    GKeeps P l p (@Physical_Mem_Write σ wr (retag p m) size value) :=
  fun a ga ia => hw l (retag p m) size value a (P.retag l p m a ga) hc ia

/-! ## Values -/

theorem res_bind {x : M ε σ α} {k : α → M ε σ β} {Q : β → Prop} (hk : ∀ v, Res (k v) Q) :
    Res (x >>= k) Q := by
  intro a v a' run
  rw [run_bind] at run
  rcases hxa : x a with ⟨r, b⟩
  rw [hxa] at run
  cases r with
  | error e => cases run
  | ok w => exact hk w b v a' run

theorem res_bind_val {x : M ε σ α} {k : α → M ε σ β} {Q0 : α → Prop} {Q : β → Prop}
    (hx : Res x Q0) (hk : ∀ v, Q0 v → Res (k v) Q) : Res (x >>= k) Q := by
  intro a v a' run
  rw [run_bind] at run
  rcases hxa : x a with ⟨r, b⟩
  rw [hxa] at run
  cases r with
  | error e => cases run
  | ok w => exact hk w (hx a w b hxa) b v a' run

theorem res_pure {v : α} {Q : α → Prop} (h : Q v) : Res (pure v : M ε σ α) Q := by
  intro a w a' run
  cases run
  exact h

theorem res_ite {c : Prop} [inst : Decidable c] {x y : M ε σ α} {Q : α → Prop} (hx : Res x Q)
    (hy : Res y Q) : Res (if c then x else y) Q := by
  split <;> assumption

theorem res_assert_bind {c : Bool} {k : Unit → M ε σ β} {Q : β → Prop}
    (hk : c = true → Res (k ()) Q) : Res ((Runtime.assert c : M ε σ Unit) >>= k) Q := by
  intro a v a' run
  rw [run_bind] at run
  cases c with
  | false => cases run
  | true => exact hk rfl a v a' run

theorem res_positive_divide (left right : Int) :
    Res (Std.Integer.Positive_Divide left right : M ε σ Int) (fun v => v = left / right) := by
  unfold Std.Integer.Positive_Divide
  exact res_assert_bind fun _ => res_pure rfl

theorem res_positive_remainder (left right : Int) :
    Res (Std.Integer.Positive_Remainder left right : M ε σ Int) (fun v => v = left % right) := by
  unfold Std.Integer.Positive_Remainder
  exact res_assert_bind fun _ => res_pure rfl

/-- Walk a value goal `Res x Q` whose result does not depend on the bound values: through binds,
branches and local definitions to the returned values, which `t` proves to satisfy `Q`. -/
syntax "res_walk" " with " tacticSeq : tactic

macro_rules
  | `(tactic| res_walk with $t) => `(tactic|
    repeat' first
      | (apply res_pure; ($t))
      | (apply res_bind; intro _)
      | (apply res_ite)
      | (show Res _ _; dsimp only)
      | split
      | (intro _))

/-! ## Byte counts -/

theorem res_create_linear_address (linear_address : Bits 64) (size : Int) :
    Res (Create_Linear_Address (σ := σ) linear_address size) (fun v => Counted v size) := by
  unfold Create_Linear_Address
  refine res_bind_val (res_positive_remainder size 8) fun rem hrem => ?_
  refine res_assert_bind fun hz => ?_
  refine res_bind_val (res_positive_divide size 8) fun n hn => ?_
  res_walk with exact ⟨hn, by subst hrem; simpa using hz⟩

theorem res_create_logical_address (segment : Segment) (offset : Bits 64) (size : Int) :
    Res (Create_Logical_Address (σ := σ) segment offset size) (fun v => Counted v size) := by
  unfold Create_Logical_Address
  refine res_assert_bind fun _ => ?_
  refine res_bind_val (res_positive_remainder size 8) fun rem hrem => ?_
  refine res_assert_bind fun hz => ?_
  refine res_bind_val (res_positive_divide size 8) fun n hn => ?_
  res_walk with exact ⟨hn, by subst hrem; simpa using hz⟩

/-- A record counted like one whose byte count it has. -/
theorem Counted.of_eq {l l0 : Address_Translation} {size : Int} (h : l.num_bytes = l0.num_bytes)
    (h0 : Counted l0 size) : Counted l size :=
  ⟨h.trans h0.1, h0.2⟩

end LinuxUserProofs.Generated.Store
