import ProvableZdr.Llama2c.MapWeights.Walk

/-! # Weight contents carried to the mapper's return

`Content p g F C m`: the content `C` holds at `m` and depends only on the bytes of the
footprint `F`, each piece of which lies in the weights object or in a granted allocation.
Both kinds survive the later malloc calls (`Content.call`). Later stores keep `C` when
they miss `F` (`Content.stores`). -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward

/-- `C` reads only the bytes of `F`. -/
def Stable (F : List Range) (C : KernelData → Prop) : Prop := ∀ m m', C m → BytesKept m m' F → C m'

theorem Stable.and {F G : List Range} {C D : KernelData → Prop} (h : Stable F C) (k : Stable G D) :
    Stable (F++G) (fun m => C m ∧ D m) :=
  fun m m' c kept => ⟨h m m' c.1 (keptMono kept (fun x hx => List.mem_append_left _ hx)),
    k m m' c.2 (keptMono kept (fun x hx => List.mem_append_right _ hx))⟩

theorem stableLoad (b : BitVec 64) (n off bits : Nat) (val : BitVec bits) (fits : off+bits/8≤n) :
    Stable [(b,n)] (fun m => memLoad m (b+BitVec.ofNat 64 off) bits=val) :=
  fun _ _ c kept => (keptLoad kept List.mem_cons_self fits).trans c

/-- A byte range inside a kept range is kept. -/
theorem keptCover {m m' : KernelData} {A F : List Range} (h : BytesKept m m' A)
    (low : ∀ a∈A, a.1.toNat+a.2≤Memory.userLimit) (cover : ∀ x∈F, ∃ a∈A, Within x a) : BytesKept m m' F := by
  intro x hx i hi
  obtain ⟨a,ha,lo,up⟩ := cover x hx
  have bound := low a ha
  have e : x.1+BitVec.ofNat 64 i=a.1+BitVec.ofNat 64 (x.1.toNat-a.1.toNat+i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (n:=x.2) (by omega) hi,toNat_add_ofNat (n:=a.2) bound (by omega)]; omega
  rw [e]; exact h a ha _ (by omega)

/-- A footprint the mapper's malloc calls retain. -/
def Retained (p : Plan) (g : List Grant) (x : Range) : Prop :=
  Within x (frameRange p) ∨ Within x (objRange p) ∨ ∃ e∈g, Within x (e.ptr,e.alloc.bytes)

def Content (p : Plan) (g : List Grant) (F : List Range) (C : KernelData → Prop) (m : KernelData) : Prop :=
  C m ∧ Stable F C ∧ ∀ x∈F, Retained p g x

theorem Content.nil (p : Plan) (g : List Grant) (m : KernelData) : Content p g [] (fun _ => True) m :=
  ⟨trivial,fun _ _ _ _ => trivial,fun _ h => nomatch h⟩

theorem Content.add {p g F G C D m} (h : Content p g F C m) (d : D m) (sd : Stable G D)
    (kept : ∀ x∈G, Retained p g x) : Content p g (F++G) (fun m => C m ∧ D m) m :=
  ⟨⟨h.1,d⟩,h.2.1.and sd,fun x hx => (List.mem_append.mp hx).elim (h.2.2 x) (kept x)⟩

theorem Content.holds {p g F C m} (h : Content p g F C m) : C m := h.1

/-- Content survives any byte frame of its footprint. -/
theorem Content.keep {p g F C m m'} (h : Content p g F C m) (kept : BytesKept m m' F) : Content p g F C m' :=
  ⟨h.2.1 m m' h.1 kept,h.2.1,h.2.2⟩

theorem Content.grow {p g F C m} (h : Content p g F C m) (e : Grant) : Content p (g++[e]) F C m :=
  ⟨h.1,h.2.1,fun x hx => (h.2.2 x hx).imp id (Or.imp id (fun ⟨d,hd,w⟩ => ⟨d,List.mem_append_left _ hd,w⟩))⟩

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (lv : Live p g H m)
include r lv
set_option linter.unusedSectionVars false

theorem Live.objBound : (word p.outer.args 7).toNat+104≤Memory.userLimit :=
  (RunState.safeWithin lv.heap r.objectInFrame).1

theorem Live.frameBound : (p.outer.rsp-136).toNat+136≤Memory.userLimit :=
  (RunState.safeWithin lv.heap r.frameWithin).1

theorem Live.retainedBound {x : Range} (hx : Retained p g x) : x.1.toNat+x.2≤Memory.userLimit := by
  rcases hx with h|h|⟨e,he,sub⟩
  · have b := lv.frameBound r; unfold Within at h; dsimp only at h; omega
  · have b := lv.objBound r; unfold Within at h; dsimp only at h; omega
  · have b := lv.allocBound r (lv.owns r he); unfold Within at sub; dsimp only at sub b; omega

/-- **Content survives an internal malloc call** made from the store `m`. -/
theorem Content.call {F C} (h : Content p g F C m) {o : Out} {e : Grant}
    (keptCall : BytesKept m o.store (callKeep p)) (keptAllocs : BytesKept m o.store H.allocs) :
    Content p (g++[e]) F C o.store := by
  have obj : BytesKept m o.store [objRange p] := keptMono keptCall (fun x hx => by
    obtain rfl := List.mem_singleton.mp hx; simp [callKeep])
  have frame : BytesKept m o.store [frameRange p] := keptMono keptCall (fun x hx => by
    obtain rfl := List.mem_singleton.mp hx; simp [callKeep])
  have kept : BytesKept m o.store F := by
    intro x hx i hi
    rcases h.2.2 x hx with sub|sub|⟨d,hd,sub⟩
    · exact keptCover frame (fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact lv.frameBound r)
        (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact ⟨_,List.mem_cons_self,sub⟩) x List.mem_cons_self i hi
    · exact keptCover obj (fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact lv.objBound r)
        (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact ⟨_,List.mem_cons_self,sub⟩) x List.mem_cons_self i hi
    · exact keptCover keptAllocs (fun a ha => lv.allocBound r ha)
        (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact ⟨_,lv.owns r hd,sub⟩) x List.mem_cons_self i hi
  exact (h.keep kept).grow e

/-- **Content survives stores apart from its footprint.** -/
theorem Content.stores {F C} (h : Content p g F C m) {m' : KernelData} {W : List Range} (fr : KeptBytes m m' W)
    (pieces : ∀ x∈W, Piece p g x) (apart : ∀ x∈F, ∀ w∈W, NumDisjoint x w) : Content p g F C m' :=
  h.keep (keptApart fr lv.heap.window.injective (fun x hx => lv.retainedBound r (h.2.2 x hx))
    (fun w hw => lv.pieceBound r (pieces w hw)) apart)

end

end ProvableZdr.Llama2c.MapWeights
