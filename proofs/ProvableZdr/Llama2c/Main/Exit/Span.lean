import ProvableZdr.Llama2c.Main.Exit.FunctionCheck

namespace ProvableZdr.Llama2c.Main.Exit
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- A counted shutdown path between two specified native states. -/
def Span (bound : Nat) (t u : Thread KernelData) : Prop :=
  ∃ n ≤ bound, ShutdownWalk (· = u) n t

namespace Span

theorem refl (t : Thread KernelData) : Span 0 t t := ⟨0,Nat.le_refl _,.stop rfl⟩

theorem mono {t u a b} (s : Span a t u) (le : a ≤ b) : Span b t u := by
  obtain ⟨n,limit,walk⟩ := s
  exact ⟨n,Nat.le_trans limit le,walk⟩

theorem trans {t u v a b} (s : Span a t u) (r : Span b u v) : Span (a+b) t v := by
  obtain ⟨i,hi,first⟩ := s
  obtain ⟨j,hj,walk⟩ := first.extend (cap:=b) (fun _ eq => eq ▸ r)
  exact ⟨j,by omega,walk⟩

theorem withTail {endAt k a t u} (s : Span a t u) (r : ShutdownWalk endAt k u) :
    ∃ i ≤ a, ShutdownWalk endAt (k+i) t := by
  obtain ⟨n,limit,walk⟩ := s
  refine ⟨n,limit,?_⟩
  clear limit
  induction walk with
  | stop eq => exact eq ▸ r
  | move clean loc step stores _ ih => exact .move clean loc step stores ih

/-- A native span can be replayed above an arbitrary outer caller stack. -/
theorem append {a t u} (s : Span a t u) (outer : List (Frame KernelData)) :
    Span a (t.withStack (t.stack++outer)) (u.withStack (u.stack++outer)) := by
  obtain ⟨n,limit,walk⟩ := s
  refine ⟨n,limit,?_⟩
  clear limit
  induction walk with
  | stop eq => cases eq; exact .stop rfl
  | move clean loc step stores _ ih => exact .move clean loc (Thread.step_append_next step outer) stores ih

end Span

/-- Static facts for a single linked block, including its physical instruction
    range. Callers keep the actual thread, operands and stack in each span. -/
structure CheckedBlock (f : Sym) (b : Nat) (body : Body KernelData) : Prop where
  local_ : ExpiryLocal code body
  stores : Guarded body
  pc : ∀ {F}, image.func f = some F → ∀ t : Thread KernelData, t.fn = f → t.label = b →
    t.index < (F.counts b).length → OrdinaryPC t

theorem linkedBlock {f b e body} (entry : image.entry f = some e) (loc : ExpiryLocal code body)
    (stores : Guarded body)
    (decodes : ∀ i : Fin (e.func.counts b).length, let p := e.place.pc e.fn.code (e.fn.code.firsts.get b+i)
      0x401000 ≤ p.toNat ∧ p.toNat+shutdownWidth p ≤ 0x401000+69718 ∧ shutdownDecode p = true ∧ outsideSites p = true) :
    CheckedBlock f b body := by
  refine ⟨loc,stores,?_⟩
  intro F found t fn label index
  cases Option.some.inj ((Image.func_of_entry entry).symm.trans found)
  obtain ⟨lo,hi,decode,away⟩ := decodes ⟨t.index,index⟩
  refine ⟨_,?_,lo,hi,decode,.inl away⟩
  change (image.entry t.fn).map _ = _
  rw [fn,entry,label]; rfl

theorem CheckedBlock.span {f b body F bound} (c : CheckedBlock f b body) (found : image.func f = some F)
    {v m rs t} (steps : StepsLe image bound ⟨f,b,0,⟨v,body,m⟩,rs⟩ t)
    (limit : bound ≤ (F.counts b).length) : Span bound ⟨f,b,0,⟨v,body,m⟩,rs⟩ t := by
  obtain ⟨n,le,steps⟩ := steps
  refine ⟨n,le,?_⟩
  have path := prependBlock (k:=0) steps found (by change 0+n ≤ _; simpa only [Nat.zero_add] using Nat.le_trans le limit) c.local_ c.stores (by
    intro w fn label _ ix
    exact c.pc found w fn label (Nat.lt_of_lt_of_le (by simpa only [Nat.zero_add] using ix) (Nat.le_trans le limit))) (.stop (endAt:=(·=t)) rfl)
  simpa only [Nat.zero_add] using path

theorem CheckedBlock.edge {f b body F} (c : CheckedBlock f b body) (found : image.func f = some F)
    {v m rs t} (positive : 0 < (F.counts b).length)
    (step : Thread.blockStep image ⟨f,b,0,⟨v,body,m⟩,rs⟩ = .next t) :
    Span (F.counts b).length ⟨f,b,0,⟨v,body,m⟩,rs⟩ t := by
  apply c.span found _ (Nat.le_refl _)
  exact StepsLe.blockAt found step (by change max 1 ((F.counts b).length - 0) ≤ _; omega)

end ProvableZdr.Llama2c.Main.Exit
