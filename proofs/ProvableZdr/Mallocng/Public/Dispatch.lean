import ProvableZdr.Mallocng.Malloc.OrdinaryClass
import ProvableZdr.Mallocng.Malloc.OversizePost

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe ExecWithin savedControls)
open AllocSlot (saved parentClass)

def baseClass (n : Nat) := parentClass ((n+3)/16)

structure PublicRegs (c : HeapCall) (v : Regs) : Prop where
  req : word v 5 = word c.call.args 7
  sp : word v 4 = c.call.rsp-72
  ctl : savedControls v = savedControls c.call.args
  df : v[22] = c.call.args[22]

theorem PublicRegs.kept {c v w} (h : PublicRegs c v) (k : ClassKeeps v w) : PublicRegs c w :=
  ⟨k.2.1.trans h.req,k.1.trans h.sp,k.2.2.2.trans h.ctl,k.2.2.1.trans h.df⟩

structure ClassRegs (c : HeapCall) (sc : Nat) (v : Regs) : Prop extends PublicRegs c v where
  lock : word v 14 = mallocLockAddr
  context : word v 13 = ctxAddr
  classArg : word v 2 = BitVec.ofNat 64 sc

def BaseAvailable (c : HeapCall) : Prop :=
  ∃ g ∈ c.H.metas, g.sc = baseClass (word c.call.args 7).toNat ∧ c.H.active g.sc = g.addr ∧ g.avail ≠ 0

inductive ClassSite (c : HeapCall) : Thread KernelData → Prop
  | slow (sc v) (chosen : ChosenClass (word c.call.args 7).toNat sc) (regs : ClassRegs c sc v) :
    ClassSite c (blk 18 Fn.__libc_malloc_impl.b18 v (saved c.call) [])
  | head (g : Meta) (v) (member : g ∈ c.H.metas) (chosen : ChosenClass (word c.call.args 7).toNat g.sc)
      (regs : ClassRegs c g.sc v) (ptr : word v 15 = g.addr) :
    ClassSite c (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) [])

/-- A-hole: empty-head promotion. This is the path from block 10 to the call or mask test. -/
def Promote : Prop := ∀ (c : HeapCall) (v : Regs), HeapPre c c.call.args c.call.mem →
  let n := (word c.call.args 7).toNat
  let sc := baseClass n
  n < mmapThreshold → c.H.active sc = 0 → ClassRegs c sc v → word v 3 = BitVec.ofNat 64 sc →
  word v 15 = 0 → ∃ t, StepsLe image 64 (blk 10 Fn.__libc_malloc_impl.b10 v (saved c.call) []) t ∧ ClassSite c t

theorem zero_mask {c v g} (hp : HeapPre c c.call.args c.call.mem) (member : g ∈ c.H.metas)
    (regs : ClassRegs c g.sc v) (ptr : word v 15 = g.addr) (zero : g.avail = 0) :
    ∃ w, StepsLe image 8 (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) [])
      (blk 18 Fn.__libc_malloc_impl.b18 w (saved c.call) []) ∧ ClassRegs c g.sc w := by
  have f : MetaFacts (saved c.call) g := MetaFacts.of_fields fun field hf => (saved_inv hp).2.1.fields field (HeapState.mem_fields_meta member hf)
  have run := Fn.__libc_malloc_impl.b46_eval image.code (saved c.call) place___libc_malloc_impl v
  unfold word at ptr
  simp only [ptr,f.avail.1,f.avail.2,zero] at run
  have zflag : (andFlags (-(0 : BitVec 32) &&& 0)).ZF.getD false = true := rfl
  have step : ∃ w, (blk 46 Fn.__libc_malloc_impl.b46 v (saved c.call) []).blockStep image =
      .next (blk 18 Fn.__libc_malloc_impl.b18 w (saved c.call) []) ∧ ClassRegs c g.sc w := by
    rw [Thread.blockStep_enter func_malloc,run]
    simp only [zflag,↓reduceIte]
    refine ⟨?_,?jump,?out⟩
    case jump => malloc_jump
    case out => exact ⟨⟨regs.req,regs.sp,regs.ctl,regs.df⟩,regs.lock,regs.context,regs.classArg⟩
  obtain ⟨w,j,hw⟩ := step
  exact ⟨w,StepsLe.blockAt func_malloc j (by decide),hw⟩

theorem class_site (promote : Promote) {c v}
    (hp : HeapPre c c.call.args c.call.mem) (regs : PublicRegs c v)
    (arg : word v 7 = word c.call.args 7) (small : (word c.call.args 7).toNat < mmapThreshold)
    (noBase : ¬BaseAvailable c) :
    ∃ t, StepsLe image 196 (blk 2 Fn.__libc_malloc_impl.b2 v (saved c.call) []) t ∧ ClassSite c t := by
  let n := (word c.call.args 7).toNat
  let sc := baseClass n
  have chosen : ChosenClass n sc := .inl rfl
  have hs := (chosen.fits small).1
  have mem := (saved_inv hp).2.1
  obtain ⟨w,first,bx,dx,kw⟩ := ordinary_class_index v (saved c.call) [] n small (by simpa [n] using arg) mem
  obtain ⟨a,k,lock,bx',dx',ka⟩ := b8_singleThread w (saved c.call) [] mem
  obtain ⟨u,j,ptr,ctx,lock',dx'',bx'',ku⟩ := b9_head a (saved c.call) [] sc mem hs (bx'.trans bx)
  have ready : ClassRegs c sc u := ⟨regs.kept ((kw.trans ka).trans ku),lock'.trans lock,ctx,dx''.trans (dx'.trans dx)⟩
  have path := (first.trans (StepsLe.blockAt (n:=12) func_malloc k (by decide))).trans
    (StepsLe.blockAt (n:=16) func_malloc j (by decide))
  by_cases empty : c.H.active sc = 0
  · rw [ite_eq_left empty] at path
    obtain ⟨t,tail,site⟩ := promote c u hp small empty ready (bx''.trans (bx'.trans bx)) (ptr.trans empty)
    exact ⟨t,(path.trans tail).mono (by decide),site⟩
  · rw [ite_eq_right empty] at path
    cases ring : c.H.rings sc with
    | nil => simp [HeapState.active,ring] at empty
    | cons addr rest =>
      obtain ⟨_,g,hg,ha,hc⟩ := hp.inv.1.ringClass sc addr (ring ▸ List.mem_cons_self)
      have head : c.H.active sc = g.addr := by simp [HeapState.active,ring,ha]
      have zero : g.avail = 0 := Classical.byContradiction fun nz => noBase ⟨g,hg,hc,hc ▸ head,nz⟩
      obtain ⟨x,step,kept⟩ := zero_mask hp hg (hc ▸ ready) (ptr.trans head) zero
      exact ⟨_,(path.trans step).mono (by decide),.slow _ x (hc ▸ chosen) kept⟩

end ProvableZdr.Mallocng.Malloc.Public
