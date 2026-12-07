import ProvableZdr.Llama2c.Main.Cleanup.HeapGeometry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng Llama2c.Calls

/-- The native invocation uses the registers and memory of the physical free entry. -/
noncomputable def freeCallAt (l : Launch) (H : HeapState) (s : KernelState) : HeapCall :=
  ⟨⟨LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture s),s.external⟩,
    heapEnv l,H,0x418078,freeKeep s.external (reg s .rsp+8)⟩

theorem freeCallAt_rsp (l H s) : (freeCallAt l H s).call.rsp = reg s .rsp := by
  unfold Call.rsp word
  rw [show (freeCallAt l H s).call.args = LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture s) from rfl,
    LinuxUserProofs.VM.argsOf_get]
  rfl

theorem freeCallAt_rdi (l H s) : word (freeCallAt l H s).call.args 7 = reg s .rdi := by
  unfold word
  rw [show (freeCallAt l H s).call.args = LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture s) from rfl,
    LinuxUserProofs.VM.argsOf_get]
  rfl

/-- The uppermost 2,176 scratch bytes end at callee RSP. Main's retained
locals begin eight bytes higher, and every static range ends below the stack. -/
theorem Resources.freeScratchApart {l s base} (h : Resources l s base) :
    ∀ x ∈ mainKeep base, NumDisjoint x ((base+968)-3152,freeScratch) := by
  intro x member
  have scratch := h.window.at_ (k:=3152) (by decide)
  change ((base+968)-3152).toNat = (base+968).toNat-3152 at scratch
  rcases List.mem_cons.mp member with rfl | fixed
  · right
    change ((base+968)-3152).toNat+2176 ≤ base.toNat
    have main := h.window.at_ (k:=968) (by decide)
    change ((base+968)-968).toNat = (base+968).toNat-968 at main
    rw [BitVec.add_sub_cancel] at main
    have lo := h.window.low
    omega
  · left
    change x.1.toNat + x.2 ≤ ((base+968)-3152).toNat
    have limit := (staticKeepBounds fixed).2
    have floor := h.stackBase
    omega

private theorem mappedScratch {l H s base} (h : Resources l s base)
    (model : MappedModel l H s.external (modelBase s.external base)) :
    NumDisjoint (modelBase s.external base,mappingLength) ((base+968)-3152,freeScratch) := by
  obtain ⟨area,member,lo,hi⟩ := h.foreignStack
  apply Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ _ (model.2.2.1 _ member)
  have lower := h.window.base
  have inside := h.window.at_ (k:=3152) (by decide)
  change ((base+968)-32712).toNat = (base+968).toNat-32712 at lower
  change ((base+968)-3152).toNat = (base+968).toNat-3152 at inside
  change area.1.toNat ≤ ((base+968)-3152).toNat ∧ ((base+968)-3152).toNat + 2176 ≤ area.1.toNat + area.2
  have enough := h.window.low
  omega

/-- Admit the reached sampler free, including its null-pointer path. A live
tokenizer allocation proves that the heap has initialized. The request is
definitionally none, so the native precondition charges no data pages. -/
theorem Resources.nativeFree {l H s} (h : Resources l s (reg s .rsp+8))
    (current : s.external.current = some l.tid) (inv : HeapInv (heapEnv l) s.external H)
    (sys : HeapSys s.external) (exit : CallLegs.ExitReads s.external)
    (model : MappedModel l H s.external (modelBase s.external (reg s .rsp+8)))
    (occupied : ∃ a, a ∈ H.allocs)
    (returnLow : (memLoad s.external (reg s .rsp) 64).toNat < Memory.userLimit)
    (pointer : reg s .rdi = 0 ∨ ∃ n, (reg s .rdi,n) ∈ H.allocs) :
    let hc := freeCallAt l H s
    (freeSpec (HeapReply (some l.tid))).pre hc hc.call.args s.external := by
  let base := reg s .rsp+8
  let hc := freeCallAt l H s
  have initialized : H.ctx.initDone ≠ 0 := by
    intro zero
    obtain ⟨a,live⟩ := occupied
    simp only [HeapState.allocs,(inv.1.empty zero).2.2.2.1,List.filterMap_nil,List.not_mem_nil] at live
  have w := h.window
  have rsp := freeCallAt_rsp l H s
  have sp : hc.call.rsp = (base+968)-976 := by rw [rsp]; dsimp only [base]; bv_omega
  have rd : Readable s.external hc.call.rsp 8 := by
    rw [sp]
    exact w.readAt (k:=976) (n:=8) (by decide) (by decide)
  have ret : hc.call.Returnable := by
    refine ⟨rd,?_⟩
    change (memLoad s.external hc.call.rsp 64).toNat < _
    rwa [rsp]
  have aligned : hc.call.rsp.toNat % 16 = 8 := by
    have pos := w.at_ (k:=968) (by decide)
    change ((base+968)-968).toNat = (base+968).toNat-968 at pos
    rw [BitVec.add_sub_cancel] at pos
    have off := w.at_ (k:=976) (by decide)
    change ((base+968)-976).toNat = (base+968).toNat-976 at off
    have baseAlign : base.toNat % 16 = 0 := h.aligned
    have low : 32712 ≤ (base+968).toNat := w.low
    rw [sp,off]
    omega
  refine ⟨?_,(freeCallAt_rdi l H s) ▸ pointer,?_⟩
  · apply (heapHereWithMapping (h.heapHere inv sys exit initialized) model).pre rfl (d:=hc.call) rfl sp
      (by decide) (by decide) ret h.fs h.df aligned
      ⟨by decide,.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4 ≤ 0x419000) h.stackBase)⟩
    · intro n eq; cases eq
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | main
      · exact mappedScratch h model
      · exact h.freeScratchApart _ main
  · intro _ r
    exact current ▸ r

end ProvableZdr.Llama2c.Main.Cleanup
