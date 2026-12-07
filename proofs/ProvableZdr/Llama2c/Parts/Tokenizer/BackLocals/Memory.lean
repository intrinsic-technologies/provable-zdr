import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio
open Llama2c.BuildTokenizer.Machine.BackFacts
open Llama2c.Main.Cleanup

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- Ranges whose bytes survive the CALL, fclose's local stores and its FILE free. -/
structure ReturnMemory (l : Launch) (J : HeapState) (base : Ptr) (m next : KernelData) : Prop where
  access : ReleasePermissions (heapEnv l) m next
  byte : ∀ {r : Range}, (∀ g ∈ J.regions, NumDisjoint r g.range) →
    r.1.toNat + r.2 ≤ Memory.userLimit →
    (r.1.toNat + r.2 ≤ 0x419000 ∨ base.toNat ≤ r.1.toNat ∨
      r = (base-1729,1) ∨ r = (base-1217,1)) →
    NumDisjoint r (ListAdd.head,8) → NumDisjoint r (ctxAddr,ctxSize) →
    NumDisjoint r (0x4180ac,4) → ∀ i < r.2,
    memByte next (r.1 + BitVec.ofNat 64 i) = memByte m (r.1 + BitVec.ofNat 64 i)

theorem regionGap {E m H p n} (inv : HeapInv E m H) (f : FileHeap.Foreign E p n)
    (g) (hg : g ∈ H.regions) : NumDisjoint (p,n) g.range := by
  obtain ⟨a,ha,lo,hi⟩ := f
  exact (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩
    (inv.1.regionsForeign g hg a ha)).symm

theorem memoryAfterClose {l entry H₀ ds J p k w y finish z K out m}
    (fr : TokFrame l entry H₀ ds J (atPrefix l ds) 72)
    (land : Landing l ds p k w y)
    (post : TokFclosePost l (ds ++ p) J (tokFcloseContext l ⟨w,y.machine.external⟩ J) finish z K out)
    (elapsed : TimersExpired z.machine.external m) :
    ReturnMemory l J (reg (atPrefix l entry) .rsp + 8) (atPrefix l ds).external m := by
  let base := reg (atPrefix l entry) .rsp + 8
  let top := base + 968
  let slot := Llama2c.BuildTokenizer.Build.slot (regs l ds)
  let hc := post.freeCall
  let win := fr.heap.window
  have srcSp : word (regs l ds) 4 = reg (atPrefix l ds) .rsp := argsOf_get64 _ 4 (by decide)
  have addr : slot = top - 1056 := by
    dsimp only [slot, Llama2c.BuildTokenizer.Build.slot]
    rw [srcSp,fr.rsp]
    dsimp only [top,base]
    bv_omega
  have caller : word w 4 = slot := land.args.stack
  have free : hc.call.rsp = slot - 32 := post.freeSp.trans (congrArg (· - 32) caller)
  have lo : 32712 ≤ top.toNat := win.low
  have high : top.toNat + 56 ≤ Memory.userLimit := win.high
  have floor : 0x419000 ≤ top.toNat - 32712 := fr.layout.stackBase
  have slotN : slot.toNat = top.toNat - 1056 := by
    rw [addr]; exact win.at_ (k := 1056) (by decide)
  have baseN : base.toNat = top.toNat - 968 := by
    have eq : base = top - 968 := by dsimp [top]; bv_omega
    rw [eq]; exact win.at_ (k := 968) (by decide)
  have childN : (slot - 56).toNat = top.toNat - 1112 := by
    rw [addr,show top - 1056 - 56 = top - 1112 by bv_omega]
    exact win.at_ (k := 1112) (by decide)
  have scratchN : (scratchBase hc Free.fileFreeScratch).toNat = top.toNat - 2576 := by
    rw [scratchBase,free,addr]
    change (top - 1056 - 32 - 1488).toNat = _
    rw [show top - 1056 - 32 - 1488 = top - 2576 by bv_omega]
    exact win.at_ (k := 2576) (by decide)
  have env : hc.E = heapEnv l := post.freeEnv
  have heap : hc.H = J := post.freeHeap
  have tp : hc.tp = 0x418078 := post.freeTp
  have old : HeapInv hc.E (atPrefix l ds).external hc.H := by rw [env,heap]; exact fr.heap.inv
  have beforeSpace : Memory.space hc.call.mem = Memory.space (atPrefix l ds).external :=
    post.preFreeSpace.trans (by
      change Memory.space y.machine.external = _
      rw [land.store,Llama2c.BuildTokenizer.Build.pushed,space_memStore]; exact timersSpaceEq land.timers)
  have lastSpace : Memory.space m = Memory.space post.freeOut.store :=
    (timersSpaceEq elapsed).trans (timersSpaceEq post.timesAfterFree)
  have maps {r : Range} (f : FileHeap.Foreign (heapEnv l) r.1 r.2) (i : Nat) (hi : i < r.2) :
      (Memory.space m).mappingAt? (r.1.toNat+i) = (Memory.space (atPrefix l ds).external).mappingAt? (r.1.toNat+i) := by
    rw [lastSpace,←beforeSpace]
    exact post.freePost.frame.mappings _ (FileHeap.offHeap old post.freePost (env ▸ f) i hi)
  refine ⟨⟨fun {a n} f i hi => maps (r:=(a,n)) f i hi, fun a ha => ?_⟩,?_⟩
  · simpa using maps (r := (a.1,1)) (fr.layout.instructions a ha) 0 (by change 0 < 1; decide)
  intro r foreign bound side head ctx errno i hi
  let x := r.1 + BitVec.ofNat 64 i
  have xn : x.toNat = r.1.toNat + i := toNat_add_ofNat bound hi
  have xl : x.toNat < Memory.userLimit := by omega
  have sides : x.toNat < 0x419000 ∨ base.toNat ≤ x.toNat ∨
      x = base - 1729 ∨ x = base - 1217 := by
    change _ ∨ base.toNat ≤ r.1.toNat ∨ r = (base-1729,1) ∨ r = (base-1217,1) at side
    rcases side with early | late | rfl | rfl
    · omega
    · omega
    all_goals have iz : i = 0 := by change i < 1 at hi; omega
    all_goals simp [x,iz,base]
  have s1 : (base - 1729).toNat = top.toNat - 2697 := by
    rw [show base - 1729 = top - 2697 by dsimp [top]; bv_omega]
    exact win.at_ (k:=2697) (by decide)
  have s2 : (base - 1217).toNat = top.toNat - 2185 := by
    rw [show base - 1217 = top - 2185 by dsimp [top]; bv_omega]
    exact win.at_ (k:=2185) (by decide)
  have geometry : x.toNat < 0x419000 ∨ base.toNat ≤ x.toNat ∨
      x.toNat = top.toNat - 2697 ∨ x.toNat = top.toNat - 2185 := by
    rcases sides with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((congrArg BitVec.toNat h).trans s1)))
    · exact .inr (.inr (.inr ((congrArg BitVec.toNat h).trans s2)))
  have offOld : OffHeap J J x.toNat := by
    intro g hg
    have sep := foreign g ((List.mem_append.mp hg).elim id id)
    change r.1.toNat + r.2 ≤ g.base.toNat ∨ g.base.toNat + g.len ≤ r.1.toNat at sep
    omega
  have neq {v : Range} (sep : NumDisjoint r v) : ¬ (v.1.toNat ≤ x.toNat ∧ x.toNat < v.1.toNat + v.2) := by
    unfold NumDisjoint at sep
    omega
  have fixed : OutsideAll [(ctxAddr,ctxSize),(errnoAddr hc.tp,4)] x.toNat := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact neq ctx
    · rw [tp]; exact neq errno
  have savedFree := post.freeBytes x xl (by rw [post.freeHeap]; exact offOld) (by
    by_cases prompt : x = base - 1217
    · apply Or.inr
      refine ⟨?_,fixed⟩
      change x = hc.call.rsp - 1097
      rw [prompt,free,addr]; dsimp only [top]; bv_omega
    · apply Or.inl
      intro v hv
      simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact neq ctx
      · rw [show post.freeCall.tp = 0x418078 from tp]; exact neq errno
      · change ¬ ((scratchBase hc Free.fileFreeScratch).toNat ≤ _ ∧ _ < (scratchBase hc Free.fileFreeScratch).toNat + 1488)
        rcases sides with h | h | h | h
        · omega
        · omega
        · rw [h,s1]; omega
        · exact (prompt h).elim)
  have savedPre := post.preFreeBytes x xl offOld (by
    change OutsideAll [(word w 4 - 56,56),(ListAdd.head,8)] x.toNat
    rw [caller]
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · change ¬ ((slot - 56).toNat ≤ _ ∧ _ < (slot - 56).toNat + 56)
      omega
    · exact neq head)
  have pushed : memByte y.machine.external x = memByte k x := by
    rw [land.store]
    apply memByte_memStore_apart_kernel _ _ xl
    apply (timersInjective land.timers win.injective).apart
    · change x.toNat + 1 ≤ _; omega
    · change slot.toNat + 8 ≤ _; omega
    · change x.toNat + 1 ≤ slot.toNat ∨ slot.toNat + 8 ≤ x.toNat
      omega
  exact (timersMemByteEq elapsed x).trans ((timersMemByteEq post.timesAfterFree x).trans
    (savedFree.trans (savedPre.trans (pushed.trans (timersMemByteEq land.timers x)))))


/-- The caller's 976-byte main frame lies above the fclose scratch area. -/
theorem mainBytes {l entry H₀ ds J s k}
    (fr : TokFrame l entry H₀ ds J s 72)
    (mem : ReturnMemory l J (reg (atPrefix l entry) .rsp + 8) s.external k) :
    BytesKept s.external k [(reg (atPrefix l entry) .rsp + 8, 976)] := by
  let base := reg (atPrefix l entry) .rsp + 8
  let top := base + 968
  have win := fr.heap.window
  have eqn : base = top - 968 := by dsimp [top]; bv_omega
  have bn : base.toNat = top.toNat - 968 := eqn ▸ win.at_ (k := 968) (by decide)
  have low := win.low
  have high := win.high
  have floor := fr.layout.stackBase
  change 0x419000 ≤ top.toNat - 32712 at floor
  change top.toNat + 56 ≤ Memory.userLimit at high
  change 32712 ≤ top.toNat at low
  have bound : base.toNat + 976 ≤ Memory.userLimit := by omega
  have foreign : FileHeap.Foreign (heapEnv l) base 976 := by
    rw [eqn]
    exact win.foreignAt fr.layout.stackForeign (k := 968) (by decide) (by decide)
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  apply mem.byte (r := (base,976)) (regionGap fr.heap.inv foreign) bound (.inr (.inl (Nat.le_refl _)))
  all_goals apply Or.inr
  all_goals change _ ≤ base.toNat
  all_goals apply Nat.le_trans (m := 0x419000) (by decide)
  all_goals omega

end ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals
