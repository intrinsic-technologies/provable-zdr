import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
import ProvableZdr.Llama2c.Parts.Tokenizer.BackRowReturn.Memory

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio
open Llama2c.BuildTokenizer.Machine.BackFacts
open Llama2c.Main.Cleanup BackRowReturn

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem memoryAfterClose {l entry H₀ ds J p k w y finish z K out m}
    (fr : TokFrame l entry H₀ ds J (atPrefix l ds) 72)
    (land : Landing l ds p k w y)
    (post : TokFclosePost l (ds ++ p) J (tokFcloseContext l ⟨w,y.machine.external⟩ J) finish z K out)
    (elapsed : TimersExpired z.machine.external m) :
    ReturnMemory l (reg (atPrefix l entry) .rsp + 8) (atPrefix l ds).external m := by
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
  have scratchN : (scratchBase hc freeScratch).toNat = top.toNat - 3264 := by
    rw [scratchBase,free,addr]
    change (top - 1056 - 32 - 2176).toNat = _
    rw [show top - 1056 - 32 - 2176 = top - 3264 by bv_omega]
    exact win.at_ (k := 3264) (by decide)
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
  change r.1.toNat + r.2 ≤ 0x419000 ∨ base.toNat ≤ r.1.toNat at side
  have side' : x.toNat < 0x419000 ∨ base.toNat ≤ x.toNat := by omega
  have off := FileHeap.offHeap old post.freePost (env ▸ foreign) i hi
  rw [←xn] at off
  have offOld : OffHeap J J x.toNat := by
    intro g hg
    have mem := (List.mem_append.mp hg).elim id id
    exact off g (List.mem_append_left _ (heap ▸ mem))
  have neq {v : Range} (sep : NumDisjoint r v) : ¬ (v.1.toNat ≤ x.toNat ∧ x.toNat < v.1.toNat + v.2) := by
    unfold NumDisjoint at sep
    omega
  have savedFree := post.freePost.frame.bytes x xl off (by
    intro v hv
    simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact neq ctx
    · rw [show post.freeCall.tp = 0x418078 from tp]; exact neq errno
    · change ¬ ((scratchBase hc freeScratch).toNat ≤ _ ∧ _ < (scratchBase hc freeScratch).toNat + 2176)
      omega)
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
    (mem : ReturnMemory l (reg (atPrefix l entry) .rsp + 8) s.external k) :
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
  apply mem.byte (r := (base,976)) foreign bound (.inr (Nat.le_refl _))
  all_goals apply Or.inr
  all_goals change _ ≤ base.toNat
  all_goals apply Nat.le_trans (m := 0x419000) (by decide)
  all_goals omega

theorem gsAfter {l base m k} (mem : ReturnMemory l base m k) (gs : GsGlobal m) : GsGlobal k := by
  have f : FileHeap.Foreign (heapEnv l) 0x417324 4 :=
    ⟨(0x416fa0,0x1220),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),by decide,by decide⟩
  refine ⟨mem.access.readable f gs.1, Eq.trans ?_ gs.2⟩
  apply memLoad_congr
  apply mem.byte (r := (0x417324,4)) f (by decide) (.inl (by decide))
  all_goals first | apply Or.inl; decide | apply Or.inr; decide

end ProvableZdr.Llama2c.Parts.Tokenizer.BackObjects
