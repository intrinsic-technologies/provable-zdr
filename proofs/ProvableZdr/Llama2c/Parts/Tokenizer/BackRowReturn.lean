import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts
import ProvableZdr.Llama2c.Parts.Tokenizer.BackRowReturn.Memory

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio
open Llama2c.BuildTokenizer.Machine.BackFacts
open Llama2c.Main.Cleanup BackRowReturn

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private theorem freeInterval {l base finish a b n} (baseEnd : base <+: finish)
    (closed : OrdinaryTravel.OutsideHeap l base) (noAlloc : NoAlloc l base finish)
    (afterBase : base.length < b.length) (stop : b <+: finish) (ret : ReturnedCall l a b n) :
    base <+: a ∧ n = none := by
  obtain ⟨tail, _, eqn⟩ := ret.interval
  have sub : a <+: finish := (show a <+: b from ⟨tail,eqn.symm⟩).trans stop
  obtain ⟨pc, at_, req⟩ := ret.entry
  by_cases early : a.length < base.length
  · have seen := closed a (List.prefix_of_prefix_length_le sub baseEnd (Nat.le_of_lt early)) early ⟨pc,n,at_,req⟩
    exact (seen.excludes (List.prefix_of_prefix_length_le baseEnd stop (Nat.le_of_lt afterBase)) afterBase ret).elim
  have lo := List.prefix_of_prefix_length_le baseEnd sub (Nat.le_of_not_gt early)
  obtain ⟨nm,nc⟩ := noAlloc a lo sub
  have rip : (atPrefix l a).RIP = pc := at_.rip
  rw [rip] at nm nc
  simp only [publicRequest,ite_eq_right nm,ite_eq_right nc] at req
  split at req <;> cases req
  exact ⟨lo,rfl⟩

private theorem pagesAfterClose {l base finish} (limit : PieceReceipts l base)
    (closed : OrdinaryTravel.OutsideHeap l base) (extends_ : base <+: finish)
    (none_ : NoAlloc l base finish) : PieceReceipts l finish := by
  intro J fixed k history
  have advance {b H ns i} (h : Receipts l b H ns i) :
      base <+: b → b <+: finish → H.dataPages ≤ beforeSamplerPages := by
    induction h with
    | start =>
      intro sub _
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero sub.length_le)
      exact limit _ _ _ .start
    | @travel a H ns i prev turns gap ih =>
      intro lo hi
      by_cases le : base.length ≤ a.length
      · exact ih (List.prefix_of_prefix_length_le lo (List.prefix_append a turns) le)
          ((List.prefix_append a turns).trans hi)
      · have pre : a <+: base := List.prefix_of_prefix_length_le (List.prefix_append a turns) lo (by omega)
        obtain ⟨suffix, eq⟩ := lo
        obtain ⟨front, rfl⟩ := pre
        have eq' : turns = front ++ suffix := List.append_cancel_left (by simpa only [List.append_assoc] using eq.symm)
        apply limit _ _ _ (.travel prev front ?_)
        intro e b rest end_ lt req ret
        exact gap e b (rest ++ suffix) (by rw [eq', ←List.append_assoc, end_, List.append_assoc]) lt req ret
    | fixed prev ret old new charge ih =>
      intro lo hi
      rcases Nat.eq_or_lt_of_le lo.length_le with eq|lt
      · obtain rfl := lo.eq_of_length_le (Nat.le_of_eq eq.symm)
        exact limit _ _ _ (.fixed prev ret old new charge)
      · exact nomatch (freeInterval extends_ closed none_ lt hi ret).2
    | encode prev ret old new charge ih =>
      intro lo hi
      rcases Nat.eq_or_lt_of_le lo.length_le with eq|lt
      · obtain rfl := lo.eq_of_length_le (Nat.le_of_eq eq.symm)
        exact limit _ _ _ (.encode prev ret old new charge)
      · exact nomatch (freeInterval extends_ closed none_ lt hi ret).2
    | free prev ret old new charge ih =>
      intro lo hi
      rcases Nat.eq_or_lt_of_le lo.length_le with eq|lt
      · obtain rfl := lo.eq_of_length_le (Nat.le_of_eq eq.symm)
        exact limit _ _ _ (.free prev ret old new charge)
      · obtain ⟨suffix, _, eq⟩ := ret.interval
        rw [show _ = _ from charge]
        exact ih (freeInterval extends_ closed none_ lt hi ret).1 ((show _ <+: _ from ⟨suffix,eq.symm⟩).trans hi)
  exact advance history extends_ (List.prefix_refl _)

private theorem memoryAfterClose {l entry H₀ ds J p k w y finish z K out m}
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

/-- Finish the tokenizer row from its objects and receipt history. -/
theorem backRowReturn {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    Row l entry ds J := by
  intro p k w y finish z K out now last th land post pos ag run _only pc reads tok
  have src : EpilogueSource l entry z out.values := ⟨post.kernel,post.physical.safe,reads⟩
  obtain ⟨tail,retimed,rfl,outside,state,times,store,atBack,reentry,popped,_⟩ := pos.atBack src ag run pc
  let dst := atPrefix l (finish ++ tail)
  change dst = last.machine at state
  have eqM : dst.external = retimed := (congrArg (fun s : KernelState => s.external) state).trans store
  have elapsed : TimersExpired z.machine.external dst.external := eqM ▸ times
  have objects : Tokenized l K dst (reg dst .rsp) := state ▸ tok
  have sp : reg dst .rsp = reg (atPrefix l entry) .rsp + 8 := state ▸ popped
  have mem := memoryAfterClose head.frame land post elapsed
  have callWalk := outsideGap land.outside
  have closeWalk := (callWalk.extendFinish post.prefix_).append post.walk
  have epWalk := outsideGap outside
  have endWalk := (closeWalk.extendFinish epWalk.prefix).append epWalk
  have rowWalk := (head.frame.walk.extendFinish endWalk.prefix).append endWalk
  have closedFinish := closeWalk.closed closed
  have heap : HeapAt l (finish ++ tail) K := HeapAt.retime post.heap closedFinish outside
    ((congrArg (fun s : KernelState => s.external) post.state) ▸ elapsed)
  have phys : Calls.AllocatorReplies.PhysicalFacts l dst := by
    have timed := PhysicalFacts.timers post.physical elapsed
    exact timed.backing rfl ⟨rfl,fun _ _ _ _ => rfl⟩ timed.space.allocated timed.apart
  have kernel : KernelFacts l dst := (src.retimed elapsed).1.sameStore rfl
  have stdio := rowStdio (H:=K) mem head.file extra.stdioImage objects.heap.window.injective
    phys.pipe objects.pristine objects.noFiles
  have cells := shutdownAfter mem head.frame.shutdown head.frame.tid
  have noAllocCall := noAlloc_of_outside land.outside (post.noAlloc (ds++p) (List.prefix_refl _) post.prefix_)
  have noAllocEnd := noAlloc_of_outside outside (by
    have rip : dst.RIP = 0x401220 := state ▸ atBack.rip
    change dst.RIP ≠ _ ∧ dst.RIP ≠ _
    rw [rip]; decide)
  have noAlloc := noAlloc_trans closeWalk.prefix epWalk.prefix
    (noAlloc_trans callWalk.prefix post.prefix_ noAllocCall post.noAlloc) noAllocEnd
  have pages := pagesAfterClose head.pieceReceipts closed endWalk.prefix noAlloc
  have budget : BudgetAt l .tokenizerBack K := by
    obtain ⟨mid,early,pieces⟩ := head.account.history
    exact ⟨mid,J,early,pieces,.free (.nil J) (r := 0) post.dataPages⟩
  have config := objects.compute.config
  have read : Readable dst.external (reg dst .rsp + 100) 4 := by
    have win := objects.heap.window
    rw [show reg dst .rsp + 100 = (reg dst .rsp + 968) - 868 by bv_omega]
    exact win.readAt (k:=868) (by decide) (by decide)
  have voc : memLoad dst.external (reg dst .rsp + 100) 32 = 32000 := by
    have h := config.2 20 32000 (by decide)
    exact (show reg dst .rsp + 100 = reg dst .rsp + 80 + BitVec.ofNat 64 20 by bv_omega) ▸ h
  have valid : (reg dst .rsp + 100).toNat + 4 ≤ AddressSpace.userAddressLimit := by
    have hi := objects.top
    have lo := objects.heap.window.low
    have he : reg dst .rsp + 100 = (reg dst .rsp + 968) - 868 := by bv_omega
    have offset : (reg dst .rsp + 968 - 868).toNat = (reg dst .rsp + 968).toNat - 868 := objects.heap.window.at_ (k:=868) (by decide)
    rw [he,offset]
    omega
  have pcAt : AtPC l dst 0x401220 := state ▸ atBack
  have resume : Reentry dst := state ▸ reentry
  refine ⟨⟨⟨pcAt,⟨Llama2c.Main.BuildTokenizerSampler.wordOfLoad read (by decide) valid voc,objects.seed⟩,
    phys.safe⟩,sp,stdio.budget,heap,rowWalk,budget,stdio,kernel,resume,
    savedAtReturn cut.saved head.frame rowWalk.prefix mem sp objects,cells.1,cells.2,?_,
    (show TokenizerBackSlot l (finish++tail) K dst from ⟨objects,endWalk.closed closed,pages⟩)⟩,state ▸ phys.pipe⟩
  exact fun cold => (objects.built.initialized heap.inv cold).elim

end ProvableZdr.Llama2c.Parts.Tokenizer
