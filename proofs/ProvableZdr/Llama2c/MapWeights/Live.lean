import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation
import ProvableZdr.Llama2c.RunState.HeapFrame
import ProvableZdr.Llama2c.ReadCheckpoint.HeapExitMemory
import ProvableZdr.Llama2c.ReadCheckpoint.HeapExitProcess
import ProvableZdr.Llama2c.MapWeights.MallocGame
import ProvableZdr.Llama2c.MapWeights.Entry
import ProvableZdr.Mallocng.Calloc.LiveBytes
import ProvableZdr.Mallocng.ScratchDepth.MallocPure

/-! # Facts carried between the mapper's ten malloc calls

`Live p g H m` holds at every cut of the walk: the heap facts at the reader's 1,168-byte
window (with the mapper's own frame and the weights object also retained across each call),
the reader's protected bytes, its mappings, its initial allocations, its kernel state and the
current task. `g` lists the allocations granted so far, in call order. Stores into the stack
scratch, the weights object or a granted allocation keep `Live` (`Live.stores`). -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio

/-! ## Byte frames -/

theorem keptRefl (m : KernelData) (A : List Range) : BytesKept m m A := fun _ _ _ _ => rfl

theorem keptTrans {a b c : KernelData} {A : List Range} (h : BytesKept a b A) (k : BytesKept b c A) :
    BytesKept a c A := fun r hr i hi => (k r hr i hi).trans (h r hr i hi)

theorem keptMono {a b : KernelData} {A B : List Range} (h : BytesKept a b A) (sub : ∀ r ∈ B, r ∈ A) :
    BytesKept a b B := fun r hr => h r (sub r hr)

/-- Stores numerically apart from every protected range keep its bytes. -/
theorem keptApart {m m' : KernelData} {W : List Range} (fr : KeptBytes m m' W) (inj : AllInjective m)
    {R : List Range} (low : ∀ r ∈ R, r.1.toNat + r.2 ≤ Memory.userLimit)
    (wlow : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit)
    (apart : ∀ r ∈ R, ∀ w ∈ W, NumDisjoint r w) : BytesKept m m' R := by
  intro r hr i hi
  have bound := low r hr
  have addr := toNat_add_ofNat bound hi
  apply fr.bytes _ (by rw [addr]; omega)
  intro w hw
  apply inj.apart (by rw [addr]; omega) (wlow w hw)
  have d := apart r hr w hw
  unfold NumDisjoint at d ⊢; dsimp only; rw [addr]; omega

/-- A load inside a kept range is unchanged. -/
theorem keptLoad {m m' : KernelData} {A : List Range} (h : BytesKept m m' A) {b : BitVec 64} {n : Nat}
    (member : (b,n)∈A) {off bits : Nat} (fits : off+bits/8≤n) :
    memLoad m' (b+BitVec.ofNat 64 off) bits=memLoad m (b+BitVec.ofNat 64 off) bits :=
  FileHeap.fieldKept h member fits

theorem withinSelf (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩

/-! ## Ranges of the walk -/

/-- The mapper's six saved registers and its locals, below the reader's return word. -/
abbrev frameRange (p : Plan) : Range := (p.outer.rsp-136,136)
/-- The 104-byte weights object filled by the mapper. -/
abbrev objRange (p : Plan) : Range := (word p.outer.args 7,104)
/-- The window below the mapper's entry RSP holding its frame and every allocator scratch. -/
abbrev belowRange (p : Plan) : Range := (p.outer.rsp-1168,1168)

/-- The mapper stores into its own 136-byte frame and pushes the malloc return word. -/
abbrev directStack (p : Plan) : Range := (p.outer.rsp-144,144)

/-- What the mapper retains across each internal malloc call. -/
def callKeep (p : Plan) : List Range := keep p++[frameRange p,objRange p]

/-- One malloc result and the replies that preceded its return. -/
structure Grant where
  alloc : Allocation
  ptr : BitVec 64
  trace : Replies

def observed (g : List Grant) : Replies := g.flatMap Grant.trace

def allocated (p : Plan) (g : List Grant) : List Range :=
  g.foldl (fun old e => (e.ptr,e.alloc.bytes)::old) p.initial.allocs

theorem allocated_append (p : Plan) (g : List Grant) (e : Grant) :
    allocated p (g++[e])=(e.ptr,e.alloc.bytes)::allocated p g := by
  simp [allocated,List.foldl_append]

private theorem foldGrants (g : List Grant) {old : List Range} {x : Range}
    (h : x∈old ∨ ∃ e∈g, x=(e.ptr,e.alloc.bytes)) :
    x∈g.foldl (fun old e => (e.ptr,e.alloc.bytes)::old) old := by
  induction g generalizing old with
  | nil =>
    rcases h with h|⟨e,he,_⟩
    · exact h
    · contradiction
  | cons a g ih =>
    apply ih
    rcases h with h|⟨e,he,rfl⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp he with rfl|more
      · exact .inl List.mem_cons_self
      · exact .inr ⟨e,more,rfl⟩

theorem mem_allocated {p : Plan} {g : List Grant} {e : Grant} (h : e∈g) :
    (e.ptr,e.alloc.bytes)∈allocated p g := foldGrants g (.inr ⟨e,h,rfl⟩)

theorem initial_allocated {p : Plan} {g : List Grant} {r : Range} (h : r∈p.initial.allocs) :
    r∈allocated p g := foldGrants g (.inl h)

/-! ## The invariant -/

structure Live (p : Plan) (g : List Grant) (H : HeapState) (m : KernelData) : Prop where
  heap : HeapHere p.env H p.tp (callKeep p) m p.outer.rsp 1168 p.above
  sentinels : SentinelFrame p p.outer.mem m
  frame : BytesKept p.outer.mem m (keep p)
  perms : Permissions p.env p.outer.mem m
  initial : BytesKept p.outer.mem m p.initial.allocs
  kernel : ReaderKernel p.outer.mem m
  task : CallsTaskEntry m p.tid
  allocs : H.allocs=allocated p g
  nonzero : ∀ e∈g, e.ptr≠0
  traces : ∀ e∈g, HeapTrace (some p.tid) replyRule e.trace
  object : Writable Img.image.code m (word p.outer.args 7) 104
  fatal : Fatal m p.tid
  shutdown : ReadCheckpoint.ExitFrame p.outer.mem m
  base : H.dataBase = p.initial.dataBase
  charges : Budget.Ordinary p.initial H ((g.map Grant.alloc).map Allocation.bytes).reverse 0

section
variable {p : Plan} (r : Ready p)
include r

theorem Ready.window : Window p.outer.mem p.outer.rsp 1168 p.above := r.heap.window

theorem Ready.frameWithin : Within (frameRange p) (windowRange p.outer.rsp 1168 p.above) := by
  have w := r.window
  have e : (p.outer.rsp-136).toNat=p.outer.rsp.toNat-136 := w.at_ (k:=136) (by decide)
  have b : (p.outer.rsp-BitVec.ofNat 64 1168).toNat=p.outer.rsp.toNat-1168 := w.base
  unfold Within; dsimp only
  rw [e,b]; have := w.low; omega

theorem Ready.belowWithin : Within (belowRange p) (windowRange p.outer.rsp 1168 p.above) := by
  exact ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩

theorem Ready.directWithin : Within (directStack p) (belowRange p) := by
  have lo := r.window.low
  have top := r.window.at_ (k := 144) (by decide)
  have bot := r.window.base
  change (p.outer.rsp - BitVec.ofNat 64 1168).toNat ≤ (p.outer.rsp - BitVec.ofNat 64 144).toNat ∧
    (p.outer.rsp - BitVec.ofNat 64 144).toNat + 144 ≤ (p.outer.rsp - BitVec.ofNat 64 1168).toNat + 1168
  rw [top,bot]
  omega

theorem Ready.foreignOf {x : Range} (h : Within x (windowRange p.outer.rsp 1168 p.above)) :
    FileHeap.Foreign p.env x.1 x.2 := by
  obtain ⟨y,hy,lo,hi⟩ := r.layout.stackForeign
  exact ⟨y,hy,by unfold Within at h; dsimp only at h; omega,by unfold Within at h; dsimp only at h; omega⟩

theorem Ready.tlsForeign : FileHeap.Foreign p.env p.tp 8 := by
  rw [r.layout.tpEq]; exact ⟨(0x416fa0,0x1220),r.layout.dataSeg,by decide,by decide⟩

theorem Ready.errnoForeign : FileHeap.Foreign p.env (errnoAddr p.tp) 4 := by
  rw [r.layout.tpEq]; exact ⟨(0x416fa0,0x1220),r.layout.dataSeg,by decide,by decide⟩

/-- A range inside the window is apart from errno, which lies in the image's data segment. -/
theorem Ready.errnoApart {x : Range} (h : Within x (windowRange p.outer.rsp 1168 p.above)) :
    NumDisjoint x (errnoAddr p.tp,4) := by
  have out := r.layout.errnoOut
  have w := r.window
  unfold Within at h; unfold NumDisjoint; dsimp only at h ⊢
  have b : (p.outer.rsp-BitVec.ofNat 64 1168).toNat=p.outer.rsp.toNat-1168 := w.base
  have := w.low
  rw [b] at h
  rcases out.2 with o|o <;> omega

/-- The two retained window ranges extend the reader's heap facts. -/
theorem Ready.heapKeep {H m} (h : HeapHere p.env H p.tp (keep p) m p.outer.rsp 1168 p.above) :
    HeapHere p.env H p.tp (callKeep p) m p.outer.rsp 1168 p.above := by
  have extra : ∀ x∈[frameRange p,objRange p], Within x (windowRange p.outer.rsp 1168 p.above) ∧ 1≤x.2 := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨r.frameWithin,by change 1≤136; decide⟩
    · exact ⟨r.objectInFrame,by change 1≤104; decide⟩
  refine ⟨h.window,h.inv,h.sys,h.errno,h.tpOut,h.stackOff,h.tpOff,h.errnoOff,h.auxv,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with old|new_
    · exact h.keepOff x old
    · obtain ⟨inside,pos⟩ := extra x new_
      have keepEq : keepRange x=x := Prod.ext rfl (Nat.max_eq_right pos)
      refine ⟨fun reg hreg => ?_,?_,r.errnoApart inside⟩
      · rw [keepEq]; exact NumDisjoint.within inside (withinSelf _) (h.stackOff.regions reg hreg).symm
      · exact NumDisjoint.within inside (withinSelf _) h.stackOff.ctx.symm
  · intro x hx
    rcases List.mem_append.mp hx with old|new_
    · exact h.keepMapped x old
    · obtain ⟨inside,pos⟩ := extra x new_
      rw [Nat.max_eq_right pos]
      have w := h.window
      exact w.read.sub inside.1 inside.2

end

/-! ## Store transport -/

/-- Stores within the window preserve the same auxv witness for every protected range. -/
theorem auxvWithin {m m' : KernelData} {rsp : BitVec 64} {below above : Nat} (w : Window m rsp below above)
    {W : List Range} (fr : KeptBytes m m' W) (inside : ∀ x∈W, Within x (windowRange rsp below above))
    {tp H} (a : AuxvOutside (auxvRanges (windowRange rsp below above) tp H) m) :
    AuxvOutside (auxvRanges (windowRange rsp below above) tp H) m' :=
  a.kept fr w.injective (fun x hx => Nat.le_trans (inside x hx).2 w.read.1)
    (fun x hx => ⟨_,List.mem_cons_self,inside x hx⟩)

/-- Safe stores keep the heap facts. Before mallocng's first initialization they must
    lie inside the window, which the auxiliary vector avoids. -/
theorem _root_.ProvableZdr.Llama2c.Calls.HeapHere.keptWide {E H tp keep m rsp below above} (h : HeapHere E H tp keep m rsp below above)
    {m' : KernelData} {W : List Range} (fr : KeptBytes m m' W) (ok : ∀ x∈W, HeapSafe H tp x)
    (inside : H.ctx.initDone=0 → ∀ x∈W, Within x (windowRange rsp below above)) :
    HeapHere E H tp keep m' rsp below above := by
  have w := h.window
  exact ⟨w.of_space fr.space,⟨h.inv.1,HeapMem.frame h.inv.2.1 w.injective fr (fun x hx => ⟨(ok x hx).1,(ok x hx).2.1⟩),
    HeapData.of_kept h.inv.2.2 fr⟩,h.sys.of_kept fr,h.errno.of_kept fr w.injective (fun x hx => ⟨(ok x hx).1,(ok x hx).2.2⟩),
    h.tpOut,h.stackOff,h.tpOff,h.errnoOff,fun z => auxvWithin w fr (inside z) (h.auxv z),h.keepOff,
    fun k hk => fr.readable (h.keepMapped k hk)⟩

private theorem foldEq (g : List Grant) (old : List Range) :
    g.foldl (fun old e => (e.ptr,e.alloc.bytes)::old) old=(g.map fun e => (e.ptr,e.alloc.bytes)).reverse++old := by
  induction g generalizing old with
  | nil => rfl
  | cons a g ih => simp [ih]

theorem allocated_eq (p : Plan) (g : List Grant) :
    allocated p g=(g.map fun e => (e.ptr,e.alloc.bytes)).reverse++p.initial.allocs := foldEq g _

/-- A store target: the mapper's stack below the reader's RSP, the weights object or an
    allocation it has been granted. -/
def Piece (p : Plan) (g : List Grant) (x : Range) : Prop :=
  Within x (directStack p) ∨ Within x (objRange p) ∨ ∃ e∈g, Within x (e.ptr,e.alloc.bytes)

theorem withinTrans {x y z : Range} (a : Within x y) (b : Within y z) : Within x z := by
  unfold Within at *; omega

theorem Live.start {p} (r : Ready p) (task : CallsTaskEntry p.outer.mem p.tid) :
    Live p [] p.initial p.outer.mem :=
  ⟨r.heapKeep r.heap,fun _ _ _ _ => rfl,keptRefl _ _,⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl,.of_mappings (fun _ => rfl),rfl,fun f => f⟩,keptRefl _ _,
    ⟨rfl,rfl,rfl,.same rfl,rfl,rfl⟩,task,rfl,(fun _ h => nomatch h),(fun _ h => nomatch h),r.object,r.fatal,⟨ReadCheckpoint.ExitMemoryFrame.same rfl (fun _ _ => rfl),id⟩,rfl,.nil _⟩

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (L : Live p g H m)
include r L
set_option linter.unusedSectionVars false

theorem Live.owns {e : Grant} (he : e∈g) : (e.ptr,e.alloc.bytes)∈H.allocs := L.allocs ▸ mem_allocated he

theorem Live.ownsInitial {a : Range} (ha : a∈p.initial.allocs) : a∈H.allocs := L.allocs ▸ initial_allocated ha

theorem Live.allocBound {a : Range} (ha : a∈H.allocs) : a.1.toNat+a.2≤Memory.userLimit :=
  (FileHeap.allocationAccess L.heap.inv ha).1.1

/-- Fresh grants are apart from the reader's initial allocations. -/
theorem Live.freshApart {e : Grant} (he : e∈g) {a : Range} (ha : a∈p.initial.allocs) :
    NumDisjoint (e.ptr,e.alloc.bytes) a := by
  have pw := Calloc.allocs_disjoint L.heap.inv
  rw [L.allocs,allocated_eq] at pw
  exact (List.pairwise_append.mp pw).2.2 _ (List.mem_reverse.mpr (List.mem_map_of_mem he)) _ ha

theorem Live.windowPiece {x : Range} (hx : Within x (directStack p) ∨ Within x (objRange p)) :
    Within x (windowRange p.outer.rsp 1168 p.above) :=
  hx.elim (fun h => withinTrans (withinTrans h r.directWithin) r.belowWithin) (fun h => withinTrans h r.objectInFrame)

theorem Live.pieceBound {x : Range} (hx : Piece p g x) : x.1.toNat+x.2≤Memory.userLimit := by
  rcases hx with h|h|⟨e,he,sub⟩
  · exact (RunState.safeWithin L.heap (L.windowPiece r (.inl h))).1
  · exact (RunState.safeWithin L.heap (L.windowPiece r (.inr h))).1
  · have b := L.allocBound r (L.owns r he); unfold Within at sub; dsimp only at sub b; omega

theorem Live.pieceSafe {x : Range} (hx : Piece p g x) : HeapSafe H p.tp x := by
  rcases hx with h|h|⟨e,he,sub⟩
  · exact RunState.safeWithin L.heap (L.windowPiece r (.inl h))
  · exact RunState.safeWithin L.heap (L.windowPiece r (.inr h))
  · have own := L.owns r he
    have tp := alloc_foreign L.heap.inv own r.tlsForeign
    exact allocSafe L.heap.inv own sub (NumDisjoint.within (withinSelf _) sub tp.symm) (L.pieceBound r (.inr (.inr ⟨e,he,sub⟩)))

theorem Live.pieceWindow {x : Range} (hx : Piece p g x) (z : H.ctx.initDone=0) :
    Within x (windowRange p.outer.rsp 1168 p.above) := by
  rcases hx with h|h|⟨e,he,_⟩
  · exact L.windowPiece r (.inl h)
  · exact L.windowPiece r (.inr h)
  · exact absurd z (initOfAlloc L.heap.inv (L.owns r he))

theorem Live.keepApart {x : Range} (hx : Piece p g x) {k : Range} (hk : k∈keep p) : NumDisjoint k x := by
  rcases hx with h|h|⟨e,he,sub⟩
  · exact NumDisjoint.within (withinSelf _) (withinTrans h r.directWithin) (r.disjoint k hk).2
  · exact NumDisjoint.within (withinSelf _) h (r.disjoint k hk).1
  · obtain ⟨reg,hreg,_,lo,hi⟩ := L.heap.inv.1.allocsGroup _ (L.owns r he)
    have d := keepRange_apart ((L.heap.keepOff k (List.mem_append_left _ hk)).1 reg hreg)
    exact NumDisjoint.within (withinSelf _) (withinTrans sub ⟨lo,hi⟩) d

theorem Live.initialApart {x : Range} (hx : Piece p g x) {a : Range} (ha : a∈p.initial.allocs) :
    NumDisjoint a x := by
  rcases hx with h|h|⟨e,he,sub⟩
  · exact alloc_foreign L.heap.inv (L.ownsInitial r ha) (r.foreignOf (L.windowPiece r (.inl h)))
  · exact alloc_foreign L.heap.inv (L.ownsInitial r ha) (r.foreignOf (L.windowPiece r (.inr h)))
  · exact NumDisjoint.within (withinSelf _) sub (L.freshApart r he ha).symm

theorem Live.keepBound {k : Range} (hk : k∈keep p) : k.1.toNat+k.2≤Memory.userLimit := by
  have rd := (L.heap.keepMapped k (List.mem_append_left _ hk)).1
  have := Nat.le_max_right 1 k.2; omega

/-- The mapper's stack and object lie above the shutdown words. A heap grant
    is disjoint from the whole data segment, including the TLS TID. -/
theorem Live.shutdownStores {m' W} (fr : KeptBytes m m' W) (pieces : ∀ x∈W, Piece p g x) :
    ReadCheckpoint.ExitFrame m m' := by
  refine ⟨⟨fun _ _ _ => fr.readable,fr.writable,fr.readable,fr.writable,?_⟩,ReadCheckpoint.ExitProcess.kept fr⟩
  intro addr bits member rd
  obtain ⟨lo,hi⟩ := ReadCheckpoint.exitWordBounds _ member
  have foreign : FileHeap.Foreign p.env addr (bits/8) :=
    ⟨_,r.layout.dataSeg,lo,Nat.le_trans hi (by decide)⟩
  apply fr.load_disj L.heap.window.injective rd.1
  intro x hx
  have piece := pieces x hx
  refine ⟨L.pieceBound r piece,?_⟩
  have stackGap (part : Within x (windowRange p.outer.rsp 1168 p.above)) :
      NumDisjoint (addr,bits/8) x := by
    have floor := r.layout.stackBase
    have bound := part.1
    change (p.outer.rsp-BitVec.ofNat 64 1168).toNat ≤ x.1.toNat at bound
    rw [L.heap.window.base] at bound
    exact .inl (Nat.le_trans hi (Nat.le_trans (by decide) (Nat.le_trans floor bound)))
  rcases piece with stack | object | ⟨e,he,sub⟩
  · exact stackGap (L.windowPiece r (.inl stack))
  · exact stackGap (L.windowPiece r (.inr object))
  · exact NumDisjoint.within (withinSelf _) sub (alloc_foreign L.heap.inv (L.owns r he) foreign).symm

theorem Live.storeSentinels {m' W} (fr : KeptBytes m m' W)
    (pieces : ∀ x∈W, Piece p g x) : SentinelFrame p m m' := by
  intro B layout j hj
  have which : j = 1729 ∨ j = 1217 := by simpa using hj
  have room := layout.low
  have high := layout.high
  have addr := rsp_sub_toNat (a := B) (k := j) (by omega)
  have valid : (B - BitVec.ofNat 64 j).toNat + 1 ≤ Memory.userLimit := by omega
  apply fr.bytes _ (by omega)
  intro x hx
  have piece := pieces x hx
  apply L.heap.window.injective.apart valid (L.pieceBound r piece)
  rcases piece with stack | object | ⟨e,he,sub⟩
  · apply NumDisjoint.within (withinSelf _) stack
    left
    change _ + 1 ≤ (p.outer.rsp - BitVec.ofNat 64 144).toNat
    rw [r.window.at_ (k := 144) (by decide),layout.base]
    change (B - BitVec.ofNat 64 j).toNat + 1 ≤ (B - BitVec.ofNat 64 120).toNat - 144
    rw [rsp_sub_toNat (a := B) (k := 120) (by omega)]
    omega
  · exact NumDisjoint.within (withinSelf _) object (layout.object j hj)
  · exact NumDisjoint.within (withinSelf _) sub (alloc_foreign L.heap.inv (L.owns r he) (layout.foreign j hj)).symm

/-- **Stores into the stack scratch, the object or a granted allocation keep `Live`.** -/
theorem Live.stores {m' : KernelData} {W : List Range} (fr : KeptBytes m m' W) (pieces : ∀ x∈W, Piece p g x) :
    Live p g H m' := by
  have inj := L.heap.window.injective
  have wlow (x : Range) (hx : x∈W) := L.pieceBound r (pieces x hx)
  refine ⟨L.heap.keptWide fr (fun x hx => L.pieceSafe r (pieces x hx)) (fun z x hx => L.pieceWindow r (pieces x hx) z),
    fun B h j hj => (L.storeSentinels r fr pieces B h j hj).trans (L.sentinels B h j hj),
    keptTrans L.frame (keptApart fr inj (fun k hk => L.keepBound r hk) wlow (fun k hk x hx => L.keepApart r (pieces x hx) hk)),
    L.perms.trans (Permissions.kept fr),
    keptTrans L.initial (keptApart fr inj (fun a ha => L.allocBound r (L.ownsInitial r ha)) wlow
      (fun a ha x hx => L.initialApart r (pieces x hx) ha)),
    L.kernel.trans (ReaderKernel.kept fr),?_,L.allocs,L.nonzero,L.traces,fr.writable L.object,?_,L.shutdown.trans (L.shutdownStores r fr pieces),L.base,L.charges⟩
  all_goals obtain ⟨b,rfl⟩ := fr.eq
  · exact L.task.of_tasks rfl rfl
  · exact L.fatal.backing _

end

/-! ## The ten malloc calls -/

namespace Allocation

/-- `mallocPre` from the heap facts already carried to the pushed store. -/
theorem mallocPreAt {a v w m} (args : Args a v w) (room : Room a v m)
    {E H tp keep rsp below above} (after : HeapHere E H tp keep (a.pushed v m) rsp below above)
    (sp : word v 4=rsp-136) (deep : 1168≤below) (top : 8≤above) (codeEq : E.code=Img.code)
    (fs : word v 53=tp) (df : v[22].get 1=0) (aligned : rsp.toNat%16=8)
    (errno : Outside rsp below above (errnoAddr tp) 4)
    (mallocRoom : DataRoom (a.pushed v m) H (Budget.need (a.request v).toNat))
    (keepScratch : ∀ x∈keep, NumDisjoint x (rsp-1168,stackScratch)) :
    allocSpec.pre ⟨a.child v w m,E,H,tp,keep⟩ w (a.pushed v m) := by
  have childSP : (a.child v w m).rsp=rsp-144 := by change word w 4=_; rw [args.rsp,sp]; bv_omega
  have nat := after.window.at_ (k:=144) (by omega)
  change (rsp-144).toNat=rsp.toNat-144 at nat
  have childAlign : (a.child v w m).rsp.toNat%16=8 := by
    rw [childSP,nat]; have low := after.window.low; omega
  have ret : (a.child v w m).Returnable := by
    constructor
    · change Readable (a.pushed v m) _ 8; rw [childSP]
      exact after.window.readAt (k:=144) (by omega) (by omega)
    · rw [savedPC room args]
      cases a with
      | embedding => decide +kernel
      | descriptor f => cases f <;> decide +kernel
  exact ⟨after.pre (k:=144) codeEq rfl childSP deep top ret
    (by change word w 53=_; unfold word; rw [args.tls]; exact fs)
    (args.df ▸ df) childAlign errno (by
      intro n eq _
      have req : (a.request v).toNat = n := (congrArg BitVec.toNat args.bytes).symm.trans (Option.some.inj eq)
      exact req ▸ mallocRoom) keepScratch,heapReplyRule _⟩

end Allocation

/-- What the walk knows after an internal malloc returns, on both outcomes. -/
structure CallOut (p : Plan) (g : List Grant) (H : HeapState) (a : Allocation) (v : Regs) (m : KernelData)
    (w : Regs) (o : Out) (rs : Replies) (H' : HeapState) : Prop where
  args : Allocation.Args a v w
  callee : Allocation.CalleeAt a v m w
  tight : HeapPost ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩ o H' 720 (some a.bytes)
  saved : CalleeSavedKept w o.values
  rsp : word o.values 4=word v 4
  df : o.values[22].get 1=0
  trace : HeapTrace (some p.tid) replyRule rs
  perms : Permissions p.env p.outer.mem o.store
  keptCall : BytesKept (a.pushed v m) o.store (callKeep p)
  keptAllocs : BytesKept (a.pushed v m) o.store H.allocs
  task : CallsTaskEntry o.store p.tid
  kernel : ReaderKernel p.outer.mem o.store
  window : Window o.store p.outer.rsp 1168 p.above
  keepMapped : ∀ k∈callKeep p, Readable o.store k.1 (max 1 k.2)
  fatal : Fatal o.store p.tid
  live : word o.values 0≠0 → Live p (g++[⟨a,word o.values 0,rs⟩]) H' o.store

/-- The return of each mapper malloc preserves both bytes in main's stack. -/
theorem mallocSentinels {p g H a v m w o H'}
    (args : Allocation.Args a v w)
    (tight : HeapPost ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩ o H' 720 (some a.bytes))
    (r : Ready p) (lv : Live p g H m) (size : Allocation.ReleaseSize a v)
    {B : BitVec 64} (sp : word v 4 = B - 256)
    (baseLow : 0x419000 + 1729 ≤ B.toNat) (baseHigh : B.toNat < Memory.userLimit)
    (foreign : ∀ j ∈ [1729,1217], FileHeap.Foreign p.env (B - BitVec.ofNat 64 j) 1) :
    memByte o.store (B-1729) = memByte (a.pushed v m) (B-1729) ∧
    memByte o.store (B-1217) = memByte (a.pushed v m) (B-1217) := by
  let c : HeapCall := ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩
  have amount : (word c.call.args 7).toNat = a.bytes :=
    (congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat size)
  have post : HeapPost c o H' 720 := by
    change HeapPost c o H' 720 (some (word c.call.args 7).toNat)
    rw [amount]
    exact tight
  have childSP : c.call.rsp = B - 264 := by
    change word w 4 = _
    rw [args.rsp,sp]
    bv_omega
  apply ScratchDepth.malloc_return_sentinels post (by decide) (offset := 264)
    (Or.inr rfl) childSP (by omega) baseHigh
  intro j hj
  have pos : j = 1729 ∨ j = 1217 := by simpa using hj
  have small : j ≤ B.toNat := by omega
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_zero] using FileHeap.offHeap lv.heap.inv post (foreign j hj) 0 (by decide)
  · intro x hx hit
    have low := ProvableZdr.Llama2c.rsp_sub_toNat (a := B) (k := j) small
    rcases List.mem_cons.mp hx with rfl | tail
    · have high := hit.2
      change _ < 0x417400 + 0x3a0 at high
      omega
    · obtain rfl := List.mem_singleton.mp tail
      have high := hit.2
      change _ < (errnoAddr p.tp).toNat + 4 at high
      rw [r.layout.tpEq] at high
      change _ < 0x4180ac + 4 at high
      omega

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (lv : Live p g H m)
include r lv
set_option linter.unusedSectionVars false

/-- A returning malloc that granted `ptr` keeps `Live` with the new grant. -/
theorem Live.called {call : Call} (mem : call.mem=m) {o : Out} {H' : HeapState} {a : Allocation} {rs : Replies}
    (post : HeapPost ⟨call,p.env,H,p.tp,callKeep p⟩ o H' stackScratch (some a.bytes)) (kept : BytesKept call.mem o.store H.allocs)
    (sentinels : SentinelFrame p call.mem o.store)
    (floor : 0x4180ac ≤ (scratchBase ⟨call,p.env,H,p.tp,callKeep p⟩ stackScratch).toNat)
    (allocs : H'.allocs=(word o.values 0,a.bytes)::H.allocs) (nz : word o.values 0≠0)
    (trace : HeapTrace (some p.tid) replyRule rs) (now : CallsTaskEntry o.store p.tid) :
    Live p (g++[⟨a,word o.values 0,rs⟩]) H' o.store := by
  subst mem
  have codeEq : p.env.code=Img.code := r.layout.codeEq
  have wr : Writable p.env.code call.mem (word p.outer.args 7) 104 := by rw [r.code]; exact lv.object
  have wr' := FileHeap.foreignWritable (c:=⟨call,p.env,H,p.tp,callKeep p⟩) lv.heap.inv post
    (r.foreignOf r.objectInFrame) wr r.layout.instructions
  refine ⟨RunState.heapAfter (c:=⟨call,p.env,H,p.tp,callKeep p⟩) lv.heap post codeEq r.layout.instructions
      r.layout.stackForeign r.tlsForeign r.errnoForeign ⟨_,_,allocs ▸ List.mem_cons_self⟩,
    fun B h j hj => (sentinels B h j hj).trans (lv.sentinels B h j hj),
    keptTrans lv.frame (keptMono post.keep (fun k hk => List.mem_append_left _ hk)),
    lv.perms.trans (Permissions.heap (c:=⟨call,p.env,H,p.tp,callKeep p⟩) lv.heap.inv post),
    keptTrans lv.initial (keptMono kept (fun x hx => lv.ownsInitial r hx)),
    lv.kernel.trans (ReaderKernel.heap (c:=⟨call,p.env,H,p.tp,callKeep p⟩) post),
    now,by rw [allocs,lv.allocs,allocated_append],?_,?_,by rw [←r.code]; exact wr',
    lv.fatal.heap lv.task.current lv.heap.inv.1 post r.header,
    lv.shutdown.trans ⟨ReadCheckpoint.ExitMemoryFrame.heap lv.heap.inv post r.layout floor,ReadCheckpoint.ExitProcess.heap post.frame.kernel⟩,
    post.dataBase.trans lv.base,?_⟩
  · intro e he
    rcases List.mem_append.mp he with old|new_
    · exact lv.nonzero e old
    · obtain rfl := List.mem_singleton.mp new_; exact nz
  · intro e he
    rcases List.mem_append.mp he with old|new_
    · exact lv.traces e old
    · obtain rfl := List.mem_singleton.mp new_; exact trace
  · simpa only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] using
        Budget.Ordinary.fixed lv.charges post.charge

end

theorem Ready.keepScratch {p} (r : Ready p) : ∀ x∈callKeep p, NumDisjoint x (p.outer.rsp-1168,stackScratch) := by
  have w := r.window
  have b : (p.outer.rsp-BitVec.ofNat 64 1168).toNat=p.outer.rsp.toNat-1168 := w.base
  have shrink : Within (p.outer.rsp-1168,stackScratch) (belowRange p) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (show stackScratch≤1168 by decide) _⟩
  intro x hx
  rcases List.mem_append.mp hx with old|new_
  · exact NumDisjoint.within (withinSelf _) shrink (r.disjoint x old).2
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at new_
    rcases new_ with rfl|rfl
    · have e : (p.outer.rsp-136).toNat=p.outer.rsp.toNat-136 := w.at_ (k:=136) (by decide)
      have b' : (p.outer.rsp-1168).toNat=p.outer.rsp.toNat-1168 := b
      have := w.low
      unfold NumDisjoint; dsimp only; rw [e,b']; right; change _+1024≤_; omega
    · exact NumDisjoint.within (withinSelf _) shrink r.objectApart

/-- The concrete heap admission and the post for the same chosen heap, shared
    by the native walk and the physical first-RET continuation. -/
theorem mallocAdmission {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData}
    (r : Ready p) (lv : Live p g H m) (a : Allocation) (v : Regs)
    (room : Allocation.Room a v m) (size : Allocation.ReleaseSize a v)
    (pieces : ∀ x∈a.writes v++[(word v 4-8,8)], Piece p g x)
    (sp : word v 4=p.outer.rsp-136) (fs : word v 53=p.tp) (df : v[22].get 1=0)
    {after : List Allocation} (order : g.map Grant.alloc ++ a :: after = Allocation.all)
    {w} (args : Allocation.Args a v w) (callee : Allocation.CalleeAt a v m w) :
    let c : HeapCall := ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩
    Allocation.allocSpec.pre c w (a.pushed v m) ∧
      ∀ o rs H', HeapTrace c.call.mem.current replyRule rs → HeapPost c o H' 720 (some a.bytes) →
        BytesKept c.call.mem o.store c.H.allocs →
        H'.allocs = (if word o.values 0=0 then c.H.allocs else (word o.values 0,a.bytes)::c.H.allocs) →
        (word o.values 0≠0 → Readable o.store (word o.values 0) a.bytes ∧ Writable c.E.code o.store (word o.values 0) a.bytes) →
        CallsTaskEntry o.store p.tid → CallOut p g H a v m w o rs H' := by
  have pushed := lv.stores r (Allocation.pushFrame a v m) pieces
  have paid := r.room _ a _ order _ _ pushed.kernel.process pushed.base pushed.charges
  refine ⟨Allocation.mallocPreAt args room pushed.heap sp (by decide) (by have := r.callerWords; omega) r.layout.codeEq fs df r.sp
      r.layout.errnoOut ((Allocation.requestNat size).symm ▸ paid) r.keepScratch,?_⟩
  intro o rs H' trace tight kept allocs access now
  let c : HeapCall := ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩
  have roomAtCall : stackScratch ≤ c.call.rsp.toNat := by
    change stackScratch ≤ (word w 4).toNat
    rw [args.rsp,sp]
    have eq : p.outer.rsp - 136 - 8 = p.outer.rsp - 144 := by bv_omega
    rw [eq]
    change stackScratch ≤ (p.outer.rsp - BitVec.ofNat 64 144).toNat
    rw [r.window.at_ (k := 144) (by decide)]
    have low := r.window.low
    change 1024 ≤ _
    omega
  have wide := ScratchDepth.widen_frame (c := c) (small := 720) (m := o.store) (H := H')
    ⟨tight.frame.mappings,tight.frame.bytes,tight.frame.files,tight.frame.kernel⟩ roomAtCall (by decide)
  have post : HeapPost c o H' stackScratch (some a.bytes) :=
    {tight with frame := ⟨wide.mappings,wide.bytes,wide.files,wide.kernel⟩}
  have current : (a.pushed v m).current=some p.tid := pushed.task.current
  have trace' : HeapTrace (some p.tid) replyRule rs := current ▸ trace
  have rsp : word o.values 4=word v 4 := by
    have e := post.returns.2.1
    change word o.values 4=word w 4+8 at e
    rw [e,args.rsp]; exact BitVec.sub_add_cancel _ _
  refine ⟨args,callee,tight,post.returns.2.2,rsp,post.df,trace',
    pushed.perms.trans (Permissions.heap (c:=⟨a.child v w m,p.env,H,p.tp,callKeep p⟩) pushed.heap.inv post),
    post.keep,kept,now,
    pushed.kernel.trans (ReaderKernel.heap (c:=⟨a.child v w m,p.env,H,p.tp,callKeep p⟩) post),
    (pushed.perms.trans (Permissions.heap (c:=⟨a.child v w m,p.env,H,p.tp,callKeep p⟩) pushed.heap.inv post)).window
      r.code r.layout.stackForeign r.window post.inj,
    fun k hk => (post.keepAfterAtLeastOne k hk).2,
    pushed.fatal.heap pushed.task.current pushed.heap.inv.1 post r.header,
    fun nz => ?_⟩
  have allocs' : H'.allocs=(word o.values 0,a.bytes)::H.allocs := by rw [allocs,ite_eq_right nz]
  have scratch : scratchBase ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩ stackScratch = p.outer.rsp-1168 := by
    change word w 4-1024=p.outer.rsp-1168
    rw [args.rsp,sp]; bv_omega
  have floor : 0x4180ac ≤ (scratchBase ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩ stackScratch).toNat := by
    rw [scratch]
    change 0x4180ac ≤ (p.outer.rsp-BitVec.ofNat 64 1168).toNat
    rw [lv.heap.window.base]
    exact Nat.le_trans (by decide) r.layout.stackBase
  apply pushed.called r rfl post kept _ floor allocs' nz trace' now
  intro B h j hj
  have site : word v 4 = B - 256 := by rw [sp,h.base]; bv_omega
  have bytes := mallocSentinels args tight r lv size site h.low h.high h.foreign
  rcases (show j = 1729 ∨ j = 1217 by simpa using hj) with rfl | rfl
  · exact bytes.1
  · exact bytes.2

/-- **Any of the ten malloc calls**, from `Live` at the calling block. The continuation
    receives the ABI-preserved registers, the retained bytes, the actual replies and,
    when the result is nonzero, `Live` with the new grant. -/
theorem siteGame (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {α : Type} (obs : KernelState → Decision → List α) (acc : List α)
    (Q : List α → Thread KernelData → Prop) {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData}
    (r : Ready p) (lv : Live p g H m) (a : Allocation) (v : Regs) (s : Frames) (n : Nat)
    (room : Allocation.Room a v m) (size : Allocation.ReleaseSize a v)
    (pieces : ∀ x∈a.writes v++[(word v 4-8,8)], Piece p g x)
    (sp : word v 4=p.outer.rsp-136) (fs : word v 53=p.tp) (df : v[22].get 1=0)
    {after : List Allocation} (order : g.map Grant.alloc ++ a :: after = Allocation.all)
    (next : ∀ w o rs H', CallOut p g H a v m w o rs H' →
      CallsSegment LL p.tid obs Q n (acc++callsObserved obs rs) (block (a.callLabel+1) a.resumeBody o.values o.store s)) :
    CallsSegment LL p.tid obs Q (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+(n+1))) acc
      (block a.callLabel a.callBody v m s) := by
  apply Allocation.mallocGame obs acc Q a v m s n room size lv.task
  intro w args callee
  obtain ⟨pre,ret⟩ := mallocAdmission r lv a v room size pieces sp fs df order args callee
  exact ⟨_,rfl,pre,fun o rs H' trace tight kept allocs access now =>
    next w o rs H' (ret o rs H' trace tight kept allocs access now)⟩

end ProvableZdr.Llama2c.MapWeights
