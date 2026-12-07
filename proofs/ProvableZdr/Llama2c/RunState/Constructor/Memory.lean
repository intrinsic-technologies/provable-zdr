import ProvableZdr.Llama2c.RunState.KernelPath
import ProvableZdr.Llama2c.RunState.Constructor.Footer
import ProvableZdr.Llama2c.RunState.Constructor.Snapshot
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.RunState.Constructor
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint AllInjective KeptBytes savedControls)
open Mallocng Llama2c.Calls Musl.Stdio

structure Caller where
  call : Call
  env : HeapEnv
  initial : HeapState
  tp : BitVec 64
  tid : Tid
  session : Musl.Stdio.Session
  above : Nat
  fixed : List Range

abbrev Caller.keeps (p : Caller) := keep p.call p.fixed
abbrev Caller.here (p : Caller) (m : KernelData) (H : HeapState) :=
  HeapHere p.env H p.tp p.keeps m p.call.rsp 1184 p.above

/-- Read-only words throughout the walk, starting immediately after the prologue. -/
def Caller.retained (p : Caller) := saveRange p.call :: configRange p.call :: p.fixed

structure Entry (p : Caller) (timers : Prop := NoArmedTimer (saved p.call)) : Prop where
  layout : Layout p.call p.above
  code : p.env.code=Img.code
  codeForeign : ∀ a∈p.env.code, FileHeap.Foreign p.env a.1 1
  stack : FileHeap.Foreign p.env (p.call.rsp-1184) (1184+p.above)
  tls : FileHeap.Foreign p.env p.tp 8
  errno : FileHeap.Foreign p.env (errnoAddr p.tp) 4
  errnoOut : Outside p.call.rsp 1184 p.above (errnoAddr p.tp) 4
  aligned : p.call.rsp.toNat % 16=8
  fs : word p.call.args 53=p.tp
  direction : p.call.args[22].get 1=0
  task : p.call.mem.current=some p.tid
  bounded : p.call.ret.toNat<Memory.userLimit
  saves : StackWords.Room 6 p.call
  config : Config p.call (saved p.call)
  here : p.here (saved p.call) p.initial
  object : Writable Img.code (saved p.call) (word p.call.args 7) 128
  live : ∃ q n, (q,n)∈p.initial.allocs
  quiet : timers
  fixedApart : ∀ a∈p.fixed, ∀ r, Piece p.call r → NumDisjoint a r
  prelude : BytesKept p.call.mem (saved p.call) (p.fixed++p.initial.allocs)
  keepScratch : ∀ r∈p.keeps, NumDisjoint r (p.call.rsp-1184,callocScratch)

structure MemoryAt (p : Caller) (H : HeapState) (m : KernelData) : Prop where
  here : p.here m H
  object : Writable Img.code m (word p.call.args 7) 128
  live : ∃ q n, (q,n)∈H.allocs
  retained : BytesKept (saved p.call) m p.retained
  kernel : KernelPath (saved p.call) m
  permissions : MapWeights.Permissions p.env (saved p.call) m
  initialOwned : ∀ a∈p.initial.allocs, a∈H.allocs
  initialBytes : BytesKept (saved p.call) m p.initial.allocs

structure At (p : Caller) (label : Nat) (v : Regs) (m : KernelData) (H : HeapState) (g : Grants) : Prop extends MemoryAt p H m where
  sp : word v 4=p.call.rsp-120
  obj : word v 3=word p.call.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.call.args
  regs : RegisterFacts p.call (pointers g) (atLabel label) v
  cells : CellFacts p.call (pointers g) (atLabel label).cells m
  order : g.map Grant.field=Field.all.take (label-1)

theorem Entry.start {timers : Prop} {p} (h : Entry p timers) {v} (r : Started p.call v) :
    At p 1 v (saved p.call) p.initial [] :=
  ⟨⟨h.here,h.object,h.live,ByteFrame.keptRefl _ _,.refl _,MapWeights.Permissions.kept (KeptBytes.refl _ []),fun _ ha => ha,ByteFrame.keptRefl _ _⟩,
    r.sp,r.state,r.direction ▸ h.direction,r.controls,initial_regs r,initial_cells _,rfl⟩

theorem Entry.retainedApart {timers : Prop} {p} (h : Entry p timers) {r} (piece : Piece p.call r) :
    ∀ a∈p.retained, NumDisjoint a r := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|rest
  · exact h.layout.saveApart piece
  rcases List.mem_cons.mp rest with rfl|mem
  · exact h.layout.configApart piece
  · exact h.fixedApart _ mem _ piece

theorem Entry.retainedBound {timers : Prop} {p} (h : Entry p timers) : ∀ a∈p.retained, a.1.toNat+a.2≤Memory.userLimit := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|rest
  · change (p.call.rsp-48).toNat+56≤_
    rw [h.layout.base48];have := h.layout.deep;have := h.layout.above;have := h.layout.limit;omega
  rcases List.mem_cons.mp rest with rfl|mem
  · exact Nat.le_trans h.layout.configEnd (Nat.le_trans (Nat.le_add_right _ _) h.layout.limit)
  · have member : a∈p.keeps := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    have bound := (h.here.keepMapped a member).1
    omega

theorem MemoryAt.stores {timers : Prop} {p H m m' W} (h : Entry p timers) (s : MemoryAt p H m) (edit : KeptBytes m m' W)
    (pieces : ∀ x∈W, Piece p.call x) : MemoryAt p H m' := by
  have inside (x) (hx : x∈W) := h.layout.pieceWithin (pieces x hx)
  obtain ⟨q,n,owned⟩ := s.live
  have untouched := ByteFrame.keptApart edit s.here.window.injective h.retainedBound
    (fun x hx => Nat.le_trans (inside x hx).2 s.here.window.read.1)
    (fun _ ha x hx => h.retainedApart (pieces x hx) _ ha)
  have initialBytes := ByteFrame.keptApart edit s.here.window.injective
    (fun a ha => (FileHeap.allocationAccess s.here.inv (s.initialOwned a ha)).1.1)
    (fun x hx => Nat.le_trans (inside x hx).2 s.here.window.read.1) (R := p.initial.allocs)
    (fun a ha x hx => alloc_foreign s.here.inv (s.initialOwned a ha) (by
      obtain ⟨r,hr,lo,hi⟩ := h.stack
      exact ⟨r,hr,Nat.le_trans lo (inside x hx).1,Nat.le_trans (inside x hx).2 hi⟩))
  exact ⟨s.here.keptSafe (initOfAlloc s.here.inv owned) edit (fun x hx => safeWithin s.here (inside x hx)),
    edit.writable s.object,⟨q,n,owned⟩,ByteFrame.keptTrans s.retained untouched,s.kernel.stores edit,
    s.permissions.trans (MapWeights.Permissions.kept edit),s.initialOwned,ByteFrame.keptTrans s.initialBytes initialBytes⟩

/-- The checkpoint mapping, transformer weights and original allocations keep their entry bytes. -/
theorem MemoryAt.incoming {timers : Prop} {p H m} (a : MemoryAt p H m) (h : Entry p timers) :
    BytesKept p.call.mem m (p.fixed++p.initial.allocs) := by
  apply ByteFrame.keptTrans h.prelude;intro r hr
  rcases List.mem_append.mp hr with kept|owned
  · exact a.retained _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ kept))
  · exact a.initialBytes _ owned

theorem MemoryAt.room {timers : Prop} {p H m v} (h : Entry p timers) (s : MemoryAt p H m)
    (sp : word v 4=p.call.rsp-120) (obj : word v 3=word p.call.args 7) : Field.Room v m := by
  have w := s.here.window
  have low := h.layout.deep
  have base := h.layout.base120
  refine ⟨?_,?_,?_⟩
  · intro off _ bound;rw [obj]
    have addr := toNat_add_ofNat s.object.1 (show off<128 by omega)
    exact s.object.sub (by rw [addr];omega) (by rw [addr];omega)
  · intro off n bound;rw [sp]
    have addr : (p.call.rsp-120+BitVec.ofNat 64 off).toNat=(p.call.rsp-120).toNat+off :=
      toNat_add_small (by have := h.layout.high;unfold Memory.userLimit at *;omega)
    apply w.write.sub <;> rw [addr,w.base] <;> omega
  · rw [sp,show p.call.rsp-120-8=p.call.rsp-128 by bv_omega]
    exact w.writeAt (k:=128) (by decide) (by decide)

theorem MemoryAt.cellAccess {timers : Prop} {p H m} (h : Entry p timers) (s : MemoryAt p H m) :
    WritableCells p.call m ∧ ReadableCells p.call m := by
  have inside (a : Cell) := h.layout.pieceWithin (a.piece h.layout)
  refine ⟨?_,fun a => s.here.window.read.sub (inside a).1 (inside a).2⟩
  intro a
  have part := a.part h.layout.toGeometry
  cases tag : a.span.1 with
  | true =>
    simp only [tag,ite_true] at part
    exact s.object.sub part.1 part.2
  | false =>
    simp only [tag,Bool.false_eq_true,ite_false] at part
    have sub : Writable Img.code m (p.call.rsp-120) 72 := s.here.window.writeAt (k:=120) (by decide) (by decide)
    exact sub.sub part.1 part.2

theorem MemoryAt.config {timers : Prop} {p H m} (h : Entry p timers) (s : MemoryAt p H m) : Config p.call m := by
  intro off val member
  have fit : off+4≤28 := by simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member;omega
  have rd := (s.here.keepMapped _ (by simp [Caller.keeps,keep] : configRange p.call∈p.keeps))
  change Readable m (word p.call.args 6) 28 at rd
  have addr := toNat_add_ofNat rd.1 (show off<28 by omega)
  exact ⟨rd.sub (by rw [addr];omega) (by rw [addr];omega),
    (ByteFrame.keptLoad s.retained (b:=word p.call.args 6) (n:=28) (by simp [Caller.retained,configRange]) fit).trans (h.config _ _ member).2⟩

end ProvableZdr.Llama2c.RunState.Constructor
