import ProvableZdr.Llama2c.MapWeights.TerminalExpiry
import ProvableZdr.Llama2c.MapWeights.Live
import ProvableZdr.Llama2c.MapWeights.StoreEndpoints

/-! # The mapper walk: grants, terminal segments and fault endpoints -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio

/-! ## Grants by allocation -/

def ptrOf (g : List Grant) (b : Allocation) : BitVec 64 := ((g.find? fun e => e.alloc==b).map Grant.ptr).getD 0
def traceOf (g : List Grant) (b : Allocation) : Replies := ((g.find? fun e => e.alloc==b).map Grant.trace).getD []

theorem find_of_nodup {g : List Grant} (nd : (g.map Grant.alloc).Nodup) {e : Grant} (he : e∈g) :
    g.find? (fun x => x.alloc==e.alloc)=some e := by
  induction g with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨absent,uniq⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp he with rfl|mem
    · simp
    · have ne : a.alloc≠e.alloc := by intro eq; exact absent (eq ▸ List.mem_map.mpr ⟨e,mem,rfl⟩)
      simp only [List.find?_cons,beq_eq_false_iff_ne.mpr ne]
      exact ih uniq mem

theorem ptrOf_mem {g : List Grant} (nd : (g.map Grant.alloc).Nodup) {e : Grant} (he : e∈g) : ptrOf g e.alloc=e.ptr := by
  unfold ptrOf; rw [find_of_nodup nd he]; rfl

theorem traceOf_mem {g : List Grant} (nd : (g.map Grant.alloc).Nodup) {e : Grant} (he : e∈g) :
    traceOf g e.alloc=e.trace := by
  unfold traceOf; rw [find_of_nodup nd he]; rfl

private theorem flatMapCongr {β : Type} {f h : Grant → List β} :
    ∀ (l : List Grant), (∀ e∈l, f e=h e) → l.flatMap f=l.flatMap h
  | [], _ => rfl
  | a::xs, eq => by
    simp only [List.flatMap_cons]
    rw [eq a List.mem_cons_self,flatMapCongr xs (fun e he => eq e (List.mem_cons_of_mem _ he))]

theorem flat_of_nodup {g : List Grant} (nd : (g.map Grant.alloc).Nodup) :
    (g.map Grant.alloc).flatMap (traceOf g)=observed g := by
  rw [List.flatMap_map]
  exact flatMapCongr g (fun e he => traceOf_mem nd he)

theorem Allocation.mem_all (a : Allocation) : a∈Allocation.all := by
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

theorem Allocation.all_nodup : Allocation.all.Nodup := by decide

/-! ## Terminal segments -/

theorem stopHere {K : Knows} {LL : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {t : Thread KernelData} (quiet : NoArmedTimer t.cursor.store) (q : Q acc t) :
    CallsSegment LL tid obs Q 0 acc t := by
  refine ⟨fun _ a u => NoArmedTimer u.cursor.store ∧ Q a u,fun _ _ _ ok => .inl ok.2,?_,quiet,q⟩
  intro _ _ _ u file opened state deadline _ ok found target armed
  exact (ok.1 file opened state deadline found target armed).elim

/-- The remaining run from thread `t`, after the grants `g`, ends where the mapper row does. -/
abbrev Walk {K : Knows} (LL : Lifting Img.image K) (p : Plan) (s : Frames) {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (n : Nat) (g : List Grant) (t : Thread KernelData) :=
  CallsSegment LL p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) n
    (base++callsObserved obs (observed g)) t

theorem grants_nodup {g : List Grant} {a : Allocation} {after : List Allocation}
    (order : g.map Grant.alloc++a::after=Allocation.all) : (g.map Grant.alloc++[a]).Nodup := by
  have nd := Allocation.all_nodup
  rw [←order,show g.map Grant.alloc++a::after=(g.map Grant.alloc++[a])++after by simp] at nd
  exact (List.nodup_append.mp nd).1

/-- **A null result's first store ends the run** with every grant's replies. -/
theorem faultEnd {K : Knows} (LL : Lifting Img.image K)
    {p : Plan} {s : Frames} {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    {g : List Grant} {a : Allocation} {after : List Allocation} (order : g.map Grant.alloc++a::after=Allocation.all)
    (nonzero : ∀ e∈g, e.ptr≠0) (traces : ∀ e∈g, HeapTrace (some p.tid) replyRule e.trace)
    {rs : Replies} (trace : HeapTrace (some p.tid) replyRule rs) {u : Thread KernelData}
    (pc : Thread.pc Img.image u=some a.faultPC) (regs : a.NullOperands u)
    (hole : (Memory.space u.cursor.store).mappingAt? 0=none) (stuck : u.step Img.image=.stuck)
    (task : CallsTaskEntry u.cursor.store p.tid)
    (failedAfter : ExpiryLocalImage Img.image → ∀ k, TimersExpired u.cursor.store k → (u.withStore k).step Img.image = .stuck)
    (fatal : Fatal u.cursor.store p.tid) :
    Walk LL p s obs base 0 (g++[⟨a,0,rs⟩]) u := by
  let G := g++[⟨a,0,rs⟩]
  have mapped : G.map Grant.alloc=g.map Grant.alloc++[a] := by simp [G]
  have nd : (G.map Grant.alloc).Nodup := by rw [mapped]; exact grants_nodup order
  have history : Fault p p.tid u (observed G) := by
    refine ⟨rfl,g.map Grant.alloc,a,after,traceOf G,ptrOf G,order.symm,?_,?_,?_,?_,pc,hole⟩
    · intro b hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      rw [ptrOf_mem nd (List.mem_append_left _ he)]; exact nonzero e he
    · exact ptrOf_mem (e:=⟨a,0,rs⟩) nd (List.mem_append_right _ List.mem_cons_self)
    · rw [←mapped]; exact (flat_of_nodup nd).symm
    · intro b hb
      rw [←mapped] at hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
      rw [traceOf_mem nd he]
      rcases List.mem_append.mp he with old|new_
      · exact traces e old
      · obtain rfl := List.mem_singleton.mp new_; exact trace
  apply stopAfterExpiries (Allocation.endAt a obs base pc regs hole stuck task fatal history)
  intro loc k expired
  have rest := timers_rest expired
  have space := congrArg Memory.space rest
  change Memory.space k = Memory.space u.cursor.store at space
  have current := congrArg KernelData.current rest
  have tasks := congrArg KernelData.tasks rest
  have processes := congrArg KernelData.processes rest
  have notifying := congrArg KernelData.notifyingChild rest
  have sockets := congrArg KernelData.sockets rest
  have nextTask : CallsTaskEntry k p.tid := task.of_tasks current tasks
  have nextFatal : Fatal k p.tid :=
    ⟨fatal.staged.of_same tasks processes notifying sockets, space.symm ▸ fatal.low⟩
  obtain ⟨tid, before, site, after, tr, ptr, order, nz, zero, replies, traces, atSite, unmapped⟩ := history
  exact Allocation.endAt a obs base pc regs (space.symm ▸ hole) (failedAfter loc k expired) nextTask nextFatal
    ⟨tid, before, site, after, tr, ptr, order, nz, zero, replies, traces, atSite, space.symm ▸ unmapped⟩

end ProvableZdr.Llama2c.MapWeights
