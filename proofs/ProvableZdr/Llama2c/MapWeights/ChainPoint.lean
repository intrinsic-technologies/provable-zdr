import ProvableZdr.Llama2c.MapWeights.DescriptorScope
import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.TokenHandoff

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img Img.Fn.memory_map_weights

/-- Common inputs at the enclosing row, and the kernel projection of the
    caller frame at a reached instruction or allocator entry. -/
structure ChainFrame {l row} (p : Plan) (ds : List Decision) (F : CallerFrame l instrs (RowStop l .weights row))
    (reserve : Nat) : Prop where
  ready : Ready p
  tid : p.tid = l.tid
  env : p.env = heapEnv l
  entry : ∃ H₀, CutState l .weights ds H₀
  outer : p.outer.rsp = reg (atPrefix l ds) .rsp
  memory : p.outer.mem = (atPrefix l ds).external
  room : F.expiryBudget ≤ reserve
  store : ∀ {q x}, (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = x.machine →
    F.holds x → FaultExit.StoreInputs l reserve x

/-- A continuation from any decision prefix at the indicated mapper
    cursor, including a cursor reached after one or more timer expiries. -/
def ChainAt {l row} (F : CallerFrame l instrs (RowStop l .weights row)) (ds : List Decision)
    (ns : List Nat) (H : HeapState) (t : Thread KernelData) (budget : Nat) : Prop :=
  H.dataBase = (firstHeap l).dataBase → ∀ {q x}, MapperPoint F ds ns H t q x →
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine budget

namespace ChainFrame
variable {l row p ds reserve} {F : CallerFrame l instrs (RowStop l .weights row)}

theorem span {ns H first last b n} (c : ChainFrame p ds F reserve) (room : reserve ≤ b)
    (path : MapperSteps n first last) (finish : ChainAt F ds ns H last b) :
    ChainAt F ds ns H first (b+n) := by
  intro base q x point
  obtain ⟨k,le,steps,names⟩ := path
  have hand := point.prepend steps names (Nat.le_trans c.room room) (fun end_ => finish base end_)
  exact ⟨hand.game.weaken (by omega),hand.sites⟩

/-- Compose the ordinary span after an actual first RET. A null allocation
    takes the concrete fatal-store path. A successful one keeps the same
    heap history through to the next block. -/
theorem landed {g H a v m w o rs J s bound label body next ns budget}
    (c : ChainFrame p ds F reserve) (room : reserve ≤ budget)
    (out : CallOut p g H a v m w o rs J) (landing : Landing a s o bound label body next)
    (finish : ∀ v' m', next v' m' → ChainAt F ds ns J (block label body v' m' s) budget) :
    ChainAt F ds ns J (block (a.callLabel+1) a.resumeBody o.values o.store s) (budget+bound) := by
  rcases landing with ⟨_,u,path,stuck⟩ | ⟨v',m',path,post⟩
  · apply c.span room path
    intro _ q x point
    obtain ⟨_,run,k,times,rfl⟩ := point.running
    have body := Locality.cursor (running_relation point.agrees run).boundary stuck.name
    obtain ⟨_,eqn⟩ := stuck.store
    have task : CallsTaskEntry u.cursor.store l.tid := by rw [eqn,←c.tid]; exact out.task.of_tasks rfl rfl
    have fatal : Fatal u.cursor.store l.tid := by rw [eqn,←c.tid]; exact out.fatal.backing _
    have cursor := (stuck.storeCursor body task fatal).shifted ⟨k,times,rfl⟩
    have h := (c.store point.exhausted point.state point.held).indexed (dest:=.weightsBack)
      (stop:=RowStop l .weights row) point.state (F.safe point.held) point.agrees run point.only cursor
    exact ⟨h.game.weaken room,h.sites⟩
  · exact c.span room path (finish v' m' post)

end ChainFrame

theorem Allocation.callLength (a : Allocation) : max 1 (((ir π).counts a.callLabel).length-0) ≤ 16 := by
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

set_option maxRecDepth 16000 in
theorem Allocation.CalleeAt.afterTimers {a v m w k} (h : Allocation.CalleeAt a v m w)
    (times : TimersExpired m k) : a.CalleeAt v k w := by
  induction times with
  | refl => exact h
  | expire time found target armed _ ih =>
    apply ih
    refine ⟨h.rbx,h.rbp.trans ?_,h.r13,h.r14.trans ?_,h.r15.trans ?_⟩
    all_goals
      cases a with
      | embedding => rfl
      | descriptor f => cases f <;>
          simp only [rbpOf,r14Of,r15Of,prepared,memStore_expiredKernel] <;> rfl

/-- Execute the caller block, admit the actual timer-shifted invocation,
    and resume at its exact first RET with the selected heap. -/
theorem ChainFrame.malloc {l row p ds reserve} {F : CallerFrame l instrs (RowStop l .weights row)}
    {g H a v m s budget} (c : ChainFrame p ds F reserve) (room : reserve ≤ budget)
    (admits : ∀ {k}, TimersExpired m k → ∃ after, SiteInputs p g H a v k after ∧ MapperFirstReturn p g H a v k)
    (resume : ∀ {k w o rs J}, TimersExpired m k → CallOut p g H a v k w o rs J →
      ChainAt F ds (g.map (fun e => e.alloc.bytes) ++ [a.bytes]) J
        (block (a.callLabel+1) a.resumeBody o.values o.store s) budget) :
    ChainAt F ds (g.map (fun e => e.alloc.bytes)) H (block a.callLabel a.callBody v m s)
      ((budget+(callsBudget image "malloc" (mallocSpec replyRule) 0+1))+16) := by
  obtain ⟨_,start,_⟩ := admits (.refl m)
  obtain ⟨w,step,args,callee⟩ := Allocation.mallocEntryAt start.room s
  have found : image.func "malloc" = some (Fn.malloc.ir place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  obtain ⟨t,entered⟩ : ∃ t, Thread.enterFn image "malloc" w (a.pushed v m) (a.frames s) = some t := by
    rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
  rw [entered] at step
  apply c.span (Nat.le_trans room (Nat.le_add_right _ _))
    (MapperSteps.blockAt lookup step a.callLength)
  intro base q x point
  obtain ⟨actual,run,shift⟩ := point.running
  obtain ⟨k,times,actualEntry,store⟩ := Allocation.enterAfterTimers entered shift
  obtain ⟨_,site,first⟩ := admits times
  have pushed := site.live.stores c.ready (Allocation.pushFrame a v k) site.pieces
  have mem : (atPrefix l q).external = a.pushed v k :=
    (congrArg (fun z : KernelState => z.external) point.state).trans ((running_relation point.agrees run).store.symm.trans store)
  have heap : HeapAt l q H := ⟨mem ▸ c.env ▸ pushed.heap.inv,base,point.history⟩
  obtain ⟨_,cut⟩ := c.entry
  apply first c.tid cut c.outer c.memory args (callee.afterTimers times) F point.held actualEntry
    point.agrees run point.only (c.store point.exhausted point.state point.held).sockets point.exhausted
    point.state heap c.env point.paid point.closed (Nat.le_trans c.room room)
  intro finish y o rs J ex state held agree runs alone out returned paid closed
  exact resume times out returned.base
    ⟨ex,state,held,agree,⟨_,runs,.start _⟩,alone,paid,closed,returned.history⟩

end ProvableZdr.Llama2c.MapWeights
