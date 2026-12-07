import ProvableZdr.Llama2c.MapWeights.EmbeddingSite
import ProvableZdr.Llama2c.MapWeights.HeapExpiry
import ProvableZdr.Llama2c.MapWeights.MapperPoint

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng ScratchDepth.Interior Llama2c.Calls Img

theorem Live.afterTimers {p g H m k} (h : Live p g H m) (times : TimersExpired m k) : Live p g H k := by
  induction times with
  | refl => exact h
  | @expire k₀ k₁ file opened state deadline time found target armed _ ih =>
    apply ih
    have shutdown : ReadCheckpoint.ExitFrame p.outer.mem (expiredKernel k₀ file state deadline time) :=
      h.shutdown.trans ⟨⟨fun _ _ _ rd => readable_expired rd,fun wr => writable_expired wr,
        fun rd => readable_expired rd,fun wr => writable_expired wr,fun _ _ _ _ => rfl⟩,
        ReadCheckpoint.ExitProcess.tables rfl rfl rfl rfl rfl rfl⟩
    exact ⟨heapHereExpiry h.heap time found target armed,h.sentinels,h.frame,
      ⟨h.perms.zero,h.perms.foreign,h.perms.code,h.perms.fileMappings,h.perms.pipes,
        fun f => (h.perms.fault f).timers ((TimersExpired.refl k₀).appendExpiry time found target armed)⟩,h.initial,
      h.kernel.trans (readerKernelExpiry time found target armed),h.task.of_tasks rfl rfl,
      h.allocs,h.nonzero,h.traces,writable_expired h.object,
      ⟨h.fatal.staged.of_same rfl rfl rfl rfl,h.fatal.low⟩,shutdown,h.base,h.charges⟩

theorem AtEmbedding.afterTimers {p tok H v m k} (h : AtEmbedding p tok H v m)
    (times : TimersExpired m k) : AtEmbedding p tok H v k := by
  induction times with
  | refl => exact h
  | expire time found target armed _ ih =>
    apply ih
    exact {h with live := h.live.afterTimers ((TimersExpired.refl _).appendExpiry time found target armed)}

theorem AtEmbedding.callPieces {p tok H v m} (h : AtEmbedding p tok H v m) (r : Ready p) :
    ∀ x ∈ Allocation.embedding.writes v ++ [(word v 4-8,8)], Piece p [tok] x := by
  have bytes : tok.alloc.bytes = 16 := h.kind ▸ rfl
  obtain ⟨low,high,above,objAbove,objTop⟩ := r.geo
  obtain ⟨bound,_⟩ := h.live.grantGeo r (e:=tok) List.mem_cons_self
  rw [bytes] at bound
  intro x hx
  simp only [Allocation.writes,h.desc,h.obj,h.sp,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false] at hx
  unfold Piece
  rcases hx with ((rfl|rfl|rfl)|rfl)
  · right; right; exact ⟨tok,List.mem_cons_self,by rw [bytes]; goal_omega⟩
  · right; left; goal_omega
  · left; goal_omega
  · left; goal_omega

/-- Lift a timer history of the pushed malloc frame back through the mapper's
    stores. Timer lookup and deadlines are independent of the backing bytes. -/
theorem Allocation.beforePushTimers {a v m k} (times : TimersExpired (Allocation.pushed a v m) k) :
    ∃ m', TimersExpired m m' ∧ a.pushed v m' = k := by
  generalize root : a.pushed v m = start at times
  induction times generalizing m with
  | refl => exact ⟨m,.refl _,root⟩
  | expire time found target armed prior ih =>
    subst_vars
    rename_i k' file opened state deadline
    have fields : (a.pushed v m).openFiles = m.openFiles := by
      obtain ⟨b,eqn⟩ := (Allocation.pushFrame a v m).eq
      rw [eqn]
    have comm : a.pushed v (expiredKernel m file state deadline time) =
        expiredKernel (a.pushed v m) file state deadline time := by
      cases a with
      | embedding => simp only [pushed,prepared,memStore_expiredKernel]
      | descriptor f => cases f <;> simp only [pushed,prepared,memStore_expiredKernel] <;> rfl
    obtain ⟨m',expired,eqn⟩ := ih comm
    exact ⟨m',.expire time (fields ▸ found) target armed expired,eqn⟩

/-- Reconstruct the physical callee store, using the original arguments and
    stack. This gives the caller the pre-push state that generated that store. -/
theorem Allocation.enterAfterTimers {a v m w s t u} (enter : Thread.enterFn image "malloc" w
    (Allocation.pushed a v m) (a.frames s) = some t) (shift : Shifted t u) :
    ∃ m', TimersExpired m m' ∧
      Thread.enterFn image "malloc" w (a.pushed v m') (a.frames s) = some u ∧
      u.cursor.store = a.pushed v m' := by
  have lookup : image.func "malloc" = some (Fn.malloc.ir place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  rw [Thread.enterFn_of_func lookup] at enter
  cases enter
  obtain ⟨k,times,rfl⟩ := shift
  obtain ⟨m',history,eqn⟩ := Allocation.beforePushTimers times
  exact ⟨m',history,by rw [Thread.enterFn_of_func lookup,eqn]; rfl,eqn.symm⟩

end ProvableZdr.Llama2c.MapWeights
