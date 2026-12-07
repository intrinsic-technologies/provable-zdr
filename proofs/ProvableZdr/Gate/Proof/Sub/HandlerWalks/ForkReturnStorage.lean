import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkStorage
import ProvableZdr.Gate.Contracts.CallSetup.ForkMemory
import ProvableZdr.Gate.Contracts.Launch.ForkReply
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The memory inputs to the wrapper return, including the historical terminal wipe. -/
structure WrapperStorage (h : List Edge) (e : Edge) : Prop where
  images : Control.ImageLayout (h ++ [e]) e.after
  backing : Control.PrivateBacking e.after
  terminal : (Control.AtPause e.before ∨ ∃ z ∈ h, Control.AtPause z.before) →
    Control.filled e.after ByteScrub.terminal.dst.toNat (ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count) 0
  privateWrites : Control.PrivateWrites e.after.external

/-- Fork extends the backing store, while leaving every parent read intact. A descriptor
close can change the file tables while keeping the same space, store and inode pages. -/
theorem wrapper_storage_of_reads {h w} {e : Edge} (inv : Invariant installed h e.before w)
    {before after : Task} (old : e.before.external.task? pid1 = some before)
    (new : e.after.external.task? pid1 = some after) (home : after.space = before.space)
    (space : e.after.external.space? ⟨0⟩ = e.before.external.space? ⟨0⟩)
    (bound : e.before.external.backing.nextPage ≤ e.after.external.backing.nextPage)
    (reads : ∀ sp, e.before.external.space? ⟨0⟩ = some sp → ∀ a,
      sp.readByte? e.after.external.backing .read a = sp.readByte? e.before.external.backing .read a)
    (pages : ∀ p ∈ e.after.external.fileSystem.pages, p ∈ e.before.external.fileSystem.pages) :
    WrapperStorage h e := by
  have m := inv.endpoint.refined.machine
  have sid := m.images.taskSpace before old
  obtain ⟨arg,cfg,choice,sp,boot,vm,allocated,layout⟩ := m.images.source
  have image : Control.ImageLayout (h ++ [e]) e.after := by
    refine ⟨?_, arg, cfg, choice, sp, ?_, space.trans vm, Nat.le_trans allocated bound, ?_⟩
    · intro t found
      cases Option.some.inj (new.symm.trans found)
      exact home.trans sid
    · cases h <;> exact boot
    · intro seg member offset short
      obtain ⟨mapped,contents⟩ := layout seg member offset short
      exact ⟨mapped,fun ro inside => (reads sp vm _).trans (contents ro inside)⟩
  refine ⟨image, m.backingPages.of_frame space bound, ?_, ?_⟩
  · intro past a lo hi
    have zero := m.scrub.terminal past a lo hi
    unfold Control.gateByte at zero ⊢
    simpa only [old,new,home,sid,space,vm,bind,Option.bind,reads sp vm] using zero
  · exact ⟨fun sp at0 => m.privateWrites.anonymous sp (space ▸ at0),
      fun sp at0 a m' bp found write back member =>
        m.privateWrites.disjoint sp (space ▸ at0) a m' bp found write back (pages bp member)⟩

/-- A successful fork adds a private space for the child. Only space zero and its
reads are transported to the parent's wrapper; the refused fork keeps the whole store. -/
theorem fork_storage {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) : WrapperStorage h ⟨s,d,u,es⟩ := by
  rcases fork_observation_origin seen who nr with ⟨a,dec,p,hit,num⟩ | ⟨_,_,_,_,_,found,phase,num⟩
  case inr => exact (mi.pid1Ctx.blocked_number found phase num).elim
  change d = .reply a at dec
  subst d
  obtain ⟨r,dispatch,finish⟩ := launch_reply_dispatch inv hit step
  have number : Engine.syscallNumber p.entry.context = 57 := BitVec.eq_of_toNat_eq num
  obtain ⟨_,outcome,fs⟩ := KernelFrame.fork_result_storage mi p number dispatch
  -- PID 1's row is kept up to the `PF_NPROC_EXCEEDED` flag a successful fork clears.
  have parent := KernelFrame.ForkOutcome.parent outcome
  obtain ⟨v,ret⟩ : ∃ v, r.outcome = .returns v := by
    cases outcome with
    | refused _ why => obtain ⟨err,out⟩ := why; exact ⟨_,out⟩
    | made _ _ _ _ _ _ out => exact ⟨_,out⟩
  obtain ⟨caller,resumed⟩ := Contracts.Attempt.complete_returns ret (fun t row => by
    obtain ⟨t0,was,same⟩ := forkSettled_found parent row
    have quiet := inv.endpoint.pid1Quiet.not_pending was
    have notify := (mi.pid1.settled t0 was).notify
    exact ⟨(congrArg Task.signalPending same).trans quiet,(congrArg Task.rseqNotify same).trans notify⟩) finish
  obtain ⟨before,old,settled⟩ := forkSettled_found parent (Option.get_mem caller.present)
  have post : u.external = r.kernel.setTask pid1 {caller.task with phase := .user} := resumed ▸ rfl
  have new : u.external.task? pid1 = some {caller.task with phase := .user} := by simp [post,task?_setTask]
  apply wrapper_storage_of_reads (e := ⟨s,.reply a,u,es⟩) inv old new (by have h := congrArg Task.space settled; exact h)
  · change u.external.space? _ = _
    rw [post]
    change r.kernel.space? _ = _
    cases outcome with
    | refused same _ => rw [same]
    | @made n t proc sp ft born group _ _ _ made _ _ _ =>
      simp only [KernelData.space?, made.spaces,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
      split
      · rename_i eq
        have z : born.space.val = 0 := Std.LawfulEqCmp.eq_of_compare (cmp := compare) (α := Nat)
          (by simpa [compare,instOrdAddressSpaceId.ord] using eq)
        rw [made.space] at z
        change 1 + _ = 0 at z
        omega
      · rfl
  · change _ ≤ u.external.backing.nextPage
    rw [post]
    change _ ≤ r.kernel.backing.nextPage
    cases outcome with
    | refused same _ => rw [same]; exact Nat.le_refl _
    | made _ _ _ _ store _ _ => rw [store]; exact (CallSetup.fork_preserves_allocated ..).1
  · intro sp vm a
    change sp.readByte? u.external.backing .read a = _
    rw [post]
    change sp.readByte? r.kernel.backing .read a = _
    cases outcome with
    | refused same _ => rw [same]
    | made t row _ _ store _ _ =>
      have at0 := inv.endpoint.refined.machine.images.taskSpace _ t
      rw [at0] at row
      cases Option.some.inj (row.symm.trans vm)
      rw [store]
      exact CallSetup.fork_parent_read inv.endpoint.refined.machine vm a
  · intro bp present
    change bp ∈ u.external.fileSystem.pages at present
    simpa only [post,KernelData.setTask,fs] using present

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
