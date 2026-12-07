import ProvableZdr.Gate.Contracts.Wire.CreditBlock
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFetch

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.Control

/-- Either measured wrapper RET can be parked off the processor. A timer
sample may change the clock while all image, backing and file data stays fixed. -/
theorem away_wrapper_machine {h w} {e : Edge} {old : Task} {ph : Task.Phase} {ret : BitVec 64}
    (inv : Invariant installed h e.before w)
    (pre : e.before.external.task? pid1 = some old)
    (found : e.after.external.task? pid1 = some {old with phase := ph})
    (spaces : e.after.external.spaces = e.before.external.spaces)
    (backing : e.after.external.backing = e.before.external.backing)
    (files : e.after.external.fileSystem = e.before.external.fileSystem)
    (away : e.after.external.current ≠ some pid1) (wrapper : ret = 0x400170 ∨ ret = 0x40034b)
    (pc : ∀ ctx, scrubContext e.after = some ctx → ctx.RIP = ret)
    (guardAway : ¬PauseGuardCut e.after) : MachineControl (h ++ [e]) e.after := by
  let m := inv.endpoint.refined.machine
  have offStos : ret.toNat ∉ ReleasePC.stos := by rcases wrapper with rfl | rfl <;> decide
  have offPause : ret.toNat ∉ ReleasePC.pauseLoop := by rcases wrapper with rfl | rfl <;> decide
  have below : ret.toNat < 0x4011b1 := by rcases wrapper with rfl | rfl <;> decide
  have off : ¬selected e.after := fun sel => away sel.1
  have bytes (a : Nat) : gateByte e.after a = gateByte e.before a := by
    simp only [gateByte,found,pre,KernelData.space?,spaces,backing,bind,Option.bind]
  have preserve {a b v} (before : filled e.before a b v) : filled e.after a b v :=
    fun addr lo hi => (bytes addr).trans (before addr lo hi)
  have scrub : ScrubProgress (h ++ [e]) e.after := by
    constructor
    · intro ctx live site
      rw [pc ctx live] at site
      exact (offStos site).elim
    · intro pre edge tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
      · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
        exact preserve progress.observed
      · have eqn : h ++ [e] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
        exact m.scrub.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live site a n v progress
    · intro paused
      apply preserve
      apply m.scrub.terminal
      rcases paused with ⟨ctx,live,site⟩ | ⟨z,member,pause⟩
      · rw [pc ctx live] at site
        exact (offPause site).elim
      · rcases List.mem_append.mp member with past | last
        · exact .inr ⟨z,past,pause⟩
        · obtain rfl := List.mem_singleton.mp last
          exact .inl pause
    · exact fun guard => (guardAway guard).elim
  have images : ImageLayout (h ++ [e]) e.after := by
    obtain ⟨arg,cfg,choice,vm,boot,atVM,bound,map⟩ := m.images.source
    refine ⟨?_,arg,cfg,choice,vm,?_,?_,backing ▸ bound,?_⟩
    · intro t lookup
      obtain rfl := Option.some.inj (found.symm.trans lookup)
      exact m.images.taskSpace old pre
    · cases h <;> exact boot
    · simpa only [KernelData.space?,spaces] using atVM
    · simpa only [backing] using map
  have dispatcher : DispatcherFrame e.after := by
    have small (ctx) (live : scrubContext e.after = some ctx) : ctx.RIP.toNat < 0x4011b1 :=
      pc ctx live ▸ below
    constructor
    · intro ctx live range
      have := small ctx live
      omega
    · intro ctx live range
      have := small ctx live
      rcases range with range | range
      · omega
      · rw [range] at this; contradiction
    · intro ctx live target ret atPC
      have lower : ∀ row ∈ ReleasePC.cryptoCalls, 0x4011b1 ≤ row.1 := by decide +kernel
      exact (Nat.not_le_of_gt (small ctx live) (lower _ atPC)).elim
    all_goals
      intro ctx live site
      rw [pc ctx live] at site
      rcases wrapper with rfl | rfl <;> contradiction
  have priv : PrivateWrites e.after.external := by
    constructor
    · simpa only [KernelData.space?,spaces] using m.privateWrites.anonymous
    · simpa only [KernelData.space?,spaces,files] using m.privateWrites.disjoint
  refine ⟨fun _ => Cleanup.gate_code_in_image images,?_,fun a => (off a).elim,
    fun a => (off a).elim,fun a => (off a).elim,fun a => (off a).elim,scrub,images,dispatcher,priv,
    m.backingPages.of_frame (by simp only [KernelData.space?,spaces]) (by rw [backing]; exact Nat.le_refl _)⟩
  intro initial cur fromBoot now x member
  apply m.mappings initial cur (by cases h <;> exact fromBoot) _ x member
  simpa only [KernelData.space?,spaces] using now

/-- A socket update with PID 1 off the processor preserves machine control
when its only possible saved user PC is the write RET. -/
theorem ready_away_machine {h w} {e : Edge}
    (inv : Invariant installed h e.before w) (frame : PacketKernelUpdate e.before e.after)
    (away : e.after.external.current ≠ some pid1)
    (pc : ∀ ctx, scrubContext e.after = some ctx → ctx.RIP = 0x400170)
    (guardAway : ¬PauseGuardCut e.after) : MachineControl (h ++ [e]) e.after := by
  obtain ⟨⟨old,ph,cur,sockets,pre,_,update⟩⟩ := frame
  apply away_wrapper_machine (old := old) (ph := ph) inv pre _ _ _ _ away (.inl rfl) pc guardAway
  · rw [update,task?_setTask]; rfl
  all_goals rw [update]; rfl

/-- A credit-blocked sender has no saved user context or pending pause. -/
theorem credit_block_machine {h w} {e : Edge} {c ch f stop}
    (inv : Invariant installed h e.before w) (frame : PacketKernelUpdate e.before e.after)
    (blocked : CreditBlock e.after c ch f stop) : MachineControl (h ++ [e]) e.after := by
  obtain ⟨task,entry,it,found,phase,_⟩ := blocked.held
  have empty : scrubContext e.after = none := by simp [scrubContext,found,phase]
  apply ready_away_machine inv frame blocked.away
  · intro ctx live; simp [empty] at live
  · rintro (⟨ctx,live,_⟩ | ⟨t,ent,lookup,pending,_⟩)
    · simp [empty] at live
    · obtain rfl := Option.some.inj (found.symm.trans lookup)
      rw [phase] at pending
      rcases pending with sys | pause
      · cases sys
      · cases pause

end ProvableZdr.Gate.Contracts.Wire
