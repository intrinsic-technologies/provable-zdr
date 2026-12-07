import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import ProvableZdr.Gate.Contracts.Cleanup.ScrubFrame

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86.UserProcess X86Proofs Control

/-- Successor of the terminal REP in the shared scrub invariant. The continuing
iteration retains observability through the last page. The final iteration
establishes the complete zero region at the pause cut. -/
theorem terminal_scrub_progress {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      ScrubProgress (h ++ [⟨s,.run i,u,[]⟩]) u := by
  let prior := inv.endpoint.refined.machine.scrub
  obtain ⟨n,u,inside,dst,run,rip,ptr,count,low,dir,_,store,zero⟩ := terminal_scrub_iteration inv active pc i
  obtain ⟨ref,_,_⟩ := inv.endpoint.refined.machine.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have user : ref.task.phase = .user := by
    have live := ref.user
    change ref.task.phase.isUser = true at live
    cases e : ref.task.phase <;> simp_all [Task.Phase.isUser]
  have context := Control.activeContext active.1 active.2
  have storeData := store.trans (Memory.writeByte_eq _ _ _)
  have task' : u.external.task? pid1 = some ref.task := by rw [storeData]; exact task
  have selected : u.external.current = some pid1 := by rw [storeData]; exact active.1
  let ctx := Machine.ThreadContext.capture u
  have context' : scrubContext u = some ctx := Control.activeContext selected (by
    simp [task', user, Task.Phase.isUser])
  obtain ⟨start, size, byte, p⟩ := prior.stos _ context (by change s.RIP.toNat ∈ _; rw [pc]; decide)
  obtain ⟨rfl,rfl,rfl⟩ := terminal_region p.region pc
  have forward : ctx.RFLAGS.DF = 0 := dir.trans p.forward
  have readRest (a : Nat) (ge : 0x408000+n ≤ a) (lt : a < 0x408000+0x14c728) :
      (gateByte u a).isSome = true := by
    rw [scrub_readable_iff store]
    exact p.readableRest a (dst ▸ ge) lt
  have observed : filled u 0x408000 (0x408000+(n+1)) 0 := by
    intro a ge lt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    exact gateByte_of_memory (zero j (Nat.lt_of_add_lt_add_left lt))
  let edge := Edge.mk s (.run i) u []
  refine ⟨u,run,?_,?_,?_,?_⟩
  · intro c source member
    obtain rfl := Option.some.inj (source.symm.trans context')
    by_cases done : n+1 = 0x14c728
    · simp only [done, ↓reduceIte] at rip
      change u.RIP.toNat ∈ _ at member
      rw [rip] at member
      exact ((by decide : (BitVec.ofNat 64 ReleasePC.pause).toNat ∉ ReleasePC.stos) member).elim
    · simp only [done, ↓reduceIte] at rip
      have right : ctx.RIP = ByteScrub.terminal.pc := rip
      have width : stosWidth ctx.RIP.toNat = 1 := by rw [right]; rfl
      have remaining : stosRemaining ctx = (ctx.get .rcx).toNat := by
        unfold stosRemaining
        rw [right]
        rfl
      have positive : 0 < (ctx.get .rcx).toNat := by change 0 < (rcx.read u).toNat; rw [count]; omega
      refine ⟨0x408000,0x14c728,0,⟨.inr (.inl ⟨.terminal,right,rfl,rfl,rfl⟩),fun _ => positive,
        forward,?_,?_,?_,by decide,?_,?_,?_⟩⟩
      · intro j bound
        rw [width] at bound
        obtain rfl : j = 0 := by omega
        simp only [Nat.pow_zero, Nat.div_one]
        apply UInt8.toBitVec_inj.mp
        exact low
      · exact ptr ▸ Nat.le_add_right _ _
      · rw [remaining]
        change (rdi.read u).toNat + (rcx.read u).toNat = _
        rw [ptr, count]
        omega
      · exact ptr ▸ observed
      · intro _ j bound
        rw [width] at bound
        obtain rfl : j = 0 := by omega
        change (gateByte u ((rdi.read u).toNat+0)).isSome = true
        rw [ptr, Nat.add_zero]
        exact readRest _ (by omega) (by omega)
      · intro a ge lt
        change (rdi.read u).toNat ≤ a at ge
        rw [ptr] at ge
        exact readRest a (by omega) lt
  · intro pre e tail hist peer c source site start size byte prog
    rcases List.eq_nil_or_concat tail with rfl | ⟨priorTail,last,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp hist
      exact (peer i rfl active.1).elim
    · have decomp : h ++ [edge] = (pre ++ e :: priorTail) ++ [last] := by
        simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using hist
      exact prior.peer pre e priorTail (List.append_singleton_inj.mp decomp).1
        peer c source site start size byte prog
  · intro ever
    by_cases done : n+1 = 0x14c728
    · rw [done] at observed
      exact observed
    · simp only [done, ↓reduceIte] at rip
      have history : ∃ e ∈ h, AtPause e.before := by
        rcases ever with ⟨c,src,bad⟩ | ⟨e,member,cut⟩
        · rw [context'] at src
          obtain rfl := Option.some.inj src
          change u.RIP.toNat ∈ _ at bad
          rw [rip] at bad
          exact ((by decide : (0x4000a7 : BitVec 64).toNat ∉ ReleasePC.pauseLoop) bad).elim
        · rcases List.mem_append.mp member with earlier | last
          · exact ⟨e,earlier,cut⟩
          · obtain rfl := List.mem_singleton.mp last
            obtain ⟨c,src,bad⟩ := cut
            change scrubContext s = some c at src
            rw [context] at src
            obtain rfl := Option.some.inj src
            change s.RIP.toNat ∈ _ at bad
            rw [pc] at bad
            exact ((by decide : (0x4000a7 : BitVec 64).toNat ∉ ReleasePC.pauseLoop) bad).elim
      intro a ge lt
      exact scrub_keeps_fill ref store (prior.terminal (.inr history) a ge lt)
  · intro _
    have guard := prior.pauseGuard (.inl ⟨_,context,.inl pc⟩)
    apply guard.silent (e := ⟨s,.run i,u,[]⟩) _ _ rfl rfl
    · change u.external.fileSystem.contents.get? 7 = _; rw [storeData]
    · change u.external.drivers.nsmRequests = _; rw [storeData]

end ProvableZdr.Gate.Proof.Cleanup
