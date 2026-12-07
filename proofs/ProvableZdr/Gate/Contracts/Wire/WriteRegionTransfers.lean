import ProvableZdr.Gate.Contracts.Wire.SiteControl
import ProvableZdr.Gate.Contracts.Wire.WriteWrapperPeers
import ProvableZdr.Gate.Contracts.Wire.Entry
import ProvableZdr.Gate.Contracts.CallSetup.WrapperEntryPush
import ProvableZdr.Gate.Contracts.CallSetup.LivePush
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess Proof.CallSetup

/-- Both branch outcomes stay in the checked set of destination addresses. -/
theorem checked_site_jump {post : Nat → Prop} {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (f : JumpForm) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (code : f.check s.RIP = true) (jumped : post (f.target s.RIP).toNat)
    (fall : f.conditional = true → post (s.RIP.toNat + f.length))
    (step : Engine.step P s (.run i) = .next u es) : Control.selected u ∧ post u.RIP.toNat := by
  obtain ⟨ext,_,dest⟩ := f.step inv.endpoint.refined.machine active lo hi code step
  refine ⟨by simpa only [Control.selected,ext] using active,?_⟩
  rcases dest with taken | ⟨cond,next⟩
  · rw [taken]; exact jumped
  · have len : f.length ≤ 6 := by cases f <;> simp [JumpForm.length]
    rw [next]
    have small : s.RIP.toNat + f.length < 2^64 := by omega
    change post ((s.RIP.toNat + f.length % 2^64) % 2^64)
    rw [Nat.mod_eq_of_lt (show f.length < 2^64 by omega),Nat.mod_eq_of_lt small]
    exact fall cond

/-- A measured direct CALL pushes its own return into the history and enters
the encoded callee with PID 1 still selected. -/
theorem direct_site_call {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ relativeBranchAt s.RIP.toNat = some u.RIP ∧
      ∃ f tail, callStack (h ++ [⟨s,.run i,u,es⟩]) = f :: tail ∧ f.continuation = BitVec.add (n := 64) s.RIP 5 := by
  have machine := inv.endpoint.refined.machine
  have ordinary := ordinary_direct_call machine active direct step
  obtain ⟨r,_,pc,_⟩ := gateCallSite_of_length direct
  obtain ⟨_,_,tables,_⟩ := r.push machine active pc ordinary.step
  have next : Control.selected u := ⟨(tables.project KernelData.current (fun _ _ => rfl)).trans active.1,
    (tables.project (fun k => k.task? pid1) (fun _ _ => rfl)) ▸ active.2⟩
  have jump := (direct_call_target machine active direct step ⟨_,Control.activeContext next.1 next.2,rfl⟩).2.2
  obtain rfl : es = [] := (Step.Result.next.inj (step.symm.trans ordinary.step)).2
  exact ⟨next,jump,_,_,callStack_push active ordinary direct,rfl⟩

/-- Between the CALL and RET, even the hidden SYSCALL context carries the
same frame and resumes at the measured wrapper return. -/
theorem write_wrapper_control {allowed : List CallFrame → BitVec 64 → Prop} {h s w i u es f tail} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP ∈ writePrelude.sites ∨ s.RIP = writePrelude.issue)
    (head : callStack h = f :: tail)
    (inside : ∀ frames pc, frames = f :: tail →
      (pc ∈ writePrelude.sites ∨ pc = writePrelude.issue ∨ pc = 0x400170) → allowed frames pc)
    (step : Engine.step P s (.run i) = .next u es) :
    SiteControl allowed (h ++ [⟨s,.run i,u,es⟩]) u := by
  have valid : ∀ pc ∈ (writePrelude.issue :: writePrelude.sites).map BitVec.toNat,
      gateKeepsFrames pc = true := by decide +kernel
  have mem : s.RIP ∈ writePrelude.issue :: writePrelude.sites := List.mem_cons.mpr atPC.symm
  have kept := stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩) (valid _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  have afterHead : callStack (h ++ [⟨s,.run i,u,es⟩]) = f :: tail := by rwa [callStack_snoc,kept]
  rcases atPC with before | issue
  · obtain ⟨next,whereNext,cert⟩ := writePrelude.frame _ before
    obtain ⟨landed,_,ext⟩ := cert.frame inv.endpoint.refined.machine active rfl step
    refine site_control_selected (allowed := allowed) (by simpa only [Control.selected,ext] using active)
      (inside _ _ afterHead ?_)
    rw [landed]
    exact whereNext.imp_right Or.inl
  · obtain ⟨t,_,run⟩ := wire_syscall_entry inv active (.inr issue) i
    have actual := (Step.Result.next.inj (step.symm.trans run)).1
    let entry := Syscall.entryOf (attemptState s i.bits)
    let next := {t with phase := Task.Phase.syscall entry}
    have found : u.external.task? pid1 = some next := by rw [actual]; simp [Syscall.pending,task?_setTask,next,entry,Syscall.entryOf]
    have ret : entry.returnPoint.rip = 0x400170 := by
      rw [show entry.returnPoint = _ from Syscall.entryOf_returnPoint (attemptState s i.bits)]
      change s.RIP + 2 = 0x400170
      rw [issue]; rfl
    rintro ctx (⟨sel,rfl⟩ | ⟨other,lookup,parked⟩ | ⟨other,saved,v,lookup,carries,rfl⟩)
    · have user := sel.2
      simp [found,next,Task.Phase.isUser] at user
    · cases Option.some.inj (found.symm.trans lookup)
      change Task.Phase.syscall entry = .parked _ at parked
      cases parked
    · cases Option.some.inj (found.symm.trans lookup)
      change Coverage.Carries (.syscall entry) saved at carries
      rcases carries with pending | ⟨_,impossible⟩ | ⟨_,impossible⟩
      · cases Task.Phase.syscall.inj pending
        exact inside _ _ afterHead (.inr (.inr ret))
      · cases impossible
      · cases impossible

end ProvableZdr.Gate.Contracts.Wire
