import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootDomains
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.HandlerStorage
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.SocketReply
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup

/-- Descriptor allocation and close both complete on the reply edge. -/
theorem descriptorReply {h s d u es c} (stop : Extra.KernelStop h s)
    (seen : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
    (nr : c.nr = 3 ∨ c.nr = 41) : ∃ answers, d = .reply answers := by
  rcases Contracts.Attempt.call_cases seen with ⟨a, eq, _⟩ | ⟨a, eq⟩
  · exact ⟨a, eq⟩
  · change d = .resume c.tid a at eq
    subst d
    obtain ⟨_, task, entry, wait, found, phase, count, _, _⟩ :=
      Contracts.Attempt.call_resume (e := ⟨s,.resume c.tid a,u,es⟩) rfl seen
    have allowed := Extra.KernelStop.pid1_blocked_number stop (who ▸ found) phase
    rcases nr with n | n
    · rw [BitVec.eq_of_toNat_eq (y := 3#64) (count.symm.trans n)] at allowed
      exact absurd allowed (by decide)
    · rw [BitVec.eq_of_toNat_eq (y := 41#64) (count.symm.trans n)] at allowed
      exact absurd allowed (by decide)

/-- The descriptor handlers preserve mapped storage. A newly named inode page
would have to be allocated between two equal backing cursors. -/
theorem descriptorLayout {h s w a u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ref : KernelData.PendingSyscall s.external pid1)
    (pend : s.external.pendingSyscall? pid1 = some ref)
    (member : (Engine.syscallNumber ref.entry.context).toNat ∈ [3,33,34,41,117,119])
    (step : Engine.step P s (.reply a) = .next u es) :
    Control.ImageLayout (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Control.PrivateBacking u ∧
      Control.PrivateWrites u.external := by
  obtain ⟨r, ran, done_⟩ := Boot.K2c.reply_run mi ref ref.selected pend step
  obtain ⟨mem, pageStep⟩ := ChildExecPath.SameMemory.handler mi ref member ran
  have pages := pageStep mi.peerPages.2
  obtain ⟨⟨_, ready, normal⟩, _⟩ := KernelFrame.handlerKept mi pend ran
  have complete := KernelFrame.completion ready normal done_
  have stored := KernelFrame.handler_storage_all mi ref pend ran done_
  have fixed : u.external.backing = s.external.backing := stored.backing.trans mem.backing
  have space : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
    simp only [KernelData.space?, stored.spaces, mem.spaces]
  have m := inv.endpoint.refined.machine
  obtain ⟨arg,cfg,choice,sp,boot,vm,extent,layout⟩ := m.images.source
  refine ⟨⟨?_,arg,cfg,choice,sp,?_,space.trans vm,?_,?_⟩,
    m.backingPages.of_frame space (by rw [fixed]; exact Nat.le_refl _), ?_⟩
  · intro t found
    obtain ⟨mid,row,late⟩ := complete.child.tasks pid1 t found
    obtain ⟨old,hit,early⟩ := pages.tasks pid1 mid row
    exact late.1.trans (early.symm.trans (m.images.taskSpace old hit))
  · cases h <;> exact boot
  · simpa only [fixed] using extent
  · simpa only [fixed] using layout
  · refine ⟨fun sp hit => m.privateWrites.anonymous sp (space ▸ hit), ?_⟩
    intro sp hit addr mapping bp lookup write back file
    rw [complete.files.filesystem] at file
    rcases pages.files bp file with prior | ⟨low,high⟩
    · exact m.privateWrites.disjoint sp (space ▸ hit) addr mapping bp lookup write back prior
    · rw [mem.backing] at high
      exact (Nat.not_lt_of_ge low) high

/-- Both boot socket allocations preserve every storage field. -/
theorem acquireStorage {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stop : Extra.KernelStop h s) (site : siteAt h s = .boot)
    (transfers : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 41) : SocketStorage h ⟨s,d,u,es⟩ := by
  obtain ⟨a,rfl⟩ := descriptorReply stop seen who (.inr nr)
  have source := Contracts.Attempt.call_reply (e := ⟨s,.reply a,u,es⟩) rfl seen
  rw [who] at source
  obtain ⟨ref,pend,n,_,_⟩ := source
  have number : Engine.syscallNumber ref.entry.context = 41 := BitVec.eq_of_toNat_eq (n.symm.trans nr)
  obtain ⟨_, obs⟩ := Boot.K2c.socket_reply inv mi ref ref.selected pend number step
  obtain ⟨tasks,groups⟩ := socketDomains inv mi site transfers machines step seen who (by rw [nr]; decide)
  obtain ⟨images,backing,writes⟩ := descriptorLayout inv mi ref pend (by rw [number]; decide) step
  exact ⟨obs.nsm,tasks,groups,images,backing,writes⟩

end ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn
