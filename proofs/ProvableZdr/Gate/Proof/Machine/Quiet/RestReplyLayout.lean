import ProvableZdr.Gate.Proof.Machine.Quiet.RestReturnPages
import ProvableZdr.Gate.Contracts.Launch.ForkReply

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- At a return, the remaining layout facts are the measured ELF mappings and
the anonymous kind of every writable region. -/
structure ReturnLayout (h : List Edge) (e : Edge) : Prop where
  image : Control.ImageLayout (h ++ [e]) e.after
  anonymous : ∀ sp, e.after.external.space? ⟨0⟩ = some sp → ∀ a m, sp.mappingAt? a = some m →
    m.permissions.write = true → m.kind = .privateAnonymous

theorem ReturnLayout.of_sameMemory {h s w d u es} (inv : Invariant installed h s w)
    (home : ∀ t, u.external.task? pid1 = some t → t.space = ⟨0⟩)
    (space : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩)
    (store : u.external.backing = s.external.backing) : ReturnLayout h ⟨s,d,u,es⟩ := by
  have m := inv.endpoint.refined.machine
  obtain ⟨arg,cfg,ch,sp,boot,vm,bound,pages⟩ := m.images.source
  refine ⟨⟨home,arg,cfg,ch,sp,?_,space.trans vm,store ▸ bound,store ▸ pages⟩,
    fun sp row => m.privateWrites.anonymous sp (space.symm.trans row)⟩
  cases h <;> exact boot

/-- Kernel completion keeps every space and the backing store. Only the
dispatched handler needs a storage proof. -/
theorem reply_layout_of_handler {h s w u es c a} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s (.reply a) = .next u es)
    (call : (Edge.mk s (.reply a) u es).call = some c) (pid : c.tid = pid1)
    (stable : ∀ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args a (Engine.cpuInfo P) = .ok r →
      r.kernel.spaces = s.external.spaces ∧ r.kernel.backing = s.external.backing) :
    ReturnLayout h ⟨s,.reply a,u,es⟩ := by
  obtain ⟨ref,found,num,args,_⟩ := Contracts.Attempt.call_reply rfl call
  revert ref found num args
  rw [pid]
  intro ref found num args
  obtain ⟨r,ran,finish⟩ := launch_reply_dispatch inv found step
  have frame := KernelFrame.handler_storage_all src.machine ref found ran finish
  have op : BitVec.ofNat 64 c.nr = Engine.syscallNumber ref.entry.context := by simp [num]
  obtain ⟨spaces,back⟩ := stable r (by rw [op,args]; exact ran)
  have home := (InvariantExtra.prefixRest_step inv src target step).1.bssValid.pid1Space
  apply ReturnLayout.of_sameMemory inv home _ (frame.backing.trans back)
  simp only [KernelData.space?,frame.spaces,spaces]

end ProvableZdr.Gate.Proof.QuietRest
