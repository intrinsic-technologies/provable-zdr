import ProvableZdr.Gate.Proof.Machine.Quiet.RestGrowthLayout
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Induct on the retry fuel. Every failed attempt certifies its growth
boundary. The successful attempt contributes the handler's actual writes. -/
theorem ImageStorage.growing_checked {α : Type} {op : SysM α} {ctx last v} {I : KernelData → Prop}
    (cur : Option Tid) (current : ctx.kernel.current = cur) (initial : I ctx.kernel)
    (carry : ∀ k (id start count : Nat) (stack : AddressSpace.Mapping), PrefixData k → ValidGrowthTarget k id start count →
      k.mappingAt? ⟨id⟩ ((start+count)*BackingStore.pageSize) = some stack → I k →
      I (StackGrowth.grow k ⟨id⟩ start count stack.permissions stack.kind))
    (growth : ∀ {c sid start count rem}, PrefixData c.kernel → c.kernel.current = cur → I c.kernel →
      op.run c = .error (.input (.grewStack sid start count rem)) → ValidGrowthTarget c.kernel sid start count)
    (finish : ∀ {c next x}, PrefixData c.kernel → c.kernel.current = cur → I c.kernel → op.run c = .ok (x,next) →
      ImageStorage c.kernel next.kernel ∧ VM.NoKvm next.kernel)
    (pk : PrefixData ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last)) :
    ImageStorage ctx.kernel last.kernel ∧ VM.NoKvm last.kernel := by
  let S (k : KernelData) := PrefixData k ∧ k.current = cur ∧ I k ∧ ImageStorage ctx.kernel k
  apply KernelFrame.stack_retries_with (S := S) (Q := fun _ k => ImageStorage ctx.kernel k ∧ VM.NoKvm k)
    ⟨pk,current,initial,.same rfl rfl⟩ _ _ ran
  · rintro c id start count rem stack ⟨data,on,extra,kept⟩ retry boundary
    have valid := growth data on extra retry
    exact ⟨KernelFrame.prefix_at_growth data valid boundary,by unfold StackGrowth.grow; split <;> exact on,
      carry _ _ _ _ stack data valid boundary extra,kept.trans (.grow valid boundary)⟩
  · rintro c next value ⟨data,on,extra,kept⟩ actual
    obtain ⟨final,free⟩ := finish data on extra actual
    exact ⟨kept.trans final,free⟩

theorem ImageStorage.growing_with {α : Type} {op : SysM α} {ctx last v} {I : KernelData → Prop}
    (cur : Option Tid) (current : ctx.kernel.current = cur) (initial : I ctx.kernel)
    (carry : ∀ k id start count (stack : AddressSpace.Mapping), I k →
      I (StackGrowth.grow k id start count stack.permissions stack.kind))
    (growth : ∀ {c sid start count rem}, PrefixData c.kernel → c.kernel.current = cur → I c.kernel →
      op.run c = .error (.input (.grewStack sid start count rem)) → ValidGrowthTarget c.kernel sid start count)
    (finish : ∀ {c next x}, PrefixData c.kernel → c.kernel.current = cur → I c.kernel → op.run c = .ok (x,next) →
      ImageStorage c.kernel next.kernel ∧ VM.NoKvm next.kernel)
    (pk : PrefixData ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last)) :
    ImageStorage ctx.kernel last.kernel ∧ VM.NoKvm last.kernel :=
  growing_checked cur current initial (fun k id start count stack _ _ _ => carry k ⟨id⟩ start count stack)
    growth finish pk ran

theorem ImageStorage.growing_at {α : Type} {op : SysM α} {ctx last v}
    (cur : Option Tid) (current : ctx.kernel.current = cur)
    (growth : ∀ {c sid start count rem}, PrefixData c.kernel → c.kernel.current = cur →
      op.run c = .error (.input (.grewStack sid start count rem)) → ValidGrowthTarget c.kernel sid start count)
    (finish : ∀ {c next x}, PrefixData c.kernel → c.kernel.current = cur → op.run c = .ok (x,next) →
      ImageStorage c.kernel next.kernel ∧ VM.NoKvm next.kernel)
    (pk : PrefixData ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last)) :
    ImageStorage ctx.kernel last.kernel ∧ VM.NoKvm last.kernel :=
  growing_with (I := fun _ => True) cur current trivial (fun _ _ _ _ _ _ => trivial)
    (fun data on _ => growth data on) (fun data on _ => finish data on) pk ran

theorem ImageStorage.growing {α : Type} {op : SysM α} {ctx last v}
    (growth : ∀ {c sid start count rem}, PrefixData c.kernel →
      op.run c = .error (.input (.grewStack sid start count rem)) → ValidGrowthTarget c.kernel sid start count)
    (finish : ∀ {c next x}, PrefixData c.kernel → op.run c = .ok (x,next) →
      ImageStorage c.kernel next.kernel ∧ VM.NoKvm next.kernel)
    (pk : PrefixData ctx.kernel) (ran : (growingStacks op).run ctx = .ok (v,last)) :
    ImageStorage ctx.kernel last.kernel ∧ VM.NoKvm last.kernel :=
  growing_at _ rfl (fun pk _ => growth pk) (fun pk _ => finish pk) pk ran

theorem reply_layout_of_storage {h s w u es c a} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s (.reply a) = .next u es)
    (call : (Edge.mk s (.reply a) u es).call = some c) (pid : c.tid = pid1)
    (storage : ∀ r, Syscalls.execute s.external (BitVec.ofNat 64 c.nr) c.args a (Engine.cpuInfo P) = .ok r →
      ImageStorage s.external r.kernel) : ReturnLayout h ⟨s,.reply a,u,es⟩ := by
  obtain ⟨ref,found,num,args,_⟩ := Contracts.Attempt.call_reply rfl call
  revert ref found num args
  rw [pid]
  intro ref found num args
  obtain ⟨r,ran,finish⟩ := launch_reply_dispatch inv found step
  have frame := KernelFrame.handler_storage_all src.machine ref found ran finish
  have op : BitVec.ofNat 64 c.nr = Engine.syscallNumber ref.entry.context := by simp [num]
  have body := storage r (by rw [op,args]; exact ran)
  exact (body.trans (.same frame.spaces frame.backing)).layout inv
    (InvariantExtra.prefixRest_step inv src target step).1.bssValid

end ProvableZdr.Gate.Proof.QuietRest
