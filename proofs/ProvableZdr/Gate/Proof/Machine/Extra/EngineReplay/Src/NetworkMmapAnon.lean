import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkBrk

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM

/-- The same address choice at an equal placement floor (lean-x86 types an anonymous choice at
its kernel's `placementFloor`). -/
private def moveFloor {sp args form} {low other : Nat} (floor : low = other)
    (ch : Mmap.Choice sp low args form) : Mmap.Choice sp other args form :=
  match ch with
  | .allocated addr => .allocated ⟨addr.val, floor ▸ addr.property⟩
  | .failed err allowed => .failed err allowed
  | .failedAfterUnmap err replaces allowed => .failedAfterUnmap err replaces allowed

private theorem moveFloor_answers {sp args form} {low other : Nat} (floor : low = other)
    (ch : Mmap.Choice sp low args form) : (moveFloor floor ch).toAnswers = ch.toAnswers := by
  cases ch <;> rfl

private theorem anonymousFacts (a b : KernelData) (ai bi : AddressSpaceId) (sp : AddressSpace)
    (args : Mmap.Arguments) (floor : a.placementFloor = b.placementFloor)
    (cap : a.capMmapFloor = b.capMmapFloor) (ch : Mmap.Choice sp a.placementFloor args (.ofAnonymous args)) :
    let left := Mmap.effect a ai sp args ch
    let right := Mmap.effect b bi sp args (moveFloor floor ch)
    left.value = right.value ∧ right.kernel.current = b.current ∧ right.kernel.tasks = b.tasks := by
  intro left right
  cases ch <;> simp only [left,right,moveFloor,Mmap.effect,Mmap.Choice.resolve,cap] <;>
    repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

private theorem anonymousExec {k tid t e sp} (site : StartupCall.Pending k tid t e)
    (mapped : k.external.currentSpace? = some sp)
    (raw : RawArguments) (supported : Mmap.supported (Mmap.Arguments.decode raw) = true)
    (ch : Mmap.Choice sp k.external.placementFloor (Mmap.Arguments.decode raw)
      (.ofAnonymous (Mmap.Arguments.decode raw))) :
    Syscalls.execute k.external Mmap.number raw ch.toAnswers profileCpu =
      .ok (Mmap.effect k.external (LinuxUserProofs.Memory.spaceId k.external) sp (Mmap.Arguments.decode raw) ch).toResult := by
  have eq : LinuxUserProofs.Memory.space k.external = sp := by simp [LinuxUserProofs.Memory.space,mapped]
  subst sp
  rw [(privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_dispatch) site _ supported]
  exact LinuxUserProofs.Syscalls.mmap_run_answers _ _ ch supported
    ((privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_apic) site.kvm _) mapped

theorem anonymousMmap {h s u tid t e id event log sp answers finish events}
    (src : SourceFacts h s) (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (mapped : s.external.currentSpace? = some sp) (same : u.external.currentSpace? = some sp)
    (net : Engine.step P s (.network id event) = .next u log)
    (number : e.context.get .rax &&& 0xffffffff = Mmap.number)
    (supported : Mmap.supported (Mmap.Arguments.decode (Engine.syscallArguments e.context)) = true)
    (reply : Engine.step P u (.reply answers) = .next finish events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let raw := Engine.syscallArguments e.context
  let args := Mmap.Arguments.decode raw
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨result,run,_⟩ := entry.accepted reply
  rw [number,(privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_dispatch) after _ supported] at run
  obtain ⟨ch,rfl⟩ := LinuxUserProofs.Syscalls.mmap_run_success u.external args answers
    supported ((privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_apic) after.kvm _) result run
  have atU : u.external.currentSpace? = some (LinuxUserProofs.Memory.space u.external) := by simp [LinuxUserProofs.Memory.space,same]
  have atS := mapped.trans (same.symm.trans atU)
  have floor : s.external.placementFloor = u.external.placementFloor :=
    congrArg (fun v : EngineSocketView => v.machine.external.placementFloor) (network_view net).symm
  have cap : u.external.capMmapFloor = s.external.capMmapFloor :=
    congrArg (fun v : EngineSocketView => v.machine.external.capMmapFloor) (network_view net)
  have left := anonymousExec after atU raw supported ch
  have right := anonymousExec before atS raw supported (moveFloor floor.symm ch)
  obtain ⟨value,cur,rows⟩ := anonymousFacts u.external s.external (LinuxUserProofs.Memory.spaceId u.external)
    (LinuxUserProofs.Memory.spaceId s.external) _ args floor.symm cap ch
  dsimp only [Effect.toResult] at left right
  rw [value] at left
  rw [moveFloor_answers] at right
  exact returning before after src.machine.childCalls.rseq (number ▸ left) (number ▸ right)
    (cur.trans before.current) (by simpa only [KernelData.task?,rows] using before.found) reply

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
