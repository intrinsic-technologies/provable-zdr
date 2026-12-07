import ProvableZdr.Llama2c.RunState.Machine.ImagePath
import ProvableZdr.Llama2c.RunState.Machine.Globals
import ProvableZdr.Llama2c.RunState.Machine.Files
import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec
open Composition Composition.Concrete Mallocng Musl.Stdio Constructor

/-- Physical inputs to the static FILE transport, at the same store as the
    installed run state. The queues are equal for every pipe identifier. -/
structure StaticReturn (l : Launch) (s t : KernelData) : Prop where
  perms : MapWeights.Permissions (heapEnv l) s t
  bytes : BytesKept s t FileHeap.staticRanges
  pipes : t.pipes=s.pipes
  rodata : RodataAtLaunch t
  got : memLoad t 0x416fd8 64=0x40ef2c

private theorem StaticReturn.afterTimers {l a b c} (h : StaticReturn l a b) (times : TimersExpired b c) :
    StaticReturn l a c := by
  induction times with
  | refl => exact h
  | @expire k₀ k₁ file opened state deadline time found target armed _ ih =>
    exact ih ⟨⟨h.perms.zero,h.perms.foreign,h.perms.code,h.perms.fileMappings,h.perms.pipes,
      fun ff => (h.perms.fault ff).timers (.expire time found target armed (.refl _))⟩,h.bytes,h.pipes,
      ⟨h.rodata.access,h.rodata.byte,h.rodata.inj⟩,h.got⟩

theorem staticAtReturn {l ds H session v m J g final} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (site : Constructor.At (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (seen : Reached (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (times : TimersExpired (Guard.finalStore v m) final) : StaticReturn l (atPrefix l ds).external final := by
  let s := atPrefix l ds
  let c := callAt s
  have memory := site.finalMemory entry
  have save := StackWords.save_kept c (savedWords c) c.mem
  have perms := (MapWeights.Permissions.kept save).trans memory.permissions
  have bytes := fieldBytes entry memory
  have pipes := fieldPipes (appendKernelPath (KernelPath.stores (.refl c.mem) save) memory.kernel)
  have image := imageAfterGuard cut entry site seen
  apply StaticReturn.afterTimers _ times
  refine ⟨perms,ByteFrame.keptMono bytes ?_,pipes,image.1,image.2⟩
  intro r hr
  exact List.mem_append_right _ (List.mem_append_left _ hr)

theorem StaticReturn.queue {l} {s t : KernelState} (h : StaticReturn l s.external t.external) (id : PipeId) :
    Llama2c.pipeBytes t id=Llama2c.pipeBytes s id := by
  unfold Llama2c.pipeBytes KernelData.pipe?
  rw [h.pipes]

/-- The original and final image words determine every byte T's FILE frame reads. -/
theorem StaticReturn.image {l s H k} (h : StaticReturn l s.external k) (old : StdioInv l s H) :
    Llama2c.Main.Cleanup.ReleaseImage s.external k := by
  refine ⟨?_,h.rodata.inj⟩
  intro r hr i hi
  rcases List.mem_cons.mp hr with rfl | tail
  · change i < 0x2de8 at hi
    let a := (0x413000 : BitVec 64) + BitVec.ofNat 64 i
    have address : a.toNat = 0x413000+i :=
      toNat_add_ofNat (a:=0x413000) (n:=0x2de8) (by decide) hi
    have lo : 0x413000 ≤ a.toNat := by rw [address];omega
    have high : a.toNat < 0x415de8 := by rw [address];omega
    exact (h.rodata.byte a lo high).trans (old.rodata.byte a lo high).symm
  · obtain rfl := List.mem_singleton.mp tail
    exact memByte_of_memLoad_eq (h.got.trans old.gotFdopen.symm) i hi

theorem StaticReturn.stdio {l s t H J} (h : StaticReturn l s.external t.external)
    (old : StdioInv l s H) (pipes : Composition.PipeFrame l t) : StdioInv l t J :=
  Llama2c.Main.Cleanup.stdioAfterRelease old h.perms h.bytes (h.image old) pipes
    (fun id _ => h.queue id)

end ProvableZdr.Llama2c.RunState.Machine
