import ProvableZdr.Llama2c.Basic.PageZero
import ProvableZdr.Llama2c.Launch.Foreign.Stack
import LinuxUserProofs.VM.LoadArgs

namespace ProvableZdr.Llama2c.Basic
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (readExecutable LoadedWith)

private def highSegments (elf : Prelude.Bytes.Chunked) : Bool :=
  (readExecutable elf).toOption.any (fun p => p.type==2 && p.loads.all (fun seg => pageSize ≤ pageStart (seg.shift 0).vaddr))

private theorem frozenSegments : highSegments Img.elfBytes = true := by decide +kernel

private theorem alignedLower (n : Nat) : n-4095 ≤ pageStart n := by
  change n-4095 ≤ n/4096*4096
  omega

set_option maxRecDepth 4096 in
theorem stackAboveImageHeader {p : Executable} {input : Input} {launch : Loader.Launch} {choice : Choice}
    (possible : choice.Possible p) (ok : Loader.failure p input launch choice none = none) :
    0x400 < (layout p input launch choice).bottom / pageSize := by
  let l := layout p input launch choice
  have near := layout_stackPointer_lower p input launch choice possible ok
  have below := layout_stackPointer_le_low p input launch choice
  have rand := possible.stackRange
  change 140737488351232-choice.stackTop ≤ (4194303+2)*4096 at rand
  change choice.stackTop-13000000 ≤ l.stackPointer at near
  change l.stackPointer ≤ l.low at below
  have mask := Nat.min_le_right (launch.execStackLimit / pageSize * pageSize)
    (choice.stackTop-pageStart l.low+stackExpand)
  change _ ≤ choice.stackTop-pageStart l.low+131072 at mask
  have form : l.bottom = min (min (choice.stackTop-min (launch.execStackLimit/pageSize*pageSize)
    (choice.stackTop-pageStart l.low+stackExpand)) (pageStart l.low)) (pageStart l.stackPointer) := rfl
  change 0x400 < l.bottom / 4096
  rw [form]
  have := alignedLower l.stackPointer; have := alignedLower l.low
  simp only [stackExpand] at *
  omega

/-- No ELF segment or possible initial stack mapping of the frozen release
places a page at zero. The theorem allows all successful loader inputs. -/
theorem PageZeroUnmapped.atLaunch {s : KernelState} {tid input launch}
    (loaded : LoadedWith Spec.P Img.elfBytes input launch s tid) : PageZeroUnmapped s.external := by
  obtain ⟨p,choice,read,possible,success⟩ := loaded
  have bounds := frozenSegments
  unfold highSegments at bounds
  rw [read] at bounds
  simp only [Except.toOption,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at bounds
  have bias := bias_eq_zero (program:=p) (by rw [bounds.1]; decide) choice
  have static := Launch.Foreign.imgStatic read
  have ok := (load_ok success static).1
  have pages : (Loader.image p input launch choice none).space.pages[0]? = none := by
    rw [image_eq_stack]
    have eq := foldl_page_eq p (p.loads.map fun seg => seg.shift (Loader.bias p choice))
      (stackImage p input launch choice) 0
    rw [List.foldl_map] at eq
    rw [eq]
    · unfold stackImage
      rw [mapFresh_page_eq _ _ _ _ _ _ _ _ (.inl (Nat.lt_trans (by decide : 0<0x400) (stackAboveImageHeader possible ok)))]
      rfl
    · intro shifted member
      obtain ⟨seg,hs,rfl⟩ := List.mem_map.mp member
      refine ⟨(segments_of_failure ok seg hs).1,.inl ?_⟩
      rw [bias]
      have := bounds.2 seg hs; simp only [Nat.zero_mul]; change 4096 ≤ _ at this; omega
  rw [load_ok_eq_build success static]
  unfold PageZeroUnmapped
  simp only [Memory.space,Linux.build_currentSpace,Option.getD_some,AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?,pages,
    Option.bind_eq_bind,Option.bind_none]

end ProvableZdr.Llama2c.Basic
