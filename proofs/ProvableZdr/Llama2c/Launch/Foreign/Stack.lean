import ProvableZdr.Llama2c.Launch.Foreign.Segments
import ProvableZdr.Llama2c.Basic.Boundary

namespace ProvableZdr.Llama2c.Launch.Foreign
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (readExecutable LoadedWith)

/-- The initial range begins at the loader's actual bottom, before any
    grow-down fault. The stack pointer can lie strictly inside this range. -/
def stackRange (p : Executable) (input : Input) (launch : Loader.Launch) (choice : Choice) : Range :=
  let l := layout p input launch choice
  (BitVec.ofNat 64 l.bottom,l.top-l.bottom)

def foreign (p : Executable) (input : Input) (launch : Loader.Launch) (choice : Choice) : List Range :=
  (segments++[builtinTLS])++[stackRange p input launch choice]

/-- `runq` has no `PT_INTERP` (`Img.entryOf`), so the loader opens no interpreter for it. -/
theorem imgStatic {p : Executable} (read : readExecutable Img.elfBytes=.ok p) :
    p.interpreterHeader=none := by
  have entry := Img.entryOf
  simp only [EntryOf,read,Bool.and_eq_true] at entry
  exact Option.isNone_iff_eq_none.mp entry.1.2

theorem stackMapped {p : Executable} {input : Input} {launch : Loader.Launch} {choice : Choice}
    {s : KernelState} {tid : Tid} (possible : choice.Possible p) (loaded : Loader.load Spec.P p input launch choice tid=.ok s)
    (static : p.interpreterHeader=none) :
    Mallocng.RangesMapped s.external [stackRange p input launch choice] := by
  -- Without `PT_INTERP` the loader maps no interpreter over the stack.
  obtain ⟨ok,rfl⟩ := load_ok loaded static
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  let l := layout p input launch choice
  have low : l.bottom≤l.stackPointer := (layout_bottom_le p input launch choice).2.1
  have high : l.stackPointer<l.top := layout_stackPointer_lt p input launch choice possible
  refine ⟨(show 0<l.top-l.bottom by omega),?_⟩
  intro i lt
  have top : l.top≤taskSize := possible.stackBelow
  have user : taskSize<2^64 := by decide
  have small : l.bottom<2^64 := by omega
  change i<l.top-l.bottom at lt
  change (Memory.space _).mappingAt? ((BitVec.ofNat 64 l.bottom).toNat+i)≠none
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  simp only [Memory.space,Linux.build_currentSpace,Option.getD_some]
  obtain ⟨m,mapped,_,_⟩ := Linux.image_stack_rw p input launch choice possible ok (l.bottom+i) (show l.bottom≤l.bottom+i by omega) (show l.bottom+i<l.top by omega)
  rw [mapped]; simp

/-- The concrete list is tied to the same executable and choice as the
    successful load. It excludes the checkpoint and future stack growth. -/
theorem mapped {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}
    (h : LoadedWith Spec.P Img.elfBytes input launch s tid) :
    ∃ p choice, readExecutable Img.elfBytes=.ok p ∧ choice.Possible p ∧ Loader.load Spec.P p input launch choice tid=.ok s ∧
      Mallocng.RangesMapped s.external (foreign p input launch choice) := by
  have segs := staticMapped h
  obtain ⟨p,ch,read,possible,ok⟩ := h
  refine ⟨p,ch,read,possible,ok,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with before|stack
  · exact segs x before
  · exact stackMapped possible ok (imgStatic read) x stack

/-- Instantiate the heap and stdio boundary at the release's six foreign
    ranges (four ELF segments, builtin TLS and the launch-mapped stack). -/
theorem boundary {img : X86Proofs.VM.Image KernelData} {s tid launch input body sys user tty ckpt tok}
    (h : Spec.Llama2c.L2LaunchFor Img.elfBytes s tid launch input body sys user tty ckpt tok)
    (initial : InitialBoundary img s tid sys user tty ckpt tok) :
    ∃ p choice, readExecutable Img.elfBytes=.ok p ∧ choice.Possible p ∧ Loader.load Spec.P p input launch choice tid=.ok s ∧
      ∃ H tail, H.ctx.initDone=0 ∧ H.regions=[] ∧ H.allocs=[] ∧
        LibraryBoundary img (foreign p input launch choice) H ⟨s,tty,ckpt,tok,sys,user,tail⟩ [] (.system 0) s tid := by
  obtain ⟨p,ch,read,possible,loaded,covered⟩ := mapped h.loaded
  obtain ⟨H,tail,zero,empty,allocs,est⟩ := initial.established
  exact ⟨p,ch,read,possible,loaded,H,tail,zero,empty,allocs,est _ covered⟩

end ProvableZdr.Llama2c.Launch.Foreign
