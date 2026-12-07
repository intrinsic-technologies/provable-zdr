import ProvableZdr.Llama2c.Main.StartupLegs.InitState
import ProvableZdr.Llama2c.Main.Startup.LaunchMain
import ProvableZdr.Llama2c.Main.Startup.InstructionConstructor

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs
open Mallocng.ScratchDepth.Interior

abbrev afterNames := Scope.names ++ Boot.prefixNames ++ Constructor.names

theorem afterTable : Locality.Table afterNames := by
  intro f member
  rcases List.mem_append.mp member with prefix_ | ctor
  · rcases List.mem_append.mp prefix_ with init | boot
    · exact Locality.initTable f init
    · exact Locality.bootTable f boot
  · exact Locality.constructorTable f ctor

private theorem widen {n a b names} (path : ScopedSteps Img.image names n a b)
    (sub : ∀ f ∈ names, f ∈ afterNames) : ScopedSteps Img.image afterNames n a b := by
  induction path with
  | zero => exact .zero _
  | next mem go tail ih => exact .next (sub _ mem) go ih

/-- Follow the nominal instructions on the reached, timer-adjusted VM. The
    final shifted store belongs to the very main call produced by this path. -/
theorem pathAtShift {n a b actual tid} {x : State Img.image}
    (path : ScopedSteps Img.image afterNames n a b) (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid actual) (diff : Shifted a actual) :
    ∃ last, ScopedSteps Img.image afterNames n actual last ∧ Shifted b last := by
  induction path generalizing x actual with
  | zero => exact ⟨actual,.zero _,diff⟩
  | @next n t u v mem go tail ih =>
    have member : actual.fn ∈ afterNames := by obtain ⟨_,_,rfl⟩ := diff; exact mem
    have block := afterTable.cursor (runningRel ag run).boundary member
    have original : ExpiryLocal Img.code t.cursor.body := by obtain ⟨_,_,rfl⟩ := diff; exact block
    obtain ⟨next,step,changed⟩ := diff.next original go
    obtain ⟨_,_,rn,an⟩ := Img.instrs.run_step step ag run {}
    obtain ⟨last,p,h⟩ := ih an rn changed
    exact ⟨last,.next member step p,h⟩

/-- The original initializer result identifies the Main.dispatch operands. Main's
    register arguments, constructor stores and return address come from the
    verified 9-instruction return and the at-most-48-instruction constructor. -/
theorem constructorPath {l : Launch} {c o rs u} (cfg : Input l.initial c) (init : Initialized l.initial c o rs)
    (ret : ReturnThread Img.image [] o u) (scope : Scope.inside u) :
    ∃ d n, n ≤ 57 ∧ MainInput l.initial o d ∧ ScopedSteps Img.image afterNames n
      (u.withStack (initFrames Boot.frames)) (ProvableZdr.Llama2c.Main.Startup.mainThread d) := by
  obtain ⟨F,lookup,last,empty,out⟩ := ret
  have framed : ReturnThread Img.image (initFrames Boot.frames) o (u.withStack (initFrames Boot.frames)) :=
    ⟨F,lookup,last,rfl,out⟩
  obtain ⟨v,args,step,k,cap,path⟩ := dispatch cfg init framed
  have boot := ScopedSteps.ofCount (names:=Boot.prefixNames) path libcFn cap
    (by change "__libc_start_main" ∈ Boot.prefixNames; decide)
  obtain ⟨a,m,⟨j,bound,ctor⟩,slot,target,hand⟩ := mainHandoffScoped (startupLaunch l).loaded cfg init args (.refl _)
  obtain ⟨d,abi,call⟩ := Runtime.enterMain a m Boot.frames slot target
  rw [mainEntered] at call
  have finish : ScopedSteps Img.image Constructor.names 4 (Constructor.returned a m) (ProvableZdr.Llama2c.Main.Startup.mainThread d) :=
    ScopedSteps.ofCount (StepsN.of_blockStep (F:=Img.Fn.libc_start_main_stage2.ir Img.place_libc_start_main_stage2)
      stageFn call) stageFn (by change 4≤4; decide) (by change "libc_start_main_stage2"∈Constructor.names; decide)
  have prefix_ := widen boot (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem))
  have after_ := widen (ctor.trans finish) (fun _ mem => List.mem_append_right _ mem)
  exact ⟨d,_,by omega,hand d abi,.next (List.mem_append_left _ (List.mem_append_left _ scope.1)) step
    (prefix_.trans after_)⟩

end ProvableZdr.Llama2c.Composition.Startup
