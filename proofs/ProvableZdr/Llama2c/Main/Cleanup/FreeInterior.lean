import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.Main.Cleanup.FreeTicket
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreeInteriorPC

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- A's free-only call graph excludes the three site observations before
    this invocation's first RET, including while a syscall awaits a reply. -/
def FreePCExclusion (l : Launch) (entry : List Decision) (start : State Img.image)
    (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x}, AllocatorInterior l Img.instrs entry start stack now x →
    ∀ pc ∈ ([0x40639d,0x406040,0x401040] : List (BitVec 64)), ¬AtPC l (atPrefix l now) pc

theorem FreePCExclusion.ofInterior {l entry start stack}
    (path : ScratchDepth.Interior.FreeInteriorPC l entry start stack) : FreePCExclusion l entry start stack := by
  intro now x inside pc member reached
  have ordinary := (path inside).2
  have rip : (atPrefix l now).RIP=pc := reached.rip
  rw [rip] at ordinary
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl <;> contradiction

theorem FreePCExclusion.sites {l entry start stack now x}
    (exclude : FreePCExclusion l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : SiteFacts l now := by
  constructor
  · rintro _ atPC (rfl|rfl) <;> exact (exclude inside _ (by decide) atPC).elim
  · intro atPC
    exact (exclude inside _ (by decide) atPC).elim

/-- The physical walk determines the exact native reply log up to its first RET. -/
theorem interiorReplies {l entry start stack now x}
    (inside : AllocatorInterior l Img.instrs entry start stack now x) :
    ∃ acc, NativeReplies l entry now acc := by
  induction inside with
  | entryState => exact ⟨[],.start⟩
  | step prior before go ih =>
    obtain ⟨acc,log⟩ := ih
    exact ⟨_,log.step _⟩

/-- Record the last hardware edge without consuming its native post. The
    indexed resume or boundary handler can then use the exact first-RET ticket. -/
inductive FreeArrival (l : Launch) (a : HeapInvocation) : List Decision → State Img.image → Prop where
  | active {now x} (inside : AllocatorInterior l Img.instrs a.key.entry a.start a.stack now x) :
      FreeArrival l a now x
  | returned {now x y input t o} (live : a.Live l now x) (ag : Agrees Img.instrs.lifting x)
      (run : Running x l.tid t) (ret : ReturnThread Img.image a.stack o t)
      (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run input)=.next y []) :
      FreeArrival l a (now++[.run input]) y

theorem FreeArrival.advance {l a now x d y} (live : HeapInvocation.Live l a now x)
    (ag : Agrees Img.instrs.lifting x) (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) :
    FreeArrival l a (now++[d]) y := by
  by_cases pop : AllocatorRetDecision l a.stack x d
  · obtain ⟨i,t,o,rfl,run,ret⟩ := pop
    exact .returned live ag run ret go
  · exact .active (live.inside.step pop go)

end ProvableZdr.Llama2c.Main.Cleanup
