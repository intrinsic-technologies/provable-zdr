import ProvableZdr.Mallocng.Public.Slot
import ProvableZdr.Mallocng.AllocSlot.GroupMmapCall
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Contract

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin)
open ProvableZdr.Llama2c.Musl.Mman

/-- Instruction-only edges have no observations. -/
def PureEdge (P Q : Cut) (n : Nat) : Prop := ∀ {c s rs t},
  HeapPre c c.call.args c.call.mem → P c s rs t → ∃ u, StepsLe image n t u ∧ Q c s rs u

def LocalCut (P : Cut) := ∀ {c s rs t}, P c s rs t →
  ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body

theorem PureEdge.edge {P Q n} (p : PureEdge P Q n) (loc : LocalCut P) : Edge P Q n := by
  intro c s rs t hp h K L tid task α obs acc dest b next
  obtain ⟨u,⟨k,hk,path⟩,out⟩ := p hp h
  exact (CallsInvariant.steps (loc h) path (next rs u out)).mono (by omega)

theorem Edge.either {P Q R a b} (p : Edge P R a) (q : Edge Q R b) : Edge (EitherCut P Q) R (max a b) := by
  intro c s rs t hp h K L tid task α obs acc dest n next
  rcases h with h | h
  · exact (p hp h task obs acc dest n next).mono (by omega)
  · exact (q hp h task obs acc dest n next).mono (by omega)

/-- Premises at one concrete call instruction. The callee theorem supplies the
execution through the kernel. The caller supplies the ABI and heap facts. -/
def CallSite (P Q : Cut) (name : Sym) (spec : CallsSpec) (n : Nat) : Prop :=
  ∀ {c s rs t}, HeapPre c c.call.args c.call.mem → P c s rs t → ∀ {tid}, CallsTaskEntry c.call.mem tid →
  ∃ (d : spec.Ctx) (args : Regs) (m : KernelData) (cont : Nat) (guard : Option Value) (F : Func KernelData),
    image.func t.fn = some F ∧ max 1 ((F.counts t.label).length - t.index) ≤ n ∧
    t.blockStep image = .ofOption (Thread.enterFn image name args m (.call t.fn cont guard :: t.stack)) ∧
    spec.size d ≤ 0 ∧ spec.pre d args m ∧ CallsTaskEntry m tid ∧
    (∀ o zs, spec.post d o zs → ∃ u, Thread.ret image (.call t.fn cont guard :: t.stack) o = .next u ∧
      Q c s (rs++zs) u) ∧ (∀ u zs, ¬ spec.exit d tid u zs)

theorem call_edge {P Q name spec n} (callee : SatisfiesCalls image name spec) (site : CallSite P Q name spec n)
    (loc : LocalCut P) : Edge P Q (n+1+callsBudget image name spec 0+1) := by
  intro c s rs t hp start K L tid task α obs base dest b next
  obtain ⟨d,args,m,cont,guard,F,hF,bound,call,limited,pre,entry,resume,noExit⟩ := site hp start task
  obtain ⟨_,entered,_⟩ := callee.budget 0 d args m limited pre (.call t.fn cont guard :: t.stack)
  obtain ⟨k,u,path,hk,last,fn,frames,_⟩ := steps_to_last hF (by rw [call,entered]; simp)
  have h := loc start
  refine (CallsInvariant.steps (b:=1+callsBudget image name spec 0+1+b) h path ?_).mono (by omega)
  apply SatisfiesCalls.call_cont callee limited pre entry.current entry.alone
    (fun hi => (stepsN_expiredKernel hi (h hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by rw [last,call,fn,frames])
  · intro o zs post
    obtain ⟨z,ret,after⟩ := resume o zs post
    rw [fn,frames]
    exact ⟨z,ret,by simpa [callsObserved,List.flatMap_append,List.append_assoc] using next (rs++zs) z after⟩
  · intro u zs _ out; exact (noExit u zs out).elim

end ProvableZdr.Mallocng.Malloc.Public
