import ProvableZdr.Llama2c.Main.Cleanup.FreeExpiry
import ProvableZdr.Llama2c.MapWeights.OrdinaryRank
import ProvableZdr.Llama2c.MapWeights.MallocRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng ScratchDepth ScratchDepth.Interior Img Llama2c.Main.Cleanup

/-- The initial ordinary count and its restart certificate refer to the same
    tight contract. The bound is uniform over the ten physical call contexts. -/
theorem mallocRankAtEntry (rule : KernelState × Decision → Prop) :
    let S := mallocTightSpec 720 rule
    AdmittedReturn "malloc" S (fun l entry start stack c =>
      Walked l entry start stack ∧ RankedReturn l entry start stack S c ∧
      AllocatorRank l S c stack (callsBudget image "malloc" S 0 + 1) [] start) := by
  intro S l entry start stack c args t pre enter ag run only floor sockets zombies
  have contract : SatisfiesCalls image "malloc" S := malloc_scratch_le rule
  have walk := admitted_walk contract (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩)
    (fun _ _ _ _ impossible => impossible.elim)
    l entry start stack c args t pre enter ag run only floor sockets zombies
  obtain ⟨u,entered,segment⟩ := contract.budget 0 c args _ (Nat.le_refl _) pre stack
  cases Option.some.inj (entered.symm.trans enter)
  obtain ⟨_,progress,_,initial⟩ := segment instrs.knows instrs.lifting l.tid run.current only _ ReplyHistory []
  exact ⟨walk,tightMallocRank rule l entry start stack c args _ pre entered ag run only floor sockets zombies,
    .running ag run only (progress.callSteps _ [] _ initial)⟩

/-- Prepend the remaining tight malloc walk to the ordinary rank on its actual
    caller successor. The reserve charges at most the launch timer count at the RET. -/
theorem mallocInteriorSuffixRank {l entry start stack rule c stop b now x acc n} {I : List Decision → State image → Prop}
    (walk : Walked l entry start stack) (forms : FreeUserForms l entry start stack)
    (ranked : RankedReturn l entry start stack (mallocTightSpec 720 rule) c)
    (safe : ∀ {q z}, AllocatorInterior l instrs entry start stack q z → I q z →
      Safe l.initial z.machine l.tid l.ports)
    (keep : ∀ {q z d y}, AllocatorInterior l instrs entry start stack q z → I q z →
      (linuxUserVM image instrs.knows).step z d = .next y [] →
      AllocatorInterior l instrs entry start stack (q++[d]) y → I (q++[d]) y)
    (returned : ∀ {q z rs u o}, AllocatorInterior l instrs entry start stack q z → I q z →
      NativeReplies l entry q rs → Agrees instrs.lifting z → Running z l.tid u →
      ReturnThread image stack o u → (mallocTightSpec 720 rule).post c o rs →
      ∃ v, Thread.ret image stack o = .next v ∧ ∀ i y,
        (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
        Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
        MapperRank l stop y.machine b ∧ armedCount y.machine.external ≤ armedCount l.initial.external)
    (inside : AllocatorInterior l instrs entry start stack now x) (held : I now x)
    (history : NativeReplies l entry now acc)
    (rank : AllocatorRank l (mallocTightSpec 720 rule) c stack n acc x) :
    MapperRank l stop x.machine (b + armedCount l.initial.external + n) := by
  let frame : FreeExpiryFrame l (mallocTightSpec 720 rule) c entry start stack stop
      (b + armedCount l.initial.external) I := {
    safe := safe
    keep := keep
    returned := fun at_ h log ag run ret post => by
      obtain ⟨v,step,back⟩ := returned at_ h log ag run ret post
      refine ⟨v,step,?_⟩
      intro i y go agree running alone
      obtain ⟨⟨inv,j,live,bound⟩,timers⟩ := back i y go agree running alone
      exact ⟨inv,j,live,Nat.add_le_add bound timers⟩ }
  obtain ⟨inv,j,live,bound⟩ := frame.continuation walk forms ranked
    (fun _ _ impossible => impossible.elim) inside held history rank (Nat.le_refl _)
  exact ⟨inv,j,live,by omega⟩

end ProvableZdr.Llama2c.MapWeights
