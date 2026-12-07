import ProvableZdr.Llama2c.Main.StartupLegs.BootSpan

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Concrete CallLegs

/-- Before the first allocation even a pending TLS reply has no heap receipt.
    Pending tasks are outside every user entry irrespective of their saved RIP. -/
structure InitTrace (l : Launch) (ds : List Decision) : Prop where
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  noHeap : OrdinaryTravel.NoEntry l [] ds

theorem InitTrace.ofOutside {l ds} (h : OutsidePrefix l [] ds) : InitTrace l ds :=
  ⟨by simpa using h.exhausted, by simpa using h.noEntry⟩

theorem InitTrace.append {l ds turn finish} (tr : InitTrace l ds)
    (go : Engine.step P (atPrefix l ds) turn = .next finish [])
    (out : ¬OrdinaryTravel.HeapEntry l ds) : InitTrace l (ds ++ [turn]) ∧ atPrefix l (ds++[turn]) = finish := by
  obtain ⟨normal,eq⟩ := appendDecision tr.exhausted go
  refine ⟨⟨normal,?_⟩,eq⟩
  intro prefix_ first last small
  have earlier : ds <+: ds ++ [turn] := ⟨_,rfl⟩
  have le : prefix_.length ≤ ds.length := by
    simp only [List.length_append,List.length_singleton] at small
    omega
  have pre := List.prefix_of_prefix_length_le last earlier le
  by_cases lt : prefix_.length < ds.length
  · exact tr.noHeap prefix_ first pre lt
  · have eq := pre.eq_of_length_le (by omega)
    exact eq ▸ out

theorem InitTrace.ordinary {l ds turns} (tr : InitTrace l ds) (run : OutsidePrefix l ds turns) :
    InitTrace l (ds++turns) := ⟨run.exhausted,run.noHeapSinceLaunch tr.noHeap⟩

theorem initPendingSites {l ds x f site cont stack regs}
    (hp : PendingCall (img:=Llama2c.Img.image) x l.tid f site cont stack regs)
    (state : x.machine = atPrefix l ds) : SiteFacts l ds ∧ ¬ OrdinaryTravel.HeapEntry l ds := by
  obtain ⟨task,e,found,phase,_⟩ := hp.entry
  have out := pendingOutside (l:=l) (state ▸ found) (fun user => by rw [phase] at user; cases user)
  exact ⟨⟨fun pc hit _ => (out pc hit).elim, fun hit => (out _ hit).elim⟩,
    fun ⟨pc,_,hit,_⟩ => out pc hit⟩

end ProvableZdr.Llama2c.Composition.Startup
