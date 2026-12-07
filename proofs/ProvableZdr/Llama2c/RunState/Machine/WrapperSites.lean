import ProvableZdr.Llama2c.RunState.Machine.Machine
import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete
open Composition.CallLegs Mallocng.ScratchDepth.Interior.Observe

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private noncomputable abbrev symbol : X86Proofs.VM.Entry KernelData := ⟨Img.Fn.malloc_run_state.fn,Img.place_malloc_run_state⟩

private theorem wrapperDecodes : table symbol=true := by check_decodes

private def ordinaryPC (pc : BitVec 64) : Prop :=
  0x401100 ≤ pc.toNat ∧ pc.toNat<0x402000 ∧ requirement pc = .ordinary

private instance (pc : BitVec 64) : Decidable (ordinaryPC pc) := by unfold ordinaryPC; infer_instance

private theorem wrapperPCs : (0 :: Linux.Decode.tableVals symbol.fn.code.offsets).all
    (fun off => decide (ordinaryPC (symbol.place.base+BitVec.ofNat 64 off)))=true := by decide +kernel

/-- Every instruction in the wrapper is a linked ordinary instruction, including
    the RET and the branch to the message path. Its own PC is never a heap or exit entry. -/
theorem wrapperSites {l ds x t} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (fn : t.fn="malloc_run_state") (where_ : atPrefix l ds=x.machine) :
    (∀ i, Observed l x.machine (.run i)) ∧ ¬OrdinaryTravel.HeapEntry l ds ∧ SiteFacts l ds := by
  obtain ⟨e,found,pc⟩ := ((runningAt ag run).2).rip
  rw [fn] at found
  cases Option.some.inj ((show Img.image.entry "malloc_run_state"=some symbol from rfl).symm.trans found)
  let i := symbol.fn.code.firsts.get t.label+t.index
  have mem := List.mem_cons.mpr (Linux.Decode.get_mem_vals symbol.fn.code.offsets i)
  have plain := of_decide_eq_true (List.all_eq_true.mp wrapperPCs _ mem)
  have check := List.all_eq_true.mp wrapperDecodes _ mem
  change x.machine.RIP=symbol.place.pc symbol.fn.code i at pc
  change ordinaryPC (symbol.place.pc symbol.fn.code i) at plain
  change checkedPC (symbol.place.pc symbol.fn.code i)=true at check
  rw [←pc] at plain check
  obtain ⟨lo,hi,req⟩ := plain
  have limits := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have decode := decoded rfl (fetch ag run limits.1 limits.2) check (req ▸ trivial)
  have none (q : BitVec 64) (active : AtPC l (atPrefix l ds) q) :
      q≠0x40639d ∧ q≠0x406040 ∧ q≠0x406127 ∧ q≠0x401040 := by
    have at_ := active.rip
    rw [where_] at at_
    change x.machine.RIP=q at at_
    subst q
    refine ⟨?_,?_,?_,?_⟩ <;> intro same <;> rw [same] at lo hi <;> revert lo hi <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact decode
  · rintro ⟨pc,n,active,pub⟩
    obtain ⟨a,b,c,_⟩ := none pc active
    unfold publicRequest at pub
    rw [ite_eq_right a,ite_eq_right b,ite_eq_right c] at pub
    contradiction
  · intro pc active pub
    exact pub.elim (fun eq => ((none pc active).1 eq).elim) (fun eq => ((none pc active).2.1 eq).elim)
  · intro active
    exact ((none _ active).2.2.2 rfl).elim

end ProvableZdr.Llama2c.RunState.Machine
