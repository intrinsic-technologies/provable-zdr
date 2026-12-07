import ProvableZdr.Llama2c.MapWeights.OrdinaryRank
import ProvableZdr.Llama2c.MapWeights.ChainPoint

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Mallocng.ScratchDepth.Interior Img Img.Fn.memory_map_weights

/-- Rank the caller at the first physical instruction after a mapper malloc RET.
    A successful allocation uses the next cursor's rank, and a null allocation
    uses the staged fault rank on the actual timer-shifted store. -/
theorem Landing.rank {l R stop p g H a v m w o rs J s bound label body next b q x}
    (landing : Landing a s o bound label body next)
    (frame : RankFrame l R) (tid : p.tid = l.tid)
    (out : CallOut p g H a v m w o rs J)
    (resources : ∀ {z y}, R z y → FaultExit.StoreInputs l b y)
    (finish : ∀ v' m', next v' m' → ∀ {z y}, RankCursor l R (block label body v' m' s) z y →
      MapperRank l stop y.machine b)
    (point : RankCursor l R (block (a.callLabel+1) a.resumeBody o.values o.store s) q x) :
    MapperRank l stop x.machine (b+bound) := by
  rcases landing with ⟨_,u,path,stuck⟩ | ⟨v',m',path,post⟩
  · apply RankCursor.prependRank frame path _ point
    intro z y atStore
    obtain ⟨_,run,k,times,rfl⟩ := atStore.running
    have localBody := Locality.cursor (running_relation atStore.agrees run).boundary stuck.name
    obtain ⟨_,eqn⟩ := stuck.store
    have task : CallsTaskEntry u.cursor.store l.tid := by
      rw [eqn,←tid]
      exact out.task.of_tasks rfl rfl
    have fatal : Fatal u.cursor.store l.tid := by
      rw [eqn,←tid]
      exact out.fatal.backing _
    have cursor := (stuck.storeCursor localBody task fatal).shifted ⟨k,times,rfl⟩
    have h := resources atStore.held
    have physical : FaultExit.StoreState l y :=
      ⟨frame.safe atStore.held,atStore.agrees,atStore.only,h.quiet,h.process,h.sockets,_,run,cursor⟩
    obtain ⟨I,live⟩ := FaultExit.storeRank physical stop
    exact ⟨I,5,live,Nat.le_trans (Nat.le_add_right _ _) h.budget⟩
  · exact RankCursor.prependRank frame path (finish v' m' post) point

end ProvableZdr.Llama2c.MapWeights
