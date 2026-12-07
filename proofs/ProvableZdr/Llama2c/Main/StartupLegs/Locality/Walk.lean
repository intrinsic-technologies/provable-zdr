import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Main.Startup.StatusKernel
import ProvableZdr.Llama2c.Main.ScopedSteps
import ProvableZdr.Mallocng.ScratchDepth.Interior.ExpiredResidual

namespace ProvableZdr.Llama2c.Composition.Startup.Locality

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main CallLegs.LocalExpiry

/-- Timer commutation at the named functions' block entries. -/
def Table (names : List Sym) : Prop :=
  ∀ f ∈ names, ∀ fn, Img.image.func f = some fn →
    ∀ b body, fn.blocks b = some body → ExpiryLocal Img.image.code body

theorem Table.nil : Table [] := fun _ h => (List.not_mem_nil h).elim

theorem Table.cons {f fs F} (found : Img.image.func f = some F)
    (body : ∀ b code, F.blocks b = some code → ExpiryLocal Img.code code)
    (rest : Table fs) : Table (f :: fs) := by
  intro name member fn registered
  rcases List.mem_cons.mp member with rfl | later
  · cases found.symm.trans registered
    exact body
  · exact rest name later fn registered

theorem Table.cursor {names t s base} (table : Table names)
    (rel : ThreadAt Img.instrs base t s) (member : t.fn ∈ names) :
    ExpiryLocal Img.image.code t.cursor.body := by
  obtain ⟨e,found,⟨whole,block⟩,is,_,pos,body,_⟩ := rel
  have all_ := table _ member _ (Image.func_of_entry found) _ _ block
  rw [←((Img.instrs.fn _ e found).block _ whole block).block] at all_
  have residual := Mallocng.ScratchDepth.Interior.residual_local all_ t.index
  rw [pos] at residual
  exact body ▸ residual

/-- Each ordinary instruction of the scoped path can be replayed after a timer
    expiry, including instructions in callees with the actual caller frames. -/
theorem Table.walk {names tid n a b} (table : Table names)
    (path : ScopedSteps Img.image names n a b) {x : State Img.image}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid a) :
    Walk Img.image n a b := by
  induction path generalizing x with
  | zero t => exact .zero t
  | next member step _ ih =>
    obtain ⟨y,_,runs,agree⟩ := Img.instrs.run_step step ag run {}
    exact .succ (table.cursor (ProvableZdr.Llama2c.Main.Startup.Status.runningRel ag run).boundary member)
      step (ih agree runs)

end ProvableZdr.Llama2c.Composition.Startup.Locality
