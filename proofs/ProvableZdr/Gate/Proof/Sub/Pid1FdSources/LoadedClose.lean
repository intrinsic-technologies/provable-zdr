import ProvableZdr.Gate.Proof.Files.ModelFileStep
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor

/-! # The close that lets a session start serving requests -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser Files
open ProvableZdr.Gate.Contracts.Attempt (fileStep_def)
open ProvableZdr.Gate.Contracts.Reply (feed_eff)

set_option quotPrecheck false
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-- A successful close of the actual model open file. -/
def ModelClose (e : Edge) : Prop :=
  ∃ c f, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 3 ∧ e.callFile c = some f ∧
    f.target = .file 7 ∧ c.result = some 0

private theorem gen_loaded {a b : Monitor} (gen : Gen a b) (ok : b.valid = true)
    (loaded : stage b.session = .loaded) : stage a.session = .loaded := by
  rcases gen with bad | ⟨done | ⟨same,_⟩ | ⟨_,_,_,writing,_⟩,_⟩
  · rw [ok] at bad; contradiction
  · rw [loaded] at done; contradiction
  · exact same.symm.trans loaded
  · rw [loaded] at writing; contradiction

private theorem file_loaded {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (call : e.call = some c) (pid : c.tid = pid1) (result : c.result = some n)
    (loaded : stage (FileStep a e c n).session = .loaded) :
    stage a.session = .loaded ∨ ModelClose e := by
  revert loaded
  rw [fileStep_def]
  dsimp only [Id.run,pure]
  split
  · rename_i kw keys phase
    split
    · exact Or.inl
    · intro loaded
      rw [(feed_eff ..).1] at loaded
      by_cases pos : 0 ≤ n
      · simp only [decide_eq_true pos] at loaded
        rcases step_created phase with done | ⟨first,_⟩ | ⟨_,first,_⟩ <;>
          rw [loaded] at * <;> contradiction
      · simp only [decide_eq_false pos] at loaded
        rcases step_gen a.session (.fileResult false) (by intro h; cases h) with done | ⟨same,_⟩ | ⟨_,_,_,writing,_⟩
        · rw [loaded] at done; contradiction
        · exact .inl (same.symm.trans loaded)
        · rw [loaded] at writing; contradiction
  · rename_i kw keys j phase
    split
    · rename_i f file
      split
      · exact Or.inl
      · rename_i model
        split
        · rename_i close
          simp only [Bool.and_eq_true,beq_iff_eq] at close
          intro loaded
          rw [(feed_eff ..).1] at loaded
          by_cases zero : n = 0
          · exact .inr ⟨c,f,call,pid,close.1.1,file,target_model model,zero ▸ result⟩
          · simp only [beq_eq_false_iff_ne.mpr zero] at loaded
            have done := step_failed phase
            rw [loaded] at done; contradiction
        · split
          · exact Or.inl
          · split
            · exact Or.inl
            · split
              · intro loaded
                rw [(feed_eff ..).1] at loaded
                exact Stage.noConfusion (loaded.symm.trans (step_failed phase))
              · split
                · exact Or.inl
                · split
                  · split
                    · rename_i complete
                      intro loaded
                      rw [(feed_eff ..).1] at loaded
                      have more := (Bool.and_eq_true_iff.mp complete).2
                      rcases step_written phase (of_decide_eq_true more) with done | ⟨next,_⟩ | ⟨_,next,_⟩ <;>
                        rw [loaded] at * <;> contradiction
                    · exact Or.inl
                  · exact Or.inl
    · exact Or.inl
  · exact Or.inl

/-- The first accepted edge in the loaded stage closed PID 1's model file. -/
theorem loaded_edge (h : List Edge) (e : Edge)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (loaded : stage (monAt installed (h ++ [e])).session = .loaded) :
    stage (monAt installed h).session = .loaded ∨ ModelClose e := by
  have afterValid : (observe installed (monAt installed h) e).valid = true := by
    simpa [monAt,monitor,List.foldl_append] using valid
  have afterLoaded : stage (observe installed (monAt installed h) e).session = .loaded := by
    simpa [monAt,monitor,List.foldl_append] using loaded
  rcases observe_out (monAt installed h) e with gen | ⟨next,c,n,gen,call,pid,result,eq⟩
  · exact .inl (gen_loaded gen afterValid afterLoaded)
  · rw [eq] at afterValid afterLoaded
    have nextValid : next.valid = true := by
      cases ok : next.valid with
      | true => rfl
      | false =>
        have bad := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
          ProvableZdr.Gate.Proof.Launch.fileStep_valid_false) next e c n ok
        rw [afterValid] at bad
        contradiction
    exact (file_loaded call pid result afterLoaded).imp_left (gen_loaded gen nextValid)

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
