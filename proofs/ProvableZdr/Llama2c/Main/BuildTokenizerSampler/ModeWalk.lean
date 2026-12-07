import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Compare
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main

/-- A counted piece of the mode path with the provenance of every store and instruction. -/
structure Walk (n : Nat) (a b : Thread KernelData) : Prop where
  steps : StepsN Img.image n a b
  endFiles : ∀ {m}, Files m a.cursor.store → Files m b.cursor.store
  beforeLocal : ∀ {j u m}, j<n → StepsN Img.image j a u → Files m a.cursor.store →
    ((u.fn="main" ∨ u.fn="strcmp") ∧ Files m u.cursor.store) ∧ ExpiryLocal Img.code u.cursor.body

theorem Walk.before {n a b} (walk : Walk n a b) {j u m} (lt : j<n)
    (prefix_ : StepsN Img.image j a u) (files : Files m a.cursor.store) :
    (u.fn="main" ∨ u.fn="strcmp") ∧ Files m u.cursor.store := (walk.beforeLocal lt prefix_ files).1

theorem Walk.trans {a b c n k} (p : Walk n a b) (q : Walk k b c) : Walk (n+k) a c := by
  refine ⟨p.steps.trans q.steps,fun h => q.endFiles (p.endFiles h),?_⟩
  intro j u m bound prefix_ files
  by_cases early : j<n
  · exact p.beforeLocal early prefix_ files
  · exact q.beforeLocal (by omega) (Musl.Fmt.Scan.stepsPrefix' p.steps prefix_ (by omega)) (p.endFiles files)

theorem takeSteps {n a b} (path : StepsN Img.image n a b) :
    ∀ j, j≤n → ∃ u, StepsN Img.image j a u := by
  induction path with
  | zero =>
    intro j bound
    obtain rfl : j=0 := by omega
    exact ⟨_,.zero _⟩
  | succ first _ ih =>
    intro j bound
    cases j with
    | zero => exact ⟨_,.zero _⟩
    | succ i => obtain ⟨u,tail⟩ := ih i (by omega); exact ⟨u,.succ first tail⟩

theorem Walk.append {n a b} (walk : Walk n a b) (frames : LegPlans.Frames) :
    Walk n (a.withStack (a.stack++frames)) (b.withStack (b.stack++frames)) := by
  refine ⟨walk.steps.append frames,fun h => walk.endFiles h,?_⟩
  intro j u m lt prefix_ files
  obtain ⟨v,run⟩ := takeSteps walk.steps j (by omega)
  have eq := Musl.Fmt.Scan.stepsPrefix' (run.append frames) prefix_ (Nat.le_refl j)
  rw [Nat.sub_self] at eq
  cases eq
  have preserved := walk.beforeLocal lt run files
  exact preserved

theorem Walk.mainBlock {b n body v m outer t} (ok : BodyKeeps body) (locality : ExpiryLocal Img.code body)
    (go : (LegPlans.bodyAt b body v m outer).blockStep Img.image=.next t)
    (count : (counts b).length=n) (positive : 0<n) : Walk n (LegPlans.bodyAt b body v m outer) t := by
  have steps := StepsN.of_blockStep (F:=ir Img.place_main) Main.lookup go
  change StepsN Img.image (max 1 ((counts b).length-0)) _ _ at steps
  rw [count,Nat.sub_zero,Nat.max_eq_right (by omega)] at steps
  rw [Thread.blockStep_of_func (F:=ir Img.place_main) Main.lookup] at go
  refine ⟨steps,fun files => ok.finish (transfer_store go) files,?_⟩
  intro j u origin lt pre files
  obtain ⟨fn,held⟩ := insideBlock pre (F:=ir Img.place_main) Main.lookup (by change 0+j<(counts b).length; omega) ok files
  have timed := localInsideBlock pre (F:=ir Img.place_main) Main.lookup (by change 0+j<(counts b).length; omega) locality
  exact ⟨⟨.inl fn,held⟩,timed.2.2.2⟩

theorem modeTestLocal (test : Mode.Test) : ExpiryLocal Img.code test.body ∧ ExpiryLocal Img.code test.resultBody := by
  obtain ⟨gen,genNext,chat,chatNext,_⟩ := modeBlocksLocal Img.place_main Img.code
  cases test
  · exact ⟨gen,genNext⟩
  · exact ⟨chat,chatNext⟩

theorem partBodies (test : Mode.Test) :
    BodyKeeps test.body ∧ BodyKeeps test.resultBody ∧ BodyKeeps (b25 Img.place_main) := by
  cases test <;> simp only [Mode.Test.body,Mode.Test.resultBody,b21,b22,b23,b24,b25,BodyKeeps,and_true]
  all_goals repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [testR32R32Effect_components,leaR64Effect_components,movR64R64Effect_components,movR32R32Effect_components,movR32Imm32Effect_components]; rfl))] at ev; cases ev; exact h)
    | (rw [exec_load_kernel (by intro t; first | rfl | (simp only [movR64M64Effect_components]; rfl))] at ev; split at ev <;> cases ev; exact h)
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))
    | (erw [exec_store_kernel (by intro t; simp only [movM64R64Effect_components]; rfl)] at ev
       simp only [movM64R64Effect,applyWrites_storeEffect_external_on,Op.state_external_kernel] at ev
       split at ev <;> cases ev; exact h.store (by assumption))

theorem Walk.result {test : Mode.Test} {v m w} (part : StepsLe Img.image 2
    (block test.result test.resultBody v m) (block test.next test.nextBody w m)) :
    ∃ n≤2, Walk n (block test.result test.resultBody v m) (block test.next test.nextBody w m) := by
  obtain ⟨n,le,path⟩ := part
  refine ⟨n,le,path,fun h => h,?_⟩
  intro j u origin bound pre files
  have size : (counts test.result).length=2 := by cases test <;> rfl
  obtain ⟨fn,held⟩ := insideBlock pre (F:=ir Img.place_main) Main.lookup
    (by change 0+j<(counts test.result).length; omega) (partBodies test).2.1 files
  have timed := localInsideBlock pre (F:=ir Img.place_main) Main.lookup
    (by change 0+j<(counts test.result).length; omega) (modeTestLocal test).2
  exact ⟨⟨.inl fn,held⟩,timed.2.2.2⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
