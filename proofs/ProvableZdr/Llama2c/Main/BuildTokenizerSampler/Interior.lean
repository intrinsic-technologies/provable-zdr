import ProvableZdr.Llama2c.Main.LegPlans.Sampler
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The current store still has the starting file bytes and forbids writable
mappings to their backing pages. -/
def Files (start m : KernelData) : Prop :=
  Basic.Space.FilesApart m ∧ m.fileSystem=start.fileSystem ∧
    ∀ p∈start.fileSystem.pages, ∀ j, j<BackingStore.pageSize → m.backing.read p j=start.backing.read p j

theorem Files.store {start m a n} {value : BitVec n} (h : Files start m)
    (write : Writable Img.code m a (n/8)) : Files start (memStore m a value) := by
  have fr := KeptBytes.store m a value
  obtain ⟨b,eq⟩ := fr.eq
  refine ⟨?_,?_,?_⟩
  · unfold Basic.Space.FilesApart; rw [fr.space,eq]; exact h.1
  · rw [eq]; exact h.2.1
  · intro p hp j bound
    apply Eq.trans (fr.cells p j bound ?_) (h.2.2 p hp j bound)
    intro r member i hi cell
    obtain rfl := List.mem_singleton.mp member
    exact Mallocng.writable_noFile h.1 write hi cell (h.2.1 ▸ hp)

def OpKeeps {n} (op : OpOn KernelData n) :=
  ∀ args m value k, op.eval Img.code args m=some (value,k) →
    ∀ start, Files start m → Files start k

def BodyKeeps {n} : Body KernelData n → Prop
  | .terminate _ => True
  | .letOp op _ tail => OpKeeps op ∧ BodyKeeps tail

theorem BodyKeeps.advance {n} {body : Body KernelData n} (hb : BodyKeeps body)
    {count scope m c} (go : body.advance (dialect Img.code) count scope m=some c)
    {start} (held : Files start m) : BodyKeeps c.body ∧ Files start c.store := by
  induction count generalizing n m with
  | zero => cases go; exact ⟨hb,held⟩
  | succ count ih =>
    cases body with
    | terminate => cases go; exact ⟨hb,held⟩
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · rename_i v k ev
        exact ih hb.2 go (hb.1 _ _ _ _ ev _ held)
      · cases go

theorem BodyKeeps.finish {n} {body : Body KernelData n} (ok : BodyKeeps body)
    {scope m k} (finish : transferStore (body.eval (dialect Img.code) scope m)=some k)
    {origin} (files : Files origin m) : Files origin k := by
  induction body generalizing m with
  | terminate t => exact (terminator_store _ _ _ _ _ finish) ▸ files
  | letOp op args tail ih =>
    simp only [Block.eval,dialect_eval] at finish
    split at finish
    · rename_i v m' ev
      exact ih ok.2 finish (ok.1 _ _ _ _ ev _ files)
    · cases finish

open Img.Fn.main

theorem builderBodies : BodyKeeps (b20 Img.place_main) ∧ BodyKeeps (b17 Img.place_main) ∧
    BodyKeeps (b45 Img.place_main) ∧ BodyKeeps (b19 Img.place_main) := by
  simp only [b17,b45,b19,b20,BodyKeeps,and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [testR32R32Effect_components,cmpR32R32Effect_components,leaR64Effect_components,movR64R64Effect_components]; rfl))] at ev; cases ev; exact h)
    | (rw [exec_load_kernel (by intro t; first | rfl | (simp only [movR32M32LowEffect_components,movR64M64Effect_components]; rfl))] at ev; split at ev <;> cases ev; exact h)
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))
    | skip
  all_goals
    erw [exec_store_kernel (by intro t; simp only [movM64R64Effect_components,movM32R32LowEffect,storeEffect_components]; rfl)] at ev
    simp only [movM64R64Effect,movM32R32LowEffect,applyWrites_storeEffect_external_on,Op.state_external_kernel] at ev
    split at ev <;> cases ev
    apply h.store
    assumption

theorem insideBlock {n t u F start} (walk : StepsN Img.image n t u)
    (lookup : Img.image.func t.fn=some F) (inside : t.index+n<(F.counts t.label).length)
    (body : BodyKeeps t.cursor.body) (files : Files start t.cursor.store) :
    u.fn=t.fn ∧ Files start u.cursor.store := by
  induction walk with
  | zero => exact ⟨rfl,files⟩
  | @succ n t mid last first tail ih =>
    have before : t.index+1<(F.counts t.label).length := by omega
    rw [Thread.step_inside lookup before] at first
    split at first
    · rename_i c go
      cases first
      obtain ⟨body',files'⟩ := body.advance go files
      exact ih lookup (by change t.index+1+n<(F.counts t.label).length; omega) body' files'
    · cases first

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
