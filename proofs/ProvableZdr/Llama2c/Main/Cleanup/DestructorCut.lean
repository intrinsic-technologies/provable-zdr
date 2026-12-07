import ProvableZdr.Llama2c.Main.Cleanup.DestructorFrame
import ProvableZdr.Llama2c.Main.Cleanup.Calls
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut

namespace ProvableZdr.Llama2c.Main.Cleanup.Cleanup
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem sourceFrame {l ds H} (k : LegPlans.Cleanup) (cut : CutState l (source k) ds H) :
    let s := atPrefix l ds
    Resources l s (reg s .rsp) ∧ Transformer l H s (reg s .rsp) := by
  cases k with
  | sampler => exact ⟨cut.extra.1.1,cut.extra.1.2.1⟩
  | tokenizer => exact ⟨cut.extra.1,cut.extra.2.1⟩
  | transformer => exact cut.extra

private theorem keptWord {l H s z base v} (data_ : DestructorMemory l H s z base) {k : Nat} (fits : k+8≤976)
    (old : Word s (base+BitVec.ofNat 64 k) 8 (BitVec.toNat (w:=64) v)) :
    Word z (base+BitVec.ofNat 64 k) 8 v.toNat :=
  BuildTokenizerSampler.wordOfLoad (data_.read (old.readable (by decide))) (by decide) (old.bound (by decide))
    ((data_.frame k 64 fits).trans (Epilogue.loadSaved old))

theorem saved {l H ds p z} (k : LegPlans.Cleanup) (initial : Saved l (source k) ds)
    (state : atPrefix l (ds++p)=z)
    (mem : DestructorMemory l H (atPrefix l ds) z (reg (atPrefix l ds) .rsp))
    (stack : reg z .rsp=reg (atPrefix l ds) .rsp-8)
    (object : innerFrame l (target k) (ds++p) (reg (atPrefix l ds) .rsp)) :
    Saved l (target k) (ds++p) := by
  have start : ∃ entry tail, ds=entry++tail ∧ AtPC l (atPrefix l entry) Cut.main.pc ∧
      reg (atPrefix l ds) .rsp=reg (atPrefix l entry) .rsp-968 ∧
      Word (atPrefix l ds) (reg (atPrefix l ds) .rsp+968) 8 0x405ef3 ∧
      ∀ a∈savedRegisters, Word (atPrefix l ds) (reg (atPrefix l ds) .rsp+BitVec.ofNat 64 a.2) 8 (reg (atPrefix l entry) a.1).toNat := by
    cases k <;> obtain ⟨entry,tail,ls,main,_,depth,ret,words⟩ := initial
    all_goals
      change reg (atPrefix l ds) .rsp+0=reg (atPrefix l entry) .rsp-968 at depth
      have plusZero (v : BitVec 64) : v+0=v := BitVec.add_zero v
      rw [plusZero] at depth
      refine ⟨entry,tail,ls,main,depth,depth.symm ▸ ret,?_⟩
      intro a member; rw [depth]; exact words a member
  obtain ⟨entry,tail,ls,main,depth,ret,words⟩ := start
  have finalWord (a : X86.Syntax.Reg × Nat) (h : a∈savedRegisters) :
      Word z (reg (atPrefix l ds) .rsp+BitVec.ofNat 64 a.2) 8 (reg (atPrefix l entry) a.1).toNat := by
    apply keptWord mem _ (words a h)
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have returned := keptWord (v:=(0x405ef3 : BitVec 64)) mem (k:=968) (by decide) ret
  have nextSp : reg z .rsp+8=reg (atPrefix l ds) .rsp := by rw [stack,BitVec.sub_add_cancel]
  cases k <;> refine ⟨entry,tail++p,(congrArg (· ++ p) ls).trans (List.append_assoc ..),main,?_,?_,?_,?_⟩
  all_goals first
    | exact depth ▸ object
    | exact state ▸ nextSp.trans depth
    | exact state ▸ depth ▸ returned
    | exact fun a h => state ▸ depth ▸ finalWord a h

/-- The actual entry registers and return word determine which ownership
facts pass to the sampler, tokenizer or transformer destructor. -/
theorem entryData {l H ds p z c} (k : LegPlans.Cleanup) (cut : CutState l (source k) ds H)
    (state : atPrefix l (ds++p)=z)
    (data_ : DestructorMemory l H (atPrefix l ds) z (reg (atPrefix l ds) .rsp))
    (stack : reg z .rsp=reg (atPrefix l ds) .rsp-8) (bx : reg z .rbx=reg (atPrefix l ds) .rbx)
    (bp : reg z .rbp=reg (atPrefix l ds) .rbp)
    (arg : reg z .rdi=argument k (argsOf (ThreadContext.capture (atPrefix l ds))) c)
    (argStore : ∀ a, memLoad c a 64=memLoad (atPrefix l ds).external a 64)
    (frame : Resources l z (reg (atPrefix l ds) .rsp)) (inv : HeapInv (heapEnv l) z.external H)
    (ret : Word z (reg z .rsp) 8 k.site.pc.toNat) :
    (target k).layout l z ∧ CutExtra (target k) l (ds++p) H z ∧
      innerFrame l (target k) (ds++p) (reg (atPrefix l ds) .rsp) := by
  let s := atPrefix l ds
  let base := reg s .rsp
  have atBase : reg z .rsp+8=base := by rw [stack,BitVec.sub_add_cancel]
  have T := (sourceFrame k cut).2
  have transformer := data_.transformer T (bx.trans T.object)
  have stackIn : word (argsOf (ThreadContext.capture s)) 4=base := argsOf_get64 _ _ (by decide)
  cases k with
  | transformer =>
    refine ⟨ret,?_,?_⟩
    · change BeforeTransformer l H z (reg z .rsp+8); rw [atBase]; exact ⟨frame,transformer⟩
    · change reg (atPrefix l (ds++p)) .rdi=base+80
      rw [state]; change reg z .rdi=word (argsOf (ThreadContext.capture s)) 3 at arg
      have reg₀ : word (argsOf (ThreadContext.capture s)) 3=reg s .rbx := argsOf_get64 _ 3 (by decide)
      exact arg.trans (reg₀.trans T.object)
  | tokenizer =>
    obtain ⟨t,sorted,obj⟩ := cut.extra.2.2
    have tok := data_.tokenizer obj inv (bp.trans obj.object)
    refine ⟨ret,?_,?_⟩
    · change WithTokenizer l H z (reg z .rsp+8) ∧ Word z (reg z .rsp) 8 _
      rw [atBase]; exact ⟨⟨frame,transformer,t,sorted,tok⟩,ret⟩
    · change reg (atPrefix l (ds++p)) .rdi=base+368
      rw [state]; change reg z .rdi=word (argsOf (ThreadContext.capture s)) 5 at arg
      have reg₀ : word (argsOf (ThreadContext.capture s)) 5=reg s .rbp := argsOf_get64 _ 5 (by decide)
      exact arg.trans (reg₀.trans obj.object)
  | sampler =>
    have sample : memLoad z.external (base+56) 64=memLoad s.external (base+56) 64 := data_.frame 56 64 (by decide)
    refine ⟨ret,?_,?_⟩
    · change BeforeSampler l H z (reg z .rsp+8); rw [atBase]
      exact data_.beforeSampler cut.extra frame transformer inv bp
    · change reg (atPrefix l (ds++p)) .rdi=memLoad (atPrefix l (ds++p)).external (base+56) 64
      rw [state]
      change reg z .rdi=memLoad c (word (argsOf (ThreadContext.capture s)) 4+56) 64 at arg
      rw [stackIn,argStore] at arg
      exact arg.trans sample.symm

end ProvableZdr.Llama2c.Main.Cleanup.Cleanup
