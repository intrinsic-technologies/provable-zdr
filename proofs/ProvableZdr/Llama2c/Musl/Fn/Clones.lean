import ProvableZdr.Llama2c.Musl.Fn.CloneEntry
import ProvableZdr.Llama2c.Musl.Fn.Tail
import LinuxUserProofs.Musl.Program
import ProvableZdr.Llama2c.Img.Evals9

namespace ProvableZdr.Llama2c.Crt
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img
set_option maxRecDepth 16000

private abbrev Saved (v w : Regs) := VM.RegistersPreserved (48 :: calleeSaved) v w

local macro "saved_regs" : tactic => `(tactic| (
  intro i h
  simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (e|e|e|e|e|e|e|e|e|e|e|e) <;> subst i <;> rfl))

inductive CloneAction | register | deregister
namespace CloneAction

def name : CloneAction → Sym | .register => "register_tm_clones" | .deregister => "deregister_tm_clones"
noncomputable def ir : CloneAction → Func KernelData
  | .register => Fn.register_tm_clones.ir place_register_tm_clones
  | .deregister => Fn.deregister_tm_clones.ir place_deregister_tm_clones
noncomputable def entry : CloneAction → Body KernelData
  | .register => Fn.register_tm_clones.b0 place_register_tm_clones
  | .deregister => Fn.deregister_tm_clones.b0 place_deregister_tm_clones
noncomputable def ret : CloneAction → Body KernelData
  | .register => Fn.register_tm_clones.b3 place_register_tm_clones
  | .deregister => Fn.deregister_tm_clones.b3 place_deregister_tm_clones
def prefixLength : CloneAction → Nat | .register => 9 | .deregister => 4

theorem lookup (a : CloneAction) : image.func a.name=some a.ir := by
  cases a
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.register_tm_clones.fn,place_register_tm_clones⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="register_tm_clones")) rfl
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.deregister_tm_clones.fn,place_deregister_tm_clones⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="deregister_tm_clones")) rfl

private noncomputable abbrev block (a : CloneAction) (n : Nat) (body : Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨a.name,n,0,⟨v,body,m⟩,[]⟩

open Fn.deregister_tm_clones in
private theorem emptyDeregister :
    (cmpSpec (place_deregister_tm_clones.pc Fn.deregister_tm_clones.code 1 + 7 +
      BitVec.signExtend 64 (place_deregister_tm_clones.rel32 Fn.deregister_tm_clones.code 1))
      (place_deregister_tm_clones.pc Fn.deregister_tm_clones.code 0 + 7 +
      BitVec.signExtend 64 (place_deregister_tm_clones.rel32 Fn.deregister_tm_clones.code 0))).ZF=true := by decide +kernel

private theorem skip (a : CloneAction) (v : Regs) (m : KernelData) :
    ∃ w, (block a 0 a.entry v m).blockStep image=.next (block a 3 a.ret w m) ∧ Keep v w ∧ Saved v w := by
  have dest : a.ir.blocks 3=some a.ret := by cases a <;> rfl
  rw [Thread.blockStep_enter a.lookup]
  cases a
  · rw [entry,registerEval]
    refine ⟨?_,?move,?_⟩
    case move =>
      apply Eq.trans (Thread.transfer_jump_local ..)
      rw [Thread.enter_of_blocks (lookup .register) dest]; rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by saved_regs⟩
  · rw [entry,Fn.deregister_tm_clones.b0_eval,ite_eq_left emptyDeregister]
    refine ⟨?_,?move,?_⟩
    case move =>
      apply Eq.trans (Thread.transfer_jump_local ..)
      rw [Thread.enter_of_blocks (lookup .deregister) dest]; rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by saved_regs⟩

end CloneAction

def cloneSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable
  post c o := c.Returns o ∧ o.store=c.mem ∧ o.values[4]=⟨64,c.rsp+8⟩ ∧ VM.RegistersPreserved calleeSaved c.args o.values

/-- Startup also needs the lifted x87 fswRest field across the callback. -/
def cloneStatusSpec : FnSpec KernelData := {cloneSpec with
  post := fun c o => c.Returns o ∧ o.store=c.mem ∧ o.values[4]=⟨64,c.rsp+8⟩ ∧
    VM.RegistersPreserved (48 :: calleeSaved) c.args o.values}

private theorem forgetStatus {g B} (h : SatisfiesWithin image g cloneStatusSpec B) :
    SatisfiesWithin image g cloneSpec B := by
  intro c v m ready
  obtain ⟨t,o,entered,path,abi,mem,sp,saved⟩ := h c v m ready
  exact ⟨t,o,entered,path,abi,mem,sp,saved.mono (fun _ hi => .tail _ hi)⟩

/-- The frozen TM-clone array is empty. Both CRT routines take the direct
    return, preserving the whole store, DF, caller stack and saved registers. -/
private theorem clonesStatus (a : CloneAction) : SatisfiesWithin image a.name cloneStatusSpec (fun _ => a.prefixLength+1) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ready⟩
  have enter : Thread.enterFn image a.name c.args c.mem []=some (a.block 0 a.entry c.args c.mem) := by
    rw [Thread.enterFn_of_func a.lookup]; cases a <;> rfl
  obtain ⟨w,step,kept,saved⟩ := a.skip c.args c.mem
  have read : Readable c.mem (w[4].get 64) 8 := kept.2.1 ▸ ready.1
  have low : (memLoad c.mem (w[4].get 64) 64).toNat<Memory.userLimit := kept.2.1 ▸ ready.2
  refine ⟨_,?_,enter,ExecWithin.step a.lookup (N:=a.prefixLength) (by cases a <;> decide)
    (by cases a <;> decide) step (ExecWithin.doneAt a.lookup ?done (by cases a <;> decide)),?_⟩
  case done =>
    rw [Thread.blockStep_enter a.lookup]
    cases a <;> unfold CloneAction.ret
    all_goals first | rw [Fn.register_tm_clones.b3_eval] | rw [Fn.deregister_tm_clones.b3_eval]
    all_goals simp only [read,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    all_goals rfl
  refine ⟨(leaf_returns kept rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1,rfl,?_,saved.trans (by saved_regs)⟩
  change (⟨64,word w 4+8⟩ : Value)=⟨64,word c.args 4+8⟩
  rw [word,kept.2.1]; rfl

theorem clones_within (a : CloneAction) : SatisfiesWithin image a.name cloneSpec (fun _ => a.prefixLength+1) :=
  forgetStatus (clonesStatus a)

private theorem dummyLookup : image.func "frame_dummy"=some (Fn.frame_dummy.ir place_frame_dummy) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.frame_dummy.fn,place_frame_dummy⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="frame_dummy")) rfl

/-- The initializer tail-jumps to register_tm_clones on the same hardware stack. -/
theorem frameDummyStatus : SatisfiesWithin image "frame_dummy" cloneStatusSpec (fun _ => 12) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret⟩
  let t : Thread KernelData := ⟨"frame_dummy",0,0,⟨c.args,Fn.frame_dummy.b0 place_frame_dummy,c.mem⟩,[]⟩
  have enter : Thread.enterFn image "frame_dummy" c.args c.mem []=some t := by rw [Thread.enterFn_of_func dummyLookup]; rfl
  have front : ∃ v, t.blockStep image=.ofOption (Thread.enterFn image "register_tm_clones" v c.mem []) ∧
      Keep c.args v ∧ Saved c.args v := by
    refine ⟨?_,?move,?_⟩
    case move => rw [Thread.blockStep_enter dummyLookup,Fn.frame_dummy.b0_eval,Thread.transfer_jump_fn]
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by saved_regs⟩
  obtain ⟨v,step,k,saved⟩ := front
  obtain ⟨u,o,ent,run,post,mem,outSp,outSave⟩ := clonesStatus .register ⟨v,c.mem⟩ v c.mem ⟨⟨rfl,rfl⟩,k.tail_returnable ret⟩
  change Thread.enterFn image "register_tm_clones" v c.mem []=some u at ent
  rw [ent] at step
  exact ⟨t,o,enter,ExecWithin.step dummyLookup (N:=2) (by decide) (by decide) step run,k.tail_returns post,mem,by simpa only [Call.rsp,word,k.2.1] using outSp,saved.trans outSave⟩

theorem frameDummy_within : SatisfiesWithin image "frame_dummy" cloneSpec (fun _ => 12) :=
  forgetStatus frameDummyStatus

/-- Supply the pure initializer row of musl's callback interface. The empty
    clone table leaves every observation of kernel memory unchanged. -/
theorem frameDummy_callback (E : HookEffects) (addr : BitVec 64) (h : HookFootprint)
    (identity : ∀ n, E.applyHook addr n=n) :
    SatisfiesWithin image "frame_dummy" (E.spec addr image.code h) (fun _ => 12) := by
  rintro ⟨v,m⟩ args k ⟨ha,hk,_,_,read,low,_,_,_,_⟩
  subst args; subst k
  obtain ⟨t,o,enter,run,post,mem,sp,saved⟩ := frameDummy_within ⟨v,m⟩ v m ⟨⟨rfl,rfl⟩,read,low⟩
  exact ⟨t,o,enter,run,⟨sp,saved,post.1,mem ▸ KeptApart.refl m _⟩,by rw [identity,mem]⟩

end ProvableZdr.Llama2c.Crt
