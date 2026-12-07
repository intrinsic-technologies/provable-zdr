import ProvableZdr.Llama2c.Main.Cleanup.Calls
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.Main.Cleanup.Locality
import ProvableZdr.Llama2c.Img.Fn.main.Instrs

namespace ProvableZdr.Llama2c.Main.Cleanup.Cleanup
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private noncomputable def calleeBody : LegPlans.Cleanup → Body KernelData
  | .sampler => Img.Fn.free.b0 Img.place_free
  | .tokenizer => Img.Fn.free_tokenizer.b0 Img.place_free_tokenizer
  | .transformer => Img.Fn.free_transformer.b0 Img.place_free_transformer

noncomputable def after (k : LegPlans.Cleanup) (c : Call) : Thread KernelData :=
  ⟨k.site.name,0,0,⟨c.args,calleeBody k,c.mem⟩,k.site.frames []⟩

theorem linkedCallee (k : LegPlans.Cleanup) (c : Call) :
    Thread.enterFn Img.image k.site.name c.args c.mem (k.site.frames [])=some (after k c) ∧
    Thread.pc Img.image (after k c)=some (target k).pc := by
  cases k with
  | sampler =>
    have f : Img.image.func "free"=some (Img.Fn.free.ir Img.place_free) :=
      Image.ofList_func (code:=Img.code) Img.namesNodup (i:=39) rfl
    refine ⟨?_,?_⟩
    · change Thread.enterFn Img.image "free" _ _ _ = _
      rw [Thread.enterFn_of_func f,Thread.enter_of_func f]; rfl
    · rw [Thread.pc_entry _ _ rfl]; exact Image.ofList_blockAddr (code:=Img.code) Img.namesNodup (i:=39) rfl 0
  | tokenizer =>
    have f : Img.image.func "free_tokenizer"=some (Img.Fn.free_tokenizer.ir Img.place_free_tokenizer) :=
      Image.ofList_func (code:=Img.code) Img.namesNodup (i:=21) rfl
    refine ⟨?_,?_⟩
    · change Thread.enterFn Img.image "free_tokenizer" _ _ _ = _
      rw [Thread.enterFn_of_func f,Thread.enter_of_func f]; rfl
    · rw [Thread.pc_entry _ _ rfl]; exact Image.ofList_blockAddr (code:=Img.code) Img.namesNodup (i:=21) rfl 0
  | transformer =>
    have f : Img.image.func "free_transformer"=some (Img.Fn.free_transformer.ir Img.place_free_transformer) :=
      Image.ofList_func (code:=Img.code) Img.namesNodup (i:=17) rfl
    refine ⟨?_,?_⟩
    · change Thread.enterFn Img.image "free_transformer" _ _ _ = _
      rw [Thread.enterFn_of_func f,Thread.enter_of_func f]; rfl
    · rw [Thread.pc_entry _ _ rfl]; exact Image.ofList_blockAddr (code:=Img.code) Img.namesNodup (i:=17) rfl 0

private theorem callCount (k : LegPlans.Cleanup) (v : Regs) (m : KernelData)
    (write : Writable Img.code m (word v 4-8) 8) :
    ∃ c, LegPlans.Cleanup.Args v m (k.pointer v) k.site.pc c ∧ c.ret=k.site.pc ∧
      StepsN Img.image (match k with | .sampler => 1 | _ => 2) (LegPlans.bodyAt k.label k.body v m []) (after k c) := by
  obtain ⟨c,args,step,ret⟩ := LegPlans.Cleanup.callBlock k v m [] write
  rw [(linkedCallee k c).1] at step
  have path := StepsN.of_blockStep (F:=Img.Fn.main.ir Img.place_main) Main.lookup step
  refine ⟨c,args,ret,?_⟩
  cases k <;> exact path

/-- One argument instruction and one hardware CALL in each destructor leg.
The sampler load crosses the block-26 edge before the CALL in block 27. -/
theorem program (k : LegPlans.Cleanup) (v : Regs) (m : KernelData)
    (read : Readable m (word v 4+56) 8) (write : Writable Img.code m (word v 4-8) 8) :
    ∃ c, LegPlans.Cleanup.Args v m (argument k v m) k.site.pc c ∧ c.ret=k.site.pc ∧
      StepsN Img.image 2 (before k v m) (after k c) := by
  cases k with
  | sampler =>
    obtain ⟨w,step,ptr,sp,bx,bp,ctrl,df⟩ := LegPlans.Cleanup.samplerLoad v m [] read
    obtain ⟨c,args,ret,last⟩ := callCount .sampler w m (sp ▸ write)
    have first : StepsN Img.image 1 (before .sampler v m) (LegPlans.bodyAt 27 (Img.Fn.main.b27 Img.place_main) w m []) :=
      StepsN.of_blockStep (F:=Img.Fn.main.ir Img.place_main) Main.lookup step
    exact ⟨c,⟨args.ptr.trans ptr,args.sp.trans (congrArg (·-8) sp),by rw [args.store,sp],
      args.bx.trans bx,args.bp.trans bp,args.controls.trans ctrl,args.df.trans df⟩,ret,first.trans last⟩
  | tokenizer => exact callCount .tokenizer v m write
  | transformer => exact callCount .transformer v m write

private theorem loadAddr (p : BitVec 64) (rs : List Reg) (args : Values Value rs.length)
    (m : KernelData) (f st dl tm) (next : BitVec 64) :
    AddrMode.addr (.sib 4 none 0 (.d8 0x38)) (Op.state p rs args (expiredKernel m f st dl tm)) next =
      AddrMode.addr (.sib 4 none 0 (.d8 0x38)) (Op.state p rs args m) next := by
  have eq : Op.state p rs args (expiredKernel m f st dl tm) =
      {Op.state p rs args m with external:=expiredKernel m f st dl tm} := stateOf_replace_external ..
  rw [eq]; rfl

private theorem blockLocalAt (π : Placement) (cm : X86.UserProcess.CodeMap) :
    ExpiryLocal cm (Img.Fn.main.b26 π) ∧ ExpiryLocal cm (Img.Fn.main.b27 π) ∧
    ExpiryLocal cm (Img.Fn.main.b28 π) ∧ ExpiryLocal cm (Img.Fn.main.b29 π) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [Img.Fn.main.b26,Img.Fn.main.b27,Img.Fn.main.b28,Img.Fn.main.b29,ExpiryLocal,and_true]
  all_goals repeat' apply And.intro
  all_goals first | (intro args m val k step; exact op_eval_backing _ _ _ _ _ _ step) | intro args m file st dl tm
  all_goals first
    | (apply out_eval_expired; first | exact (movR64M64Effect_footprint ..).isLocal
                                     | exact (movR64R64Effect_footprint ..).isLocal)
    | (rw [exec_rip_kernel (by intro t; rfl),exec_rip_kernel (by intro t; rfl)]; rfl)
    | (rw [exec_load_kernel (by intro t; simp only [movR64M64Effect_components]; rfl),
           exec_load_kernel (by intro t; simp only [movR64M64Effect_components]; rfl)]
       simp only [loadAddr,readable_expired]; split <;> rfl)
    | (simp only [callEffect_exec_kernel,read_opState_expired,writable_expired,memStore_expiredKernel]; split <;> rfl)
    | (rw [OpOn.eval_out_kernel,OpOn.eval_out_kernel]; simp only [Op.state,stateOf_replace_external _ _ m (expiredKernel m file st dl tm)]; rfl)
    | rfl

private abbrev blockLocal := blockLocalAt Img.place_main Img.code

def labelAt : LegPlans.Cleanup → Nat → Nat
  | .sampler,j => 26+j
  | .tokenizer,_ => 28
  | .transformer,_ => 29

def indexAt : LegPlans.Cleanup → Nat → Nat
  | .sampler,_ => 0
  | _,j => j

private theorem movStore (k : LegPlans.Cleanup) (regular : k≠.sampler) {v m t}
    (step : (before k v m).step Img.image=.next t) : t.cursor.store=m := by
  cases k with
  | sampler => exact (regular rfl).elim
  | tokenizer | transformer =>
    rw [Thread.step_inside Main.lookup (by change 1<2; decide)] at step
    split at step
    · rename_i c moved
      cases step
      change c.store=m
      first
        | change Block.advance (dialect Img.code) 2 (Img.Fn.main.b28 Img.place_main) v m = some c at moved
        | change Block.advance (dialect Img.code) 2 (Img.Fn.main.b29 Img.place_main) v m = some c at moved
      first
        | simp only [Img.Fn.main.b28,Block.advance,dialect_eval,OpOn.eval_out_kernel,
            exec_rip_kernel (e:=movR64R64Effect (Img.place_main.pc Img.Fn.main.code 117) 7 5) (fun _ => rfl)] at moved
          cases moved
          rfl
        | simp only [Img.Fn.main.b29,Block.advance,dialect_eval,OpOn.eval_out_kernel,
            exec_rip_kernel (e:=movR64R64Effect (Img.place_main.pc Img.Fn.main.code 119) 7 3) (fun _ => rfl)] at moved
          cases moved
          rfl
    · cases step

/-- A proper prefix has retired at most the argument load or move. Its
selected thread still has the caller store and an expiry-local next instruction. -/
theorem interior (k : LegPlans.Cleanup) {v m j t} (read : Readable m (word v 4+56) 8)
    (path : StepsN Img.image j (before k v m) t) (short : j<2) :
    t.fn="main" ∧ t.label=labelAt k j ∧ t.index=indexAt k j ∧ t.cursor.store=m ∧
      ExpiryLocal Img.code t.cursor.body := by
  cases k with
  | sampler =>
    cases j with
    | zero => cases path; exact ⟨rfl,rfl,rfl,rfl,blockLocal.1⟩
    | succ j =>
      obtain rfl : j=0 := by omega
      obtain ⟨w,step,_⟩ := LegPlans.Cleanup.samplerLoad v m [] read
      have first : StepsN Img.image 1 (before .sampler v m) (LegPlans.bodyAt 27 (Img.Fn.main.b27 Img.place_main) w m []) :=
        StepsN.of_blockStep (F:=Img.Fn.main.ir Img.place_main) Main.lookup step
      cases ReturnBlock.unique path first
      exact ⟨rfl,rfl,rfl,rfl,blockLocal.2.1⟩
  | tokenizer | transformer =>
    have atBlock := BuildTokenizerSampler.localInsideBlock path Main.lookup (by change 0+j<2; omega)
      (by first | exact blockLocal.2.2.1 | exact blockLocal.2.2.2)
    refine ⟨atBlock.1,atBlock.2.1,by have ix : t.index=0+j := atBlock.2.2.1; exact (ix.trans (Nat.zero_add j)),?_,atBlock.2.2.2⟩
    cases path with
    | zero => rfl
    | @succ j _ mid _ next tail =>
      obtain rfl : j=0 := by omega
      cases tail
      first | exact movStore .tokenizer (by intro e; cases e) next | exact movStore .transformer (by intro e; cases e) next

end ProvableZdr.Llama2c.Main.Cleanup.Cleanup
