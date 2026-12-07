import ProvableZdr.Llama2c.Main.Cleanup.CRT
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.Cleanup.Locality
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix

namespace ProvableZdr.Llama2c.Main.Cleanup.CRT
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Composition.CallLegs

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem admitted {l s} (here : Here carry l .mainBack s) :
    let t := before (argsOf (ThreadContext.capture s)) s.external []
    let x := launchThread Img.image s l.tid (some t)
    Agrees Img.instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask s l.tid := by
  obtain ⟨u,found,ag,run,only⟩ := enterCutNil here Img.instrs
  have entered := Thread.enter_of_blocks (img:=Img.image) (args:=argsOf (ThreadContext.capture s))
    (m:=s.external) (stack:=[]) callerFn (show (Img.Fn.libc_start_main_stage2.ir Img.place_libc_start_main_stage2).blocks 2 = _ from rfl)
  change Thread.enter Img.image "libc_start_main_stage2" 2 _ _ [] = some (before _ _ []) at entered
  cases Option.some.inj (entered.symm.trans found)
  exact ⟨ag,run,only⟩

/-- Before the CALL only MOV EDI,EAX has run. Its two lifted operations keep the store. -/
theorem interiorStore {v m j t} (path : StepsN Img.image j (before v m []) t) (short : j<2) :
    t.cursor.store=m := by
  cases path with
  | zero => rfl
  | @succ k _ u _ step rest =>
    obtain rfl : k=0 := by omega
    cases rest
    rw [Thread.step_inside callerFn (by change 1<2; decide)] at step
    split at step
    · rename_i c moved
      cases step
      change c.store=m
      change Block.advance (dialect Img.code) 2 (Img.Fn.libc_start_main_stage2.b2 Img.place_libc_start_main_stage2) v m = some c at moved
      simp only [Img.Fn.libc_start_main_stage2.b2,Block.advance,dialect_eval,OpOn.eval_out_kernel,
        exec_rip_kernel (e:=movR32R32Effect (Img.place_libc_start_main_stage2.pc Img.Fn.libc_start_main_stage2.code 15) 2 7 0)
          (fun _ => rfl)] at moved
      cases moved
      rfl
    · cases step

theorem localCursor {v m j t} (path : StepsN Img.image j (before v m []) t) (short : j<2) :
    ExpiryLocal Img.code t.cursor.body :=
  (BuildTokenizerSampler.localInsideBlock path callerFn (by change 0+j<2; omega) epilogueLocality.2).2.2.2

private theorem valueAt {G : Image.Instrs engineMachine Img.image} {c x tid}
    (ag : Agrees G.lifting x) (run : Running x tid (after c [])) (i : Nat) (hi : i<Reg.count)
    (live : (i,i) ∈ entryMap (Img.Fn.exit.live 0)) :
    (argsOf (ThreadContext.capture x.machine))[i] = c.args[i] := by
  obtain ⟨e,registered,fn⟩ := Image.func_eq_some exitFn
  have zero : e.func.blocks 0 = some (Img.Fn.exit.b0 Img.place_exit) := by rw [fn]; rfl
  have map : G.knows (after c []) = entryMap (Img.Fn.exit.live 0) := by
    rw [G.knows_of (t:=after c []) registered]
    change (((G.fn _ e registered).instrs 0).drop 0).2.map = _
    rw [InstrsOn.drop_zero]
    exact ((G.fn _ e registered).block 0 _ zero).entry.trans (by rw [fn]; rfl)
  obtain ⟨_,val⟩ := (runningAt (G:=G) ag run).2.at_knows i i (map ▸ live)
  rw [argsOf_get,Reg.ofContext_capture]
  exact val.symm

theorem physicalControls {G : Image.Instrs engineMachine Img.image} {c x tid}
    (ag : Agrees G.lifting x) (run : Running x tid (after c [])) :
    word (argsOf (ThreadContext.capture x.machine)) 53 = word c.args 53 ∧
    (argsOf (ThreadContext.capture x.machine))[22] = c.args[22] :=
  ⟨congrArg (Value.get 64) (valueAt ag run 53 (by decide) (by decide +kernel)),
    valueAt ag run 22 (by decide) (by decide +kernel)⟩

theorem physical {G : Image.Instrs engineMachine Img.image} {c x tid}
    (ag : Agrees G.lifting x) (run : Running x tid (after c [])) :
    ∀ r ∈ [X86.Syntax.Reg.rdi,.rsp,.rbx,.rbp,.r12,.r13,.r14,.r15],
      reg x.machine r = word c.args r.fin.val (by have := r.fin.isLt; unfold Reg.count; omega) := by
  intro r member
  have present : (r.fin.val,r.fin.val) ∈ entryMap (Img.Fn.exit.live 0) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have small : r.fin.val < Reg.count := by have := r.fin.isLt; unfold Reg.count; omega
  have found := valueAt ag run r.fin.val small present
  have eq (s : KernelState) (r : X86.Syntax.Reg) :
      word (argsOf (ThreadContext.capture s)) r.fin.val (by have := r.fin.isLt; unfold Reg.count; omega) = reg s r := by
    cases r <;> exact argsOf_get64 _ _ (by decide)
  exact (eq _ _).symm.trans (congrArg (Value.get 64) found)

theorem savedAtExit {l ds turns z} (source : Saved l .mainBack ds)
    (same : atPrefix l (ds++turns) = z)
    (sp : reg z .rsp = reg (atPrefix l ds) .rsp-8)
    (regs : ∀ save ∈ savedRegisters, reg z save.1 = reg (atPrefix l ds) save.1) :
    Saved l .exit (ds++turns) := by
  obtain ⟨entry,tail,prefix_,main,stack,kept⟩ := source
  refine ⟨entry,tail++turns,(congrArg (· ++ turns) prefix_).trans (List.append_assoc ..),main,?_,?_⟩
  · change reg (atPrefix l (ds++turns)) .rsp = reg (atPrefix l entry) .rsp
    change reg (atPrefix l ds) .rsp = reg (atPrefix l entry) .rsp+8 at stack
    rw [same,sp,stack,BitVec.add_sub_cancel]
  · intro save member; rw [same,regs save member,kept save member]

end ProvableZdr.Llama2c.Main.Cleanup.CRT
