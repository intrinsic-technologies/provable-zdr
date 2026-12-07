import ProvableZdr.Llama2c.Img.Fn.main
import ProvableZdr.Llama2c.Img.Fn.strcmp
import ProvableZdr.Llama2c.Img.Image
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main

set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

private theorem expiredOpState (p : BitVec 64) (rs : List Reg) (args : Values Value rs.length)
    (k : KernelData) (f : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    Op.state p rs args (expiredKernel k f st dl tm) =
      {Op.state p rs args k with external := expiredKernel k f st dl tm} :=
  stateOf_replace_external ..

private theorem expiredAddr (am : AddrMode) (s : KernelState) (k : KernelData) (next : BitVec 64) :
    am.addr {s with external := k} next = am.addr s next := by
  cases am with
  | base => rfl
  | sib b i sc d => cases i <;> rfl
  | rip => rfl
  | abs i sc d => cases i <;> rfl

local macro "main_no_mem" : tactic => `(tactic|
  (intro t; first | (simp only [testR32R32Effect_components, cmpR32R32Effect_components,
    addR64Imm8Effect_components, testR8R8Effect_components,
    leaR64Effect_components, movR64R64Effect_components, movR32M32LowEffect_components,
    movR64M64Effect_components] <;> rfl) | rfl))

local macro "inline_local" : tactic => `(tactic| focus
  repeat' apply And.intro
  all_goals first
    | (intro args m val k step; exact op_eval_backing _ _ _ _ _ _ step)
    | intros args k f st dl tm
  all_goals first
    | (apply out_eval_expired
       first
       | exact (movR32M32LowEffect_footprint ..).isLocal
       | exact (testR32R32Effect_footprint ..).isLocal
       | exact (cmpR32R32Effect_footprint ..).isLocal
       | exact (leaR64Effect_footprint ..).isLocal
       | exact (movR64M64Effect_footprint ..).isLocal
       | exact (movR64R64Effect_footprint ..).isLocal
       | exact (movsxdR64M32Effect_footprint ..).isLocal
       | exact (callEffect_footprint (0#64) _ _).isLocal
       | exact (retEffect_footprint (0#64)).isLocal
       | exact (movR32Imm32Effect_footprint ..).isLocal
       | exact (movR32R32Effect_footprint ..).isLocal
       | exact (addR64Imm8Effect_footprint ..).isLocal
       | exact (cmpR8R8Effect_footprint ..).isLocal
       | exact (movzxR32M8Effect_footprint ..).isLocal
       | exact (movzxR32R8Effect_footprint ..).isLocal
       | exact (subR32R32Effect_footprint ..).isLocal
       | exact (testR8R8Effect_footprint ..).isLocal
       | exact (xorR32R32Effect_footprint ..).isLocal)
    | (rw [exec_rip_kernel (by main_no_mem), exec_rip_kernel (by main_no_mem)]; rfl)
    | (change some (_,_) = Option.map _ (some (_, _)); rfl)
    | skip
  all_goals first
    | rw [exec_load_kernel (by main_no_mem), exec_load_kernel (by main_no_mem)]
    | (rw [exec_push_kernel,exec_push_kernel])
    | (rw [exec_ret_kernel (by main_no_mem),exec_ret_kernel (by main_no_mem)])
    | (rw [movM64R64Effect_exec_kernel,movM64R64Effect_exec_kernel] <;> try rfl)
    | (rw [movM32R32LowEffect_exec_kernel,movM32R32LowEffect_exec_kernel] <;> try rfl)
  all_goals try simp only [read_opState_expired]
  all_goals try simp only [expiredOpState,expiredAddr,readable_expired,writable_expired,memLoad_expiredKernel]
  all_goals split <;> rename_i test <;> (try simp only [test,↓reduceIte,Option.map_some,Option.map_none,
    memStore_expiredKernel]) <;> try rfl)

/-- The native main blocks between the transformer and tokenizer, and between the
tokenizer and malloc, commute with timer expiries at each operation. -/
theorem builderBlocksLocal (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b17 π) ∧ ExpiryLocal cm (b45 π) ∧ ExpiryLocal cm (b19 π) ∧ ExpiryLocal cm (b20 π) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [b17,b45,b19,b20,ExpiryLocal,and_true]
  all_goals inline_local

/-- Both mode tests, their branches and the final chat CALL commute with expiries. -/
theorem modeBlocksLocal (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b21 π) ∧ ExpiryLocal cm (b22 π) ∧ ExpiryLocal cm (b23 π) ∧
    ExpiryLocal cm (b24 π) ∧ ExpiryLocal cm (b25 π) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [b21,b22,b23,b24,b25,ExpiryLocal,and_true] <;> inline_local

private theorem strcmpLocal0 (π : Placement) (cm : CodeMap) : ExpiryLocal cm (Img.Fn.strcmp.b0 π) := by
  simp only [Img.Fn.strcmp.b0,ExpiryLocal,and_true]
  inline_local

private theorem strcmpLocal1 (π : Placement) (cm : CodeMap) : ExpiryLocal cm (Img.Fn.strcmp.b1 π) := by
  simp only [Img.Fn.strcmp.b1,ExpiryLocal,and_true]
  inline_local

set_option maxHeartbeats 4000000 in
private theorem strcmpLocal2 (π : Placement) (cm : CodeMap) : ExpiryLocal cm (Img.Fn.strcmp.b2 π) := by
  simp only [Img.Fn.strcmp.b2,ExpiryLocal,and_true]
  repeat' apply And.intro
  all_goals first
    | (intro args k value k' go; exact op_eval_backing _ _ _ _ _ _ go)
    | intros args k f st dl tm
  all_goals first
    | exact out_eval_expired cm _ _ _ (addR64Imm8Effect_footprint ..).isLocal _ _ _ _ _ _ _ _
    | exact out_eval_expired cm _ _ _ (testR8R8Effect_footprint ..).isLocal _ _ _ _ _ _ _ _
    | (rw [exec_rip_kernel (by main_no_mem),exec_rip_kernel (by main_no_mem)]; rfl)
    | (change some (_,_) = Option.map _ (some (_,_)); rfl)

private theorem strcmpLocal3 (π : Placement) (cm : CodeMap) : ExpiryLocal cm (Img.Fn.strcmp.b3 π) := by
  simp only [Img.Fn.strcmp.b3,ExpiryLocal,and_true]
  inline_local

private theorem strcmpLocal4 (π : Placement) (cm : CodeMap) : ExpiryLocal cm (Img.Fn.strcmp.b4 π) := by
  simp only [Img.Fn.strcmp.b4,ExpiryLocal,and_true]
  inline_local

private theorem strcmpLocal5 (π : Placement) (cm : CodeMap) : ExpiryLocal cm (Img.Fn.strcmp.b5 π) := by
  simp only [Img.Fn.strcmp.b5,ExpiryLocal,and_true]
  inline_local

/-- Every block of the linked strcmp, including its RET, commutes with expiries. -/
theorem strcmpBlocksLocal (π : Placement) (cm : CodeMap) :
    let loc := ExpiryLocal cm (n:=Reg.count)
    loc (Img.Fn.strcmp.b0 π) ∧ loc (Img.Fn.strcmp.b1 π) ∧ loc (Img.Fn.strcmp.b2 π) ∧
    loc (Img.Fn.strcmp.b3 π) ∧ loc (Img.Fn.strcmp.b4 π) ∧ loc (Img.Fn.strcmp.b5 π) := by
  exact ⟨strcmpLocal0 π cm,strcmpLocal1 π cm,strcmpLocal2 π cm,strcmpLocal3 π cm,strcmpLocal4 π cm,strcmpLocal5 π cm⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
