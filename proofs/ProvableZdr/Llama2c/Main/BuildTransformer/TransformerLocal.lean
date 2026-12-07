import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Img.Fn.main
import ProvableZdr.Llama2c.Img.Fn.build_transformer
import ProvableZdr.Llama2c.Img.Image
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.VM.TimerExpiry

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c Img.Fn.main

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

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

private theorem mapBranches {α β : Type} (f : α → β) (c : Prop) [Decidable c] (yes no : Option α) :
    (if c then yes else no).map f = if c then yes.map f else no.map f := by
  split <;> rfl

local macro "builder_no_writes" : tactic => `(tactic|
  (intro t; first | (simp only [andnpsXmmXmmEffect_components,
    andpsXmmXmmEffect_components,
    cmpssXmmXmmImm8Effect_components,
    comissXmmM32Effect_components,
    comissXmmXmmEffect_components,
    leaR64Effect_components,
    movR64M64Effect_components,
    movR64R64Effect_components,
    movapsXmmXmmEffect_components,
    movqR64XmmEffect_components,
    movssXmmM32Effect_components,
    orpsXmmXmmEffect_components,
    pxorXmmXmmEffect_components,
    testR64R64Effect_components,
    unpcklpsXmmXmmEffect_components] <;> rfl) | rfl))

local macro "prove_local" : tactic => `(tactic| focus
  repeat' apply And.intro
  all_goals first
    | (intro args m value k answer; exact op_eval_backing _ _ _ _ _ _ answer)
    | intros args k f st dl tm
  all_goals first
    | (apply out_eval_expired
       with_reducible first
      | exact (andnpsXmmXmmEffect_footprint ..).isLocal
      | exact (andpsXmmXmmEffect_footprint ..).isLocal
      | exact (cmpssXmmXmmImm8Effect_footprint ..).isLocal
      | exact (comissXmmM32Effect_footprint ..).isLocal
      | exact (comissXmmXmmEffect_footprint ..).isLocal
      | exact (leaR64Effect_footprint ..).isLocal
      | exact (movR64M64Effect_footprint ..).isLocal
      | exact (movR64R64Effect_footprint ..).isLocal
      | exact (movapsXmmXmmEffect_footprint ..).isLocal
      | exact (movqR64XmmEffect_footprint ..).isLocal
      | exact (movssXmmM32Effect_footprint ..).isLocal
      | exact (orpsXmmXmmEffect_footprint ..).isLocal
      | exact (pushR64Effect_footprint ..).isLocal
      | exact (pxorXmmXmmEffect_footprint ..).isLocal
      | exact (testR64R64Effect_footprint ..).isLocal
      | exact (unpcklpsXmmXmmEffect_footprint ..).isLocal
      | exact (callEffect_footprint (0#64) _ _).isLocal)
    | (change some (_,_) = Option.map _ (some (_,_)); rfl)
    | skip
  all_goals try simp only [exec_fpMasked_kernel,read_opState_expired,pushR64Effect_exec_kernel,callEffect_exec_kernel]
  all_goals first
    | (rw [exec_rip_kernel (by builder_no_writes),exec_rip_kernel (by builder_no_writes)])
    | (rw [exec_load_kernel (by builder_no_writes),exec_load_kernel (by builder_no_writes)])
    | skip
  all_goals try simp only [read_opState_expired,expiredOpState,expiredAddr,readable_expired,writable_expired,
    mapBranches,Option.map_some,Option.map_none,memLoad_expiredKernel,memStore_expiredKernel]
  all_goals rfl)

local macro "prove_files" : tactic => `(tactic| focus
  repeat' constructor
  all_goals intro args m value k ev origin files
  all_goals first
    | (change some (_,m) = some (value,k) at ev; cases ev; exact files)
    | skip
  all_goals try (rw [exec_fpMasked_kernel] at ev; split at ev <;> try contradiction)
  all_goals first
    | (rw [exec_rip_kernel (by builder_no_writes)] at ev; cases ev; exact files)
    | (rw [exec_load_kernel (by builder_no_writes)] at ev; split at ev <;> cases ev; exact files)
    | (rw [pushR64Effect_exec_kernel] at ev; split at ev <;> cases ev; exact files.store (by assumption))
    | (rw [callEffect_exec_kernel] at ev; split at ev <;> cases ev; exact files.store (by assumption)))

private theorem main12Rules (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b12 π) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b12 π) := by
  constructor
  · simp only [b12,ExpiryLocal,and_true]
    prove_local
  · simp only [b12,Llama2c.Main.BuildTokenizerSampler.BodyKeeps,and_true]
    prove_files

private theorem main13Rules (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b13 π) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b13 π) := by
  constructor
  · simp only [b13,ExpiryLocal,and_true]
    prove_local
  · simp only [b13,Llama2c.Main.BuildTokenizerSampler.BodyKeeps,and_true]
    prove_files

private theorem main14Rules (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b14 π) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b14 π) := by
  constructor
  · simp only [b14,ExpiryLocal,and_true]
    prove_local
  · simp only [b14,Llama2c.Main.BuildTokenizerSampler.BodyKeeps,and_true]
    prove_files

private theorem main16Rules (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b16 π) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b16 π) := by
  constructor
  · simp only [b16,ExpiryLocal,and_true]
    prove_local
  · simp only [b16,Llama2c.Main.BuildTokenizerSampler.BodyKeeps,and_true]
    prove_files

private theorem builderRules (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (Img.Fn.build_transformer.b0 π) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Img.Fn.build_transformer.b0 π) := by
  constructor
  · simp only [Img.Fn.build_transformer.b0,ExpiryLocal,and_true]
    prove_local
  · simp only [Img.Fn.build_transformer.b0,Llama2c.Main.BuildTokenizerSampler.BodyKeeps,and_true]
    prove_files

/-- Expiry commutes with all operations through the reader CALL. -/
theorem localBlocks (π : Placement) (cm : CodeMap) :
    ExpiryLocal cm (b12 π) ∧ ExpiryLocal cm (b13 π) ∧ ExpiryLocal cm (b14 π) ∧
      ExpiryLocal cm (b16 π) ∧ ExpiryLocal cm (Img.Fn.build_transformer.b0 π) :=
  ⟨(main12Rules π cm).1,(main13Rules π cm).1,(main14Rules π cm).1,(main16Rules π cm).1,(builderRules π cm).1⟩

/-- The stack pushes preserve every backing byte belonging to a file. -/
theorem fileBlocks :
    Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b12 Img.place_main) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b13 Img.place_main) ∧
    Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b14 Img.place_main) ∧ Llama2c.Main.BuildTokenizerSampler.BodyKeeps (b16 Img.place_main) ∧
    Llama2c.Main.BuildTokenizerSampler.BodyKeeps (Img.Fn.build_transformer.b0 Img.place_build_transformer) :=
  ⟨(main12Rules _ Img.code).2,(main13Rules _ Img.code).2,(main14Rules _ Img.code).2,
    (main16Rules _ Img.code).2,(builderRules _ Img.code).2⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter
