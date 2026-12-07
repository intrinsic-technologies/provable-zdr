import ProvableZdr.Llama2c.Main.Exit.Hooks
import ProvableZdr.Llama2c.Main.Exit.Block

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Img Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

private theorem localBodies (π : Placement) :
    ExpiryLocal code (Fn.exit.b7 π) ∧ ExpiryLocal code (Fn.__funcs_on_exit.b0 π) := by
  constructor
  · unfold Fn.exit.b7
    repeat' apply expiryLocal_cons
    · intros; apply out_eval_expired (F:=[]); exact (callEffect_footprint (0#64) _ _).isLocal
    · intros; simp only [callEffect_exec_kernel,read_opState_expired,writable_expired,memStore_expiredKernel]
      split <;> rfl
    · intros; rfl
    · trivial
  · unfold Fn.__funcs_on_exit.b0
    repeat' apply expiryLocal_cons
    all_goals first | trivial | intro args k file st dl tm
    all_goals first
      | (apply out_eval_expired (F:=[]); apply LocalWith.ofLocal; solve | simp only [x86_local])
      | (rw [exec_ret_kernel (by intro x; rfl),exec_ret_kernel (by intro x; rfl)]
         simp only [read_opState_expired,readable_expired,memLoad_expiredKernel]
         split <;> rfl)

private theorem guardedBodies (π : Placement) : Guarded (Fn.exit.b7 π) ∧ Guarded (Fn.__funcs_on_exit.b0 π) := by
  simp only [Fn.exit.b7,Fn.__funcs_on_exit.b0,Guarded,and_true]
  repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m) = some (v,k) at ev; cases ev; exact .same)
    | (rw [callEffect_exec_kernel] at ev; split at ev <;> cases ev; exact .write _ _ (by assumption))
    | (rw [exec_ret_kernel (by intro x; rfl)] at ev; split at ev <;> cases ev; exact .same)

private theorem cleanInstructions :
    shutdownDecode (place_exit.pc Fn.exit.code 15) = true ∧
    shutdownDecode (place___funcs_on_exit.pc Fn.__funcs_on_exit.code 0) = true := by
  delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

/-- The registry hook pushes its return address and immediately consumes it. A
timer expiry can intervene at either instruction before exit calls the destructor. -/
theorem weakPrefix {c w m} (slots : Slots c) (h : HookRegisters c w m) (rs : List (Frame KernelData))
    {endAt k} (tail : ∀ z u, HookRegisters c z u → ShutdownWalk endAt k (exitAt 8 (Fn.exit.b8 place_exit) z u rs)) :
    ShutdownWalk endAt (k+2) (exitAt 7 (Fn.exit.b7 place_exit) w m rs) := by
  obtain ⟨child,z,u,held,call,ret⟩ := weakBlocks slots h rs
  have exitEntry : image.entry "exit" = some ⟨Fn.exit.fn,place_exit⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩) (i:=entries.findIdx (fun e => e.fn.name=="exit")) rfl
  have weakEntry : image.entry "__funcs_on_exit" = some ⟨Fn.__funcs_on_exit.fn,place___funcs_on_exit⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.__funcs_on_exit.fn,place___funcs_on_exit⟩) (i:=entries.findIdx (fun e => e.fn.name=="__funcs_on_exit")) rfl
  have weakFn := Image.func_of_entry weakEntry
  apply prependBlock (StepsN.of_blockStep (F:=Fn.exit.ir place_exit) Exit.func_exit call) Exit.func_exit
    (by change 1 ≤ 1; decide) (localBodies _).1 (guardedBodies _).1
  · intro t name label _ bound
    change t.fn="exit" at name
    change t.label=7 at label
    change t.index<1 at bound
    have ix : t.index=0 := by omega
    refine ⟨place_exit.pc Fn.exit.code 15,?_,by decide,by decide,cleanInstructions.1,.inl (by decide)⟩
    change (image.entry t.fn).map _ = _
    rw [name,exitEntry,label,ix]; rfl
  apply prependBlock (StepsN.of_blockStep (F:=Fn.__funcs_on_exit.ir place___funcs_on_exit) weakFn ret)
    weakFn (by change 1 ≤ 1; decide) (localBodies _).2 (guardedBodies _).2
  · intro t name label _ bound
    change t.fn="__funcs_on_exit" at name
    change t.label=0 at label
    change t.index<1 at bound
    have ix : t.index=0 := by omega
    refine ⟨place___funcs_on_exit.pc Fn.__funcs_on_exit.code 0,?_,by decide,by decide,cleanInstructions.2,.inl (by decide)⟩
    change (image.entry t.fn).map _ = _
    rw [name,weakEntry,label,ix]; rfl
  exact tail z u held

end ProvableZdr.Llama2c.Main.Exit
