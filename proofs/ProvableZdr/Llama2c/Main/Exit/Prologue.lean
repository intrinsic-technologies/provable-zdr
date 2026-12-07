import ProvableZdr.Mallocng.ScratchDepth.Interior.LocalFast
import ProvableZdr.Llama2c.Main.Exit.Hooks
import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Main.Exit.Block

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Img Composition.CallLegs.LocalExpiry
open LinuxUserProofs.Musl.ExitProof (exitAt locked)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

local macro "exit_components" : tactic => `(tactic|
  (intro s; first | rfl | (simp only [movR32R32Effect_components, movR64SegM64Effect_components,
    movR32M32LowEffect_components, xorR32R32Effect_components, cmpxchgMRAtEffect_components,
    cmpR32R32Effect_components, testR32R32Effect_components] <;> rfl)))

private theorem prologueLocal (cm : CodeMap) (π : Placement) :
    ExpiryLocal cm (Fn.exit.b0 π) ∧ ExpiryLocal cm (Fn.exit.b1 π) := by
  exact ⟨by local_instructions Fn.exit.b0, by local_instructions Fn.exit.b1⟩

/-- Take the native exit lock and follow the zero previous-owner branch to the
weak hook call. Every instruction in the two source blocks survives a timer expiry. -/
theorem takeLock {c : ExitCall} (entry : Exit.Entry c) (frames : List (Frame KernelData)) :
    ∃ w, Walk image 10 (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames)
      (exitAt 7 (Fn.exit.b7 place_exit) w (locked c (ExitSyms.of place_exit)) frames) ∧
      w[3] = ⟨64,c.code.setWidth 64⟩ ∧ w[4] = ⟨64,c.rsp-8⟩ := by
  obtain ⟨v,first,zero,status,stack,_⟩ := Exit.exit_entry entry frames
  obtain ⟨w,branch,kept⟩ := Exit.exit_test (m := locked c (ExitSyms.of place_exit)) (stack := frames) zero
  have lock : Walk image 8 _ _ := Walk.ofBlock (fn := Fn.exit.ir place_exit) (StepsN.of_blockStep (F := Fn.exit.ir place_exit) Exit.func_exit first)
    Exit.func_exit (by change 8 ≤ 8; decide) (prologueLocal code place_exit).1
  have test : Walk image 2 _ _ := Walk.ofBlock (fn := Fn.exit.ir place_exit) (StepsN.of_blockStep (F := Fn.exit.ir place_exit) Exit.func_exit branch)
    Exit.func_exit (by change 2 ≤ 2; decide) (prologueLocal code place_exit).2
  have append {i j : Nat} {a b d : Thread KernelData}
      (left : Walk image i a b) (right : Walk image j b d) : Walk image (j+i) a d := by
    induction left with
    | zero => exact right
    | succ body next _ ih => exact .succ body next (ih right)
  exact ⟨w,append lock test,(kept.get 3 (by decide) (by decide)).trans status,
    (kept.get 4 (by decide) (by decide)).trans stack⟩

private theorem lockStores (π : Placement) : Guarded (Fn.exit.b0 π) ∧ Guarded (Fn.exit.b1 π) := by
  constructor <;> simp only [Fn.exit.b0,Fn.exit.b1,Guarded,and_true] <;> repeat' constructor
  all_goals intro args m v k ev
  all_goals first
    | (change some (_,m) = some (v,k) at ev; cases ev; exact .same)
    | (rw [exec_rip_kernel (by exit_components)] at ev; cases ev; exact .same)
    | (rw [exec_load_kernel (by exit_components)] at ev; split at ev <;> cases ev; exact .same)
    | (unfold pushR64Effect at ev; rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact .write _ _ (by assumption))
    | (rw [exec_lockedRmw_kernel (by exit_components),cmpxchgMRAtEffect32_external] at ev
       split at ev <;> cases ev
       simp only [Op.state_external_kernel]
       first | exact .write _ _ (by first | assumption | exact ‹_ ∧ _›.1)
             | (split <;> first | exact .same | exact .write _ _ ‹_ ∧ _›.1))

private theorem lockDecode : ∀ i : Fin 10,
    let p := place_exit.pc Fn.exit.code i
    0x401000 ≤ p.toNat ∧ p.toNat+shutdownWidth p ≤ 0x401000+69718 ∧ shutdownDecode p = true := by
  delta shutdownDecode Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

/-- Lift the lock acquisition, including its push and successful atomic store,
into the checked shutdown walk leading to the weak hook. -/
theorem lockPrefix {c : ExitCall} (words : EntryWords c.mem) (entry : Exit.Entry c) (slots : Exit.History.Slots c)
    (frames : List (Frame KernelData)) {endAt k}
    (tail : ∀ w, HookRegisters c w (locked c (ExitSyms.of place_exit)) →
      ShutdownWalk endAt k (exitAt 7 (Fn.exit.b7 place_exit) w (locked c (ExitSyms.of place_exit)) frames)) :
    ShutdownWalk endAt (k+2+8) (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem frames) := by
  have e : image.entry "exit" = some ⟨Fn.exit.fn,place_exit⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩) (i:=entries.findIdx (fun fn => fn.fn.name=="exit")) rfl
  obtain ⟨v,go,prev,bx,sp,initial⟩ := Exit.exit_entry entry frames
  obtain ⟨w,branch,kept⟩ := Exit.exit_test (m:=locked c (ExitSyms.of place_exit)) (stack:=frames) prev
  apply prependBlockFrom (StepsN.of_blockStep (F:=Fn.exit.ir place_exit) Exit.func_exit go) Exit.func_exit
    (by change 8 ≤ 8; decide) (prologueLocal code place_exit).1 (lockStores place_exit).1
  · intro u fn label _ limit origin
    change u.fn="exit" at fn; change u.label=0 at label; change u.index<8 at limit
    obtain ⟨lo,hi,decoded⟩ := lockDecode ⟨u.index,by omega⟩
    refine ⟨place_exit.pc Fn.exit.code u.index,?_,lo,hi,decoded,?_⟩
    · change (image.entry u.fn).map _ = _; rw [fn,e,label]; change some (place_exit.pc Fn.exit.code (0+u.index)) = _; rw [Nat.zero_add]
    · by_cases initial : u.index = 0
      · obtain rfl := origin initial
        exact .inr ⟨rfl,words⟩
      · have table : ∀ i : Fin 8, i.val ≠ 0 → outsideSites (place_exit.pc Fn.exit.code i) = true := by decide +kernel
        exact .inl (table ⟨u.index,limit⟩ initial)
  apply prependBlock (StepsN.of_blockStep (F:=Fn.exit.ir place_exit) Exit.func_exit branch) Exit.func_exit
    (by change 2 ≤ 2; decide) (prologueLocal code place_exit).2 (lockStores place_exit).2
  · intro u fn label _ limit
    change u.fn="exit" at fn; change u.label=1 at label; change u.index<2 at limit
    obtain ⟨lo,hi,decoded⟩ := lockDecode ⟨8+u.index,by omega⟩
    have table : ∀ i : Fin 2, outsideSites (place_exit.pc Fn.exit.code (8+i)) = true := by decide +kernel
    refine ⟨place_exit.pc Fn.exit.code (8+u.index),?_,lo,hi,decoded,.inl (table ⟨u.index,limit⟩)⟩
    change (image.entry u.fn).map _ = _; rw [fn,e,label]; rfl
  exact tail w (HookRegisters.atLock entry slots w ((kept.get 3 (by decide) (by decide)).trans bx)
    ((kept.get 4 (by decide) (by decide)).trans sp)
    ((kept.get 53 (by decide) (by decide)).trans (initial.get 53 (by decide) (by decide)))
    ((kept.get 22 (by decide) (by decide)).trans (initial.get 22 (by decide) (by decide))))

end ProvableZdr.Llama2c.Main.Exit
