import ProvableZdr.Llama2c.Img.Evals0
import ProvableZdr.Llama2c.Img.Specs
import ProvableZdr.Llama2c.Basic.Common
import LinuxUserProofs.Musl.Exit.Proof

/-! Direct evaluation of the frozen musl exit path, including its call to the
linked stdio shutdown routine. The block proofs follow Musl.ExitProof. -/
namespace ProvableZdr.Llama2c.Exit
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl ProvableZdr.Llama2c.Img
open LinuxUserProofs.Musl.ExitProof (exitAt locked apart_shrink)

theorem func_exit : image.func "exit" = some (Fn.exit.ir place_exit) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.exit.fn, place_exit⟩)
    (i := entries.findIdx (fun e => e.fn.name == "exit")) rfl

private theorem lock_addr :
    place_exit.pc Fn.exit.code 5 + 8 + BitVec.signExtend 64 (place_exit.rel32 Fn.exit.code 0) =
      place_exit.sym "exit_lock.0" :=
  placed_exit.pcrel_eq_sym (r := 0) (rl := ⟨0x15, .pc32, "exit_lock.0", -4⟩)
    rfl (.inl rfl) (by decide)

structure Entry (c : ExitCall) : Prop where
  push : ∀ w ∈ [(c.rsp - 8, 8), (c.rsp - 16, 8)], Readable c.mem w.1 w.2 ∧ Writable image.code c.mem w.1 w.2
  self : Readable c.mem c.fs 8 ∧ memLoad c.mem c.fs 64 = c.self
  tid : Readable c.mem (c.self + 0x30) 4 ∧ c.tid ≠ 0
  unlocked : Readable c.mem (ExitSyms.of place_exit).lock 4 ∧ Writable image.code c.mem (ExitSyms.of place_exit).lock 4 ∧ memLoad c.mem (ExitSyms.of place_exit).lock 32 = 0
  /-- The first locked compare-and-exchange accesses one cache line. -/
  lockInLine : InLine (ExitSyms.of place_exit).lock 4
  readsApart : ApartAll c.mem [c.fs, c.self + 0x30, (ExitSyms.of place_exit).lock] [(c.rsp - 8, 8)]

/-- **Block 0**: RBX pushed, EBX the code, the TID read through FS, the lock taken from 0; the
TID nonzero, on to block 1 with EAX 0. -/
theorem exit_entry {c : ExitCall}
    (h : Entry c) (stack : List (Frame KernelData)) :
    ∃ w, (exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem stack).blockStep image =
        .next (exitAt 1 (Fn.exit.b1 place_exit) w (locked c (ExitSyms.of place_exit)) stack) ∧
      w[0] = ⟨64, 0⟩ ∧ w[3] = ⟨64, c.code.setWidth 64⟩ ∧ w[4] = ⟨64, c.rsp - 8⟩ ∧
      VM.RegistersKeptBut [0, 2, 3, 4, 19] c.args w := by
  have hpush := (h.push (c.rsp - 8, 8) (by simp)).2
  have k1 := KeptApart.store c.mem (c.rsp - 8) (c.args[3].get 64)
  have fsAp := h.readsApart c.fs (by simp) _ (List.mem_singleton_self _)
  have tidAp := h.readsApart (c.self + 0x30) (by simp) _ (List.mem_singleton_self _)
  have lockAp := h.readsApart (place_exit.sym "exit_lock.0") (by simp [ExitSyms.of]) _ (List.mem_singleton_self _)
  have fsRd : Readable (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.args[53].get 64) 8 :=
    k1.readable h.self.1
  have fsLd : memLoad (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.args[53].get 64) 64 = c.self := by
    rw [memLoad_memStore_apart_kernel _ _ h.self.1.1 fsAp]; exact h.self.2
  have tidRd : Readable (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.self + 48) 4 :=
    k1.readable h.tid.1
  have tidLd : memLoad (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (c.self + 48) 32 = c.tid :=
    memLoad_memStore_apart_kernel _ _ h.tid.1.1 (apart_shrink tidAp (by decide))
  have lockWr : Writable image.code (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (place_exit.sym "exit_lock.0") 4 :=
    k1.writable h.unlocked.2.1
  have lockLd : memLoad (memStore c.mem (c.rsp - 8) (c.args[3].get 64)) (place_exit.sym "exit_lock.0") 32 = 0 := by
    rw [memLoad_memStore_apart_kernel _ _ h.unlocked.1.1 (apart_shrink lockAp (by decide))]
    exact h.unlocked.2.2
  have zf : (cmpSpec ((0 : BitVec 64).setWidth 32) c.tid).ZF = false := by
    have ne := h.tid.2
    simp only [cmpSpec, subSpec, beq_eq_false_iff_ne, ne_eq]
    intro e
    exact ne (by bv_omega)
  refine ⟨?w, ?step, ?r0, ?r3, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter func_exit, Fn.exit.b0_eval]
    dsimp only
    rw [lock_addr]
    have inl : InLine (place_exit.sym "exit_lock.0") 4 := h.lockInLine
    simp only [hpush, fsRd, fsLd, tidRd, tidLd, lockWr, lockLd, inl, true_and, beq_self_eq_true,
      ↓reduceIte, zf, Bool.false_eq_true, Thread.transfer_jump_local, Thread.enter_of_func func_exit,
      Fn.exit.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case r0 => rfl
  case r3 =>
    have low : (c.args[7].get 64).setWidth 32 = c.args[7].get 32 :=
      BitVec.setWidth_setWidth_of_le c.args[7].bits (by decide)
    show (⟨64, ((c.args[7].get 64).setWidth 32).setWidth 64⟩ : Value) = _
    rw [low]
  case r4 => rfl
  case keep => program_kept_but



/-- **Block 1**, EAX 0: on to block 7, every register but ZF's slot (19) kept. -/
theorem exit_test {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (h0 : w[0] = ⟨64, 0⟩) :
    ∃ w', (exitAt 1 (Fn.exit.b1 place_exit) w m stack).blockStep image =
      .next (exitAt 7 (Fn.exit.b7 place_exit) w' m stack) ∧ VM.RegistersKeptBut [19] w w' := by
  have z : (BitVec.setWidth 32 (w[0].get 64) == 0) = true := by rw [h0]; decide
  refine ⟨?w, ?step, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter func_exit, Fn.exit.b1_eval]
    simp only [BitVec.and_self, testFlags, Option.getD_some, z, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func func_exit, Fn.exit.ir, Table.reduceGet?,
      Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case keep => program_kept_but

/-- **Block 7**: the return address stored at RSP − 8, the weak hook called under the call frame
(continuation block 8). -/
theorem exit_call7 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable image.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 7 (Fn.exit.b7 place_exit) w m stack).blockStep image =
        .ofOption (Thread.enterFn image "__funcs_on_exit" args
          (memStore m (w[4].get 64 - 8) (place_exit.pc Fn.exit.code 16))
          (.call "exit" 8 (some ⟨64, place_exit.pc Fn.exit.code 16⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧ VM.RegistersKeptBut [4] w args := by
  refine ⟨?args, ?step, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter func_exit, Fn.exit.b7_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case keep => program_kept_but

/-- **Block 8**: the return address stored at RSP − 8, `__libc_exit_fini` called under the call
frame (continuation block 9). -/
theorem exit_call8 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable image.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 8 (Fn.exit.b8 place_exit) w m stack).blockStep image =
        .ofOption (Thread.enterFn image "__libc_exit_fini" args
          (memStore m (w[4].get 64 - 8) (place_exit.pc Fn.exit.code 17))
          (.call "exit" 9 (some ⟨64, place_exit.pc Fn.exit.code 17⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧ VM.RegistersKeptBut [4] w args := by
  refine ⟨?args, ?step, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter func_exit, Fn.exit.b8_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case keep => program_kept_but

/-- **Block 9**: EAX zeroed, the return address stored at RSP − 8, the stdio shutdown hook called under the
call frame (continuation block 10). -/
theorem exit_call9 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable image.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 9 (Fn.exit.b9 place_exit) w m stack).blockStep image =
        .ofOption (Thread.enterFn image "__stdio_exit" args
          (memStore m (w[4].get 64 - 8) (place_exit.pc Fn.exit.code 19))
          (.call "exit" 10 (some ⟨64, place_exit.pc Fn.exit.code 19⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧ VM.RegistersKeptBut [0, 4] w args := by
  refine ⟨?args, ?step, ?r4, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter func_exit, Fn.exit.b9_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case keep => program_kept_but

/-- **Block 10**: EDI the code (EBX's low 32 bits), the return address stored at RSP − 8, `_Exit`
called under the call frame (continuation block 11). -/
theorem exit_call10 {w : CFG.Values Value Reg.count} {m : KernelData} {stack : List (Frame KernelData)}
    (hw : Writable image.code m (w[4].get 64 - 8) 8) :
    ∃ args, (exitAt 10 (Fn.exit.b10 place_exit) w m stack).blockStep image =
        .ofOption (Thread.enterFn image "_Exit" args
          (memStore m (w[4].get 64 - 8) (place_exit.pc Fn.exit.code 21))
          (.call "exit" 11 (some ⟨64, place_exit.pc Fn.exit.code 21⟩) :: stack)) ∧
      args[4] = ⟨64, w[4].get 64 - 8⟩ ∧
      args[7] = ⟨64, ((w[3].get 64).setWidth 32).setWidth 64⟩ ∧ VM.RegistersKeptBut [4, 7] w args := by
  refine ⟨?args, ?step, ?r4, ?r7, ?keep⟩
  case step =>
    rw [Thread.blockStep_enter func_exit, Fn.exit.b10_eval]
    simp only [hw, ↓reduceIte]
    rfl
  case r4 => rfl
  case r7 => rfl
  case keep => program_kept_but


/-- The caller can track additional state, including the stdio and heap
invariants after each hook. RBX and the writable call slot are shared. -/
structure AtHook (c : ExitCall) (I : Regs → KernelData → Prop) (w : Regs) (m : KernelData) : Prop where
  inv : I w m
  status : w[3] = ⟨64, c.code.setWidth 64⟩
  slot : Writable image.code m (w[4].get 64 - 8) 8

private noncomputable abbrev retPC (i : Nat) := place_exit.pc Fn.exit.code i
private noncomputable abbrev pushed (w : Regs) (m : KernelData) (i : Nat) :=
  memStore m (w[4].get 64 - 8) (retPC i)

section Game
variable {K : Knows} (L : Lifting image K) (tid : Tid) {α : Type}
    (obs : KernelState → Decision → List α)

/-- A shutdown hook entered under the real pushed return address. The game
resumes at the continuation with the next stage's invariant. Its observation
accumulator can grow, in particular during the stdio flush. -/
def Hook (c : ExitCall) (I J : Regs → KernelData → Prop) (name : Sym)
    (i cont : Nat) (body : Body KernelData) (clobber : List Nat) (budget : Nat) : Prop :=
  ∀ w m, AtHook c I w m → ∀ args, args[4] = ⟨64, w[4].get 64 - 8⟩ →
    VM.RegistersKeptBut clobber w args → ∀ stack acc, ∃ t,
      Thread.enterFn image name args (pushed w m i)
        (.call "exit" cont (some ⟨64, retPC i⟩) :: stack) = some t ∧
      CallSteps L tid obs ExpiryKeeps (fun _ u => ∃ w' m',
        u = exitAt cont body w' m' stack ∧ AtHook c J w' m') budget acc t

private abbrev FinalReady (w : Regs) (m : KernelData) :=
  let k := pushed w m 21
  k.current = some tid ∧ TaskAlone k tid ∧ ExitReady k tid

/-- On every admitted shutdown-hook reply, reach the exit_group site with the
original status. The three callee contracts are the deployment obligations.
The generated registry supplies the terminal contract for _Exit. -/
theorem exit_game {c : ExitCall} (h : Entry c)
    {I J T : Regs → KernelData → Prop} {n₇ n₈ n₉ : Nat}
    (start : ∀ w, w[3] = ⟨64,c.code.setWidth 64⟩ → w[4] = ⟨64,c.rsp-8⟩ →
      I w (locked c (ExitSyms.of place_exit)))
    (weak : Hook L tid obs c I J "__funcs_on_exit" 16 8 (Fn.exit.b8 place_exit) [4] n₇)
    (fini : Hook L tid obs c J T "__libc_exit_fini" 17 9 (Fn.exit.b9 place_exit) [4] n₈)
    (stdio : Hook L tid obs c T (FinalReady tid) "__stdio_exit" 19 10 (Fn.exit.b10 place_exit) [0,4] n₉)
    (stack : List (Frame KernelData)) (acc : List α) :
    ∃ t, Thread.enterFn image "exit" c.args c.mem stack = some t ∧
      CallSteps L tid obs ExpiryKeeps (fun _ u => ExitThread image tid (fun _ st => st = c.status) u)
        (8 + (2 + (1 + (n₇ + (1 + (n₈ + (2 + (n₉ + (2 +
          callsBudget image "_Exit" (underscoreExitSpec image) 0))))))))) acc t := by
  refine ⟨exitAt 0 (Fn.exit.b0 place_exit) c.args c.mem stack, ?_, ?_⟩
  · rw [Thread.enterFn_of_func func_exit]; rfl
  obtain ⟨v, step, z, s3, s4, _⟩ := exit_entry h stack
  apply CallSteps.steps (StepsN.of_blockStep func_exit step)
  obtain ⟨w, test, kept⟩ := exit_test (m := locked c (ExitSyms.of place_exit)) (stack := stack) z
  apply CallSteps.steps (StepsN.of_blockStep func_exit test)
  have r3 := (kept.get 3 (by decide) (by decide)).trans s3
  have r4 := (kept.get 4 (by decide) (by decide)).trans s4
  have slot : w[4].get 64 - 8 = c.rsp - 16 := by rw [r4, Value.get_mk64]; bv_omega
  have hw : AtHook c I w _ :=
    ⟨start w r3 r4, r3, slot ▸ (ExitProof.locked_kept c _).writable (h.push (c.rsp - 16, 8) (by simp)).2⟩
  obtain ⟨args, call, rsp, keep⟩ := exit_call7 (stack := stack) hw.slot
  obtain ⟨t, enter, run⟩ := weak w _ hw args rsp keep stack acc
  rw [enter] at call
  apply CallSteps.steps (StepsN.of_blockStep func_exit call)
  apply run.bind
  rintro acc _ ⟨w,m,rfl,hw⟩
  obtain ⟨args, call, rsp, keep⟩ := exit_call8 (stack := stack) hw.slot
  obtain ⟨t, enter, run⟩ := fini w m hw args rsp keep stack acc
  rw [enter] at call
  apply CallSteps.steps (StepsN.of_blockStep func_exit call)
  apply run.bind
  rintro acc _ ⟨w,m,rfl,hw⟩
  obtain ⟨args, call, rsp, keep⟩ := exit_call9 (stack := stack) hw.slot
  obtain ⟨t, enter, run⟩ := stdio w m hw args rsp keep stack acc
  rw [enter] at call
  apply CallSteps.steps (StepsN.of_blockStep func_exit call)
  apply run.bind
  rintro acc _ ⟨w,m,rfl,hw⟩
  obtain ⟨args, call, _, arg7, _⟩ := exit_call10 (stack := stack) hw.slot
  let k := pushed w m 21
  obtain ⟨cur, alone, ready⟩ := hw.inv
  have status := ExitProof.status_eq arg7 hw.status
  have ex := _Exit_underscoreExit_satisfies.budget 0
  obtain ⟨t, enter, run⟩ := ex (args,k) args k (Nat.le_refl 0)
    ⟨rfl,rfl,tid,cur,ready⟩ (.call "exit" 11 (some ⟨64, retPC 21⟩) :: stack)
  rw [enter] at call
  apply CallSteps.steps (StepsN.of_blockStep func_exit call)
  obtain ⟨Inv, progress, _, init⟩ := run K L tid cur alone α obs acc
  apply (progress.callSteps _ _ _ init).imp
  rintro acc' u (⟨_,_,_,_,_,_,_,absurd,_⟩ | ⟨_,_,⟨_,_,site⟩,_⟩)
  · exact False.elim absurd
  · exact site.imp fun _ st h => h.1.trans status

end Game
end ProvableZdr.Llama2c.Exit
