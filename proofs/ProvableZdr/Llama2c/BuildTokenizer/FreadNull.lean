import ProvableZdr.Llama2c.Musl.Stdio.FreadLayout
import ProvableZdr.Llama2c.Musl.Stdio.ReadRequest

namespace ProvableZdr.Llama2c.BuildTokenizer.FreadNull
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords Musl.Stdio Musl.Stdio.Fread

/-- The stores up to the nested memcpy entry. The destination of fread is
    absent from this footprint, even when the requested prefix is nonempty. -/
def copyWrites (c : Call) : List Range :=
  regions c initialRegions ++ [(lengthSlot c,8),(callSlot c,8)]

theorem copyFrame (c : Call) : KeptBytes c.mem (copyMem c (marked c)) (copyWrites c) :=
  (initialFrame c).trans ((KeptBytes.store (marked c) (lengthSlot c) (takeCount c)).trans
    (KeptBytes.store (savedCount c (marked c)) (callSlot c) copyPC))

set_option maxRecDepth 10000 in
/-- In the nonempty arm RSI comes from the full-width FILE.rpos load in block 2. -/
private theorem sourceWidth {c : Call} {v w s} (e : Entry c) (regs : Registers c v)
    (step : (block 2 Fn.fread.b2 v (prepared c) s).blockStep image=.next (block 3 Fn.fread.b3 w (marked c) s)) :
    w[6].width=64 := by
  have p : Value.get 64 v[5]=fp c := regs.file
  rw [Thread.blockStep_enter lookup,Fn.fread.b2_eval] at step
  dsimp only at step
  rw [p,image_code] at step
  have fr:=prepFrame c
  erw [ite_eq_left (fr.readable (e.file.readAt 136 4 (by decide) (by decide))),
    ite_eq_left (fr.readable (e.file.readAt 8 8 (by decide) (by decide))),
    ite_eq_left (fr.readable (e.file.readAt 16 8 (by decide) (by decide))),
    ite_eq_left (fr.writable (e.file.writeAt 136 4 (by decide) (by decide)))] at step
  split at step <;> simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fread.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] at step
  all_goals
    have width := congrArg (fun result : Thread.Outcome KernelData => match result with
      | .next t => (t.label,t.cursor.scope[6]?.map Value.width)
      | _ => (0,none)) step
    first | exact Option.some.inj (congrArg Prod.snd width).symm
          | exact ((show (10:Nat)≠3 by decide) (congrArg Prod.fst width)).elim

/-- A nonempty FILE window and a positive one-item request reach a real memcpy
    with the null destination and the clipped, positive byte count. Its source
    is the FILE's original rpos. The caller's frames stay below fread's guard. -/
theorem buffered {c : Call} (e : Entry c) (null : dst c = 0) (buffered : first c ≠ last c)
    (s : List (Frame KernelData)) :
    ∃ t u args, Thread.enterFn image "fread" c.args c.mem s = some t ∧
      Thread.enterFn image "memcpy" args (copyMem c (marked c)) (.call "fread" 4 (some ⟨64,copyPC⟩)::s) = some u ∧
      StepsLe image 38 t u ∧ word args 7 = 0 ∧ word args 6 = first c ∧
      word args 2 = takeCount c ∧ 0 < (word args 2).toNat ∧ args[22] = c.args[22] ∧ args[6].width=64 ∧ args[7].width=64 := by
  obtain ⟨t,v,entry,front,regs⟩ := enter c e s
  obtain ⟨w,branch,h⟩ := inspect e regs s
  rw [ite_eq_right buffered] at branch
  have markedFrame := initialFrame c
  have saveLen := KeptBytes.store (marked c) (lengthSlot c) (takeCount c)
  have sp1 : Value.get 64 w[4]+8 = lengthSlot c := by
    change word w 4+8=_; rw [h.sp]; unfold lengthSlot slot; dsimp; bv_omega
  have sp2 : Value.get 64 w[4]-8 = callSlot c := by
    change word w 4-8=_; rw [h.sp]; unfold callSlot slot; dsimp; bv_omega
  have available : Value.get 64 w[2]-Value.get 64 w[6] = last c-first c := by
    change word w 2-word w 6=_; rw [h.stop,h.start]
  have total : Value.get 64 w[15] = size c := h.total
  have call_ : ∃ a, (block 3 Fn.fread.b3 w (marked c) s).blockStep image =
        .ofOption (Thread.enterFn image "memcpy" a (copyMem c (marked c)) (.call "fread" 4 (some ⟨64,copyPC⟩)::s)) ∧
      word a 7=0 ∧ word a 6=first c ∧ word a 2=takeCount c ∧ a[22]=c.args[22] ∧ a[6].width=64 ∧ a[7].width=64 := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b3_eval]
    dsimp only
    rw [available,total,sp1,sp2,image_code,ite_eq_left (markedFrame.writable (e.room.write 8 (by decide)))]
    erw [ite_eq_left (saveLen.writable (markedFrame.writable (e.room.write 10 (by decide)))),Thread.transfer_call_fn]
    exact ⟨_,rfl,h.dest.trans null,h.start,rfl,h.df,sourceWidth (w:=w) e regs branch,rfl⟩
  obtain ⟨a,step,dest,src,count,df,wrsi,wrdi⟩ := call_
  rw [Thread.enterFn_of_func func_memcpy] at step
  let u : Thread KernelData := ⟨"memcpy",0,0,⟨a,Fn.memcpy.b0 place_memcpy,copyMem c (marked c)⟩,
    .call "fread" 4 (some ⟨64,copyPC⟩)::s⟩
  change (block 3 Fn.fread.b3 w (marked c) s).blockStep image = .next u at step
  have path := (front.trans (StepsLe.blockAt lookup branch (by decide : max 1 (Fn.fread.counts 2).length ≤ 9))).trans
    (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fread.counts 3).length ≤ 6))
  refine ⟨t,u,a,entry,by rw [Thread.enterFn_of_func func_memcpy]; rfl,path,dest,src,count,?_,df,wrsi,wrdi⟩
  rw [count,takeCount,clipped_length]
  apply Nat.lt_min.mpr
  constructor
  · have nz : last c-first c ≠ 0 := by intro eq; apply buffered; bv_omega
    exact Nat.pos_of_ne_zero (fun eq => nz (BitVec.eq_of_toNat_eq eq))
  · exact Nat.pos_of_ne_zero (fun eq => e.positive (BitVec.eq_of_toNat_eq eq))

/-- With no buffered bytes and one byte still requested, the syscall writes
    into musl's 1024-byte FILE buffer. The caller's null pointer remains in
    the callback registers for the later userspace store. -/
theorem scalarRequest {c : Call} {buf fd} (e : ReadRequest.Input c buf fd)
    (one : word c.args 2 = 1) (null : word c.args 6 = 0) (s : List (Frame KernelData)) :
    ∃ t u regs, Thread.enterFn image "__stdio_read" c.args c.mem s = some t ∧
      StepsLe image 22 t (ReadRequest.atSite true u (ReadRequest.prepared c buf) s) ∧
      (callArguments regs).arg2 = buf ∧ (callArguments regs).arg3 = 1024 ∧
      callNumber regs = 0 ∧ word regs 12 = 0 ∧ (ReadRequest.atSite true u (ReadRequest.prepared c buf) s).blockStep image =
        .kernel regs (ReadRequest.prepared c buf) (.block "__stdio_read" 9 10 s) := by
  obtain ⟨t,u,regs,start,run,sys,req⟩ := ReadRequest.requestAt c buf fd s e
  simp only [one,decide_true,ite_true] at run sys
  exact ⟨t,u,regs,start,run,by simpa only [ite_eq_left one] using req.base,by simpa only [ite_eq_left one] using req.length,
    by simpa only [ite_eq_left one] using req.nr,req.destination.trans null,sys⟩

end ProvableZdr.Llama2c.BuildTokenizer.FreadNull
