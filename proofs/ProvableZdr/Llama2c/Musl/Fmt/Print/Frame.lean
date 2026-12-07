import ProvableZdr.Llama2c.Musl.Fmt.Print.Literal
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File
import ProvableZdr.Llama2c.Img.Evals329

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

/-- Frame base is incoming RSP minus 328. Offsets 280 through 320
contain the six pushes. Offset 328 is the caller's return slot. -/
structure CoreFrame (c : Call) (B : BitVec 64) (m : KernelData) : Prop where
  region : Region c.mem B 336
  sp : c.rsp = B + 328#64
  kept : KeptBytes c.mem m [(B, 328)]
  ret : memLoad m (B + 328#64) 64 = c.ret
  rbx : memLoad m (B + 280#64) 64 = word c.args 3
  r12 : memLoad m (B + 288#64) 64 = word c.args 12
  r13 : memLoad m (B + 296#64) 64 = word c.args 13
  r14 : memLoad m (B + 304#64) 64 = word c.args 14
  r15 : memLoad m (B + 312#64) 64 = word c.args 15
  rbp : memLoad m (B + 320#64) 64 = word c.args 5
  file : memLoad m (B + 144#64) 64 = word c.args 7
  positional : memLoad m (B + 152#64) 32 = 0

/-- The ordinary directive path only spills 32-bit temporaries here. -/
theorem CoreFrame.store32 {c B m} (f : CoreFrame c B m) (off : BitVec 64)
    (local_ : off.toNat + 4 ≤ 144) (val : BitVec 32) : CoreFrame c B (memStore m (B + off) val) := by
  have fr := f.region
  have hs := f.kept.space
  have scratch : Region c.mem B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  have store := Region.keptStore scratch f.kept (by simp) val
    (a := off) (by change off.toNat + 4 ≤ 328 ∧ 0 < 4; omega)
  have skip (a : BitVec 64) (r : Nat) (bounds : 144 ≤ a.toNat ∧ a.toNat + r / 8 ≤ 336 ∧ 0 < r / 8) :
      memLoad (memStore m (B + off) val) (B + a) r = memLoad m (B + a) r :=
    fr.skipL val hs (by change _ ∧ off.toNat + 4 ≤ 336 ∧ _ ∧ 0 < 4 ∧ (_ ∨ off.toNat + 4 ≤ a.toNat); omega)
  exact ⟨fr, f.sp, store, (skip 328 64 (by decide)).trans f.ret, (skip 280 64 (by decide)).trans f.rbx,
    (skip 288 64 (by decide)).trans f.r12, (skip 296 64 (by decide)).trans f.r13,
    (skip 304 64 (by decide)).trans f.r14, (skip 312 64 (by decide)).trans f.r15,
    (skip 320 64 (by decide)).trans f.rbp, (skip 144 64 (by decide)).trans f.file,
    (skip 152 32 (by decide)).trans f.positional⟩

theorem coreEntryWithArgs (c : Call) (B : BitVec 64) (fr : Region c.mem B 336) (sp : c.rsp = B + 328#64) :
    ∃ w m, StepsLe image 24 (block 0 Fn.printf_core.b0 c.args c.mem) (block 14 Fn.printf_core.b14 w m) ∧
      CoreFrame c B m ∧ word w 5 = B + 320#64 ∧ word w 14 = word c.args 6 ∧
      w[8].get 64 = 0 ∧ w[15].get 64 = 0 ∧ w[22] = c.args[22] ∧ savedControls w = savedControls c.args ∧
      word w 4 = B ∧ memLoad m (B+120#64) 64 = word c.args 2 := by
  have g4 : Value.get 64 c.args[4] = B + 328#64 := sp
  refine ⟨?_, ?_, ?path, ?post⟩
  case path =>
    refine (StepsLe.blockAt lookupCore (u := block 1 Fn.printf_core.b1 ?midRegs ?midMem) ?first (by decide : max 1 (Fn.printf_core.counts 0).length ≤ 12)).trans
      (StepsLe.blockAt lookupCore ?second (by decide : max 1 (Fn.printf_core.counts 1).length ≤ 12))
    case first =>
      rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b0_eval]
      scan_simp [g4, fr.wrL, Thread.enter_of_func lookupCore, Fn.printf_core.ir]
      rfl
    case second =>
      rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b1_eval]
      scan_simp [fr.wrL, Thread.enter_of_func lookupCore, Fn.printf_core.ir]
      rfl
  case post =>
    have scratch : Region c.mem B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
    have tag : memLoad c.mem (B + 328#64) 64 = c.ret := by unfold Call.ret; rw [sp]
    refine ⟨⟨fr, sp, ?store, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    case store => kept_chain scratch
    all_goals scan_simp [fr.skipL, fr.hitL, word] <;> assumption

theorem coreEntry (c : Call) (B : BitVec 64) (fr : Region c.mem B 336) (sp : c.rsp = B + 328#64) :
    ∃ w m, StepsLe image 24 (block 0 Fn.printf_core.b0 c.args c.mem) (block 14 Fn.printf_core.b14 w m) ∧
      CoreFrame c B m ∧ word w 5 = B + 320#64 ∧ word w 14 = word c.args 6 ∧
      w[8].get 64 = 0 ∧ w[15].get 64 = 0 ∧ w[22] = c.args[22] ∧ savedControls w = savedControls c.args := by
  obtain ⟨w,m,path,f,bp,ptr,count,prev,df,ctl,_,_⟩ := coreEntryWithArgs c B fr sp
  exact ⟨w,m,path,f,bp,ptr,count,prev,df,ctl⟩

/-- The common epilogue reloads the six saved registers and returns the
zero-extended value of R8D, keeping all frame writes local to the core. -/
theorem coreReturn {c B m v} (f : CoreFrame c B m) (ret : c.Returnable)
    (bp : word v 5 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args) :
    Runs 12 (block 567 Fn.printf_core.b567 v m) (fun o => c.Returns o ∧ o.store = m ∧
      word o.values 0 = ((word v 8).setWidth 32).setWidth 64 ∧ o.values[22] = c.args[22]) := by
  have fr := f.region
  have hs := f.kept.space
  have low := ret.2
  unfold word at bp
  apply Scan.Runs.doneK lookupCore 12
  · rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b567_eval]
    scan_simp [bp, fr.rdL, f.ret, low]
    rfl
  · refine ⟨⟨rfl, ?_, ?_⟩, rfl, rfl, df⟩
    · change B + 336#64 = c.rsp + 8
      rw [f.sp]; bv_omega
    · exact ⟨f.rbx, f.rbp, f.r12, f.r13, f.r14, f.r15, ctl⟩
  all_goals decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
