import ProvableZdr.Llama2c.Musl.Fmt.Print.PopDispatch
import ProvableZdr.Llama2c.Img.Evals253
import ProvableZdr.Llama2c.Img.Evals255

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

private theorem offsets (i : Fin 6) :
    (BitVec.ofNat 32 (8*i.val)).toNat < 47 ∧
    (BitVec.ofNat 32 (8*i.val)).setWidth 64 = BitVec.ofNat 64 (8*i.val) ∧
    BitVec.ofNat 32 (8*i.val) + 8#32 = BitVec.ofNat 32 (8*(i.val+1)) := by
  exact (by decide +kernel : ∀ j : Fin 6, (BitVec.ofNat 32 (8*j.val)).toNat < 47 ∧
    (BitVec.ofNat 32 (8*j.val)).setWidth 64 = BitVec.ofNat 64 (8*j.val) ∧
    BitVec.ofNat 32 (8*j.val) + 8#32 = BitVec.ofNat 32 (8*(j.val+1))) i

private abbrev popResult (c : PopCall) (o : CFG.Output Value KernelData Reg.count) :=
  popSpec.post c o ∧ o.values[22] = c.args[22] ∧ PopRegs c.args o.values

private theorem tailRun (c : Call) (k : ArgKind) (i : Fin 6) (base : BitVec 64) (v : Regs)
    (ret : c.Returnable) (a : RegisterArg c.mem (word c.args 2) k)
    (off : a.index = i) (ba : a.saveArea = base)
    (aw : Writable code c.mem (word c.args 2) 4) (dw : Writable code c.mem (word c.args 7) 8)
    (sa : Apart c.mem (base + BitVec.ofNat 64 (8*i.val)) k.width (word c.args 2) 4)
    (rd : Apart c.mem c.rsp 8 (word c.args 7) 8) (ra : Apart c.mem c.rsp 8 (word c.args 2) 4)
    (keep : Keep c.args v) (live : PopRegs c.args v) (df : v[22] = c.args[22]) (ax : word v 0 = word c.args 2)
    (di : word v 7 = word c.args 7) :
    Runs 16 (popBlock (popTarget k) (popBody k) v c.mem) (popResult ⟨c,k,i,base⟩) := by
  let ap := word c.args 2
  let dst := word c.args 7
  let slot := base + BitVec.ofNat 64 (8*i.val)
  let next := BitVec.ofNat 32 (8*(i.val+1))
  let m₁ := memStore c.mem ap next
  let value := k.load c.mem slot
  let m₂ := memStore m₁ dst value
  have gp : memLoad c.mem ap 32 = BitVec.ofNat 32 (8*i.val) := off ▸ a.gp
  change Writable code c.mem ap 4 at aw
  have narrow : (BitVec.ofNat 64 (8*i.val)).setWidth 32 = BitVec.ofNat 32 (8*i.val) :=
    (by decide +kernel : ∀ j : Fin 6, (BitVec.ofNat 64 (8*j.val)).setWidth 32 = BitVec.ofNat 32 (8*j.val)) i
  have addr : memLoad c.mem (ap + 16#64) 64 = base := a.base.trans ba
  have ar : Readable c.mem ap 4 := a.apRead.sub (Nat.le_refl _) (by dsimp only [ap]; omega)
  have baseOff := toNat_add_ofNat a.apRead.1 (by decide : 16 < 24)
  have br : Readable c.mem (ap + 16#64) 8 := a.apRead.sub (by rw [baseOff]; omega) (by rw [baseOff]; omega)
  have sr : Readable c.mem slot k.width := by simpa only [off, ba, slot] using a.slot
  have sr' : Readable m₁ slot k.width := (KeptBytes.store c.mem ap next).readable sr
  have dw' : Writable code m₁ dst 8 := (KeptBytes.store c.mem ap next).writable dw
  have slotVal : k.load m₁ slot = value := by
    cases k with
    | pointer => exact load_store_apart' next sr sa
    | int => exact congrArg (BitVec.signExtend 64) (load_store_apart' next sr sa)
  have retRd : Readable m₂ c.rsp 8 := (KeptBytes.store m₁ dst value).readable ((KeptBytes.store c.mem ap next).readable ret.1)
  have oldRet : memLoad m₂ c.rsp 64 = c.ret :=
    (load_store_apart' (k := m₁) value ((KeptBytes.store c.mem ap next).readable ret.1)
      (Apart.of_space' (space_memStore ..) rd)).trans (load_store_apart' next ret.1 ra)
  have retLow := ret.2
  have sp : v[4].get 64 = c.rsp := congrArg (Value.get 64) keep.2.1
  have gpLow := (offsets i).1
  have wide := (offsets i).2.1
  have inc : BitVec.ofNat 32 (8*i.val) + 8#32 = next := (offsets i).2.2
  have locate : BitVec.ofNat 64 (8*i.val) + base = slot := BitVec.add_comm _ _
  change v[0].get 64 = ap at ax
  change v[7].get 64 = dst at di
  obtain ⟨k3,k4,k5,k12,k13,k14,k15,ctl⟩ := keep
  cases k <;> (
    dsimp only [popTarget, popBody, ArgKind.width] at sr' ⊢
    dsimp only [ArgKind.load] at slotVal
    apply Scan.Runs.mono
    apply Scan.Runs.stepK lookupPop 4
    case hN => decide
    case h =>
      rw [Thread.blockStep_enter lookupPop]
      first | rw [Fn.pop_arg.b26_eval] | rw [Fn.pop_arg.b2_eval]
      scan_simp [ax, ar, gp, gpLow, wide, BitVec.setWidth_setWidth_of_le, Thread.enter_of_func lookupPop, Fn.pop_arg.ir]
      rfl
    apply Scan.Runs.stepK lookupPop 6
    case hN => decide
    case h =>
      rw [Thread.blockStep_enter lookupPop]
      first | rw [Fn.pop_arg.b27_eval] | rw [Fn.pop_arg.b3_eval]
      scan_simp [ax, ar, aw, br, addr, narrow, wide, inc, locate, BitVec.setWidth_setWidth_of_le, Thread.enter_of_func lookupPop, Fn.pop_arg.ir]
      rfl
    apply Scan.Runs.doneK lookupPop 6
    case hN => decide
    case h =>
      rw [Thread.blockStep_enter lookupPop]
      first | rw [Fn.pop_arg.b28_eval] | rw [Fn.pop_arg.b4_eval]
      scan_simp [di, sp, sr', slotVal, dw', retRd, oldRet, retLow, m₁, m₂]
      rfl
    exact ⟨⟨⟨rfl, rfl, congrArg (Value.get 64) k3, congrArg (Value.get 64) k5,
      congrArg (Value.get 64) k12, congrArg (Value.get 64) k13, congrArg (Value.get 64) k14,
      congrArg (Value.get 64) k15, ctl⟩, rfl⟩, df, ⟨live.r8, live.r9, live.r10, live.r11⟩⟩
    decide)

def popDFSpec : FnSpec KernelData := { popSpec with post := popResult }

theorem popDFWithin : SatisfiesWithin image "pop_arg" popDFSpec (fun _ => 26) := by
  rintro ⟨c,k,i,base⟩ _ _ ⟨⟨rfl,rfl⟩,ret,tag,read,entry,⟨a,off,ba⟩,aw,dw,sa,_,rd,ra⟩
  obtain ⟨v,steps,keep,live,df,ax,di⟩ := popDispatch c k tag read entry
  obtain ⟨o,run,result⟩ := tailRun c k i base v ret a off ba aw dw sa rd ra keep live df ax di
  refine ⟨_,o,?_,steps.exec run,result⟩
  rw [Thread.enterFn_of_func lookupPop]; rfl

theorem popWithin : SatisfiesWithin image "pop_arg" popSpec (fun _ => 26) := by
  intro c v m h
  obtain ⟨t,o,ent,run,p,_⟩ := popDFWithin c v m h
  exact ⟨t,o,ent,run,p⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
