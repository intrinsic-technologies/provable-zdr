import ProvableZdr.Llama2c.Img.Evals250
import ProvableZdr.Llama2c.Musl.Stdio.FflushEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Putchar
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem lookup : image.func "putchar"=some (Fn.putchar.ir place_putchar) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.putchar.fn,place_putchar⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="putchar")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"putchar",i,0,⟨v,body place_putchar,m⟩,s⟩

abbrev byte (c : Call) := (word c.args 7).setWidth 8
abbrev value (c : Call) : Ptr := (byte c).setWidth 64
abbrev pos (c : Call) := field c.mem stdout 40 64
abbrev last (c : Call) := field c.mem stdout 32 64
abbrev line (c : Call) := (byte c).setWidth 32=field c.mem stdout 144 32

structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp
  arg : word v 7=word c.args 7
  saved : CalleeSavedKept c.args v

theorem enter {c} (file : FileAccess c.mem stdout) (rep : FileRep c.mem stdout .stdout) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "putchar" c.args c.mem s=some t ∧
      StepsLe image 3 t (block 4 Fn.putchar.b4 w c.mem s) ∧ Live c w := by
  have start : Thread.enterFn image "putchar" c.args c.mem s=some (block 0 Fn.putchar.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have address : place_putchar.pc Fn.putchar.code 0+6+(place_putchar.rel32 Fn.putchar.code 0).signExtend 64=stdout+140 := by decide +kernel
  have rd := file.readAt 140 4 (by decide) (by decide)
  change Readable c.mem (stdout+140) 4 at rd
  have lock : memLoad c.mem (stdout+140) 32= -1 := rep.lock
  have step : ∃ w, (block 0 Fn.putchar.b0 c.args c.mem s).blockStep image=.next (block 4 Fn.putchar.b4 w c.mem s) ∧ Live c w := by
    rw [Thread.blockStep_enter lookup,Fn.putchar.b0_eval,address,ite_eq_left rd,lock]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.putchar.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,CalleeSavedKept.refl _⟩⟩
  obtain ⟨w,go,live⟩ := step
  exact ⟨_,w,start,StepsLe.blockAt lookup go (by decide),live⟩

theorem lineTest {c v} (r : Live c v) (file : FileAccess c.mem stdout) (s : List (Frame KernelData)) :
    ∃ w, (block 4 Fn.putchar.b4 v c.mem s).blockStep image=.next
      (if line c then block 7 Fn.putchar.b7 w c.mem s else block 5 Fn.putchar.b5 w c.mem s) ∧ Live c w ∧ word w 0=value c := by
  have addr : place_putchar.pc Fn.putchar.code 10+6+(place_putchar.rel32 Fn.putchar.code 2).signExtend 64=stdout+144 := by decide +kernel
  have rd := file.readAt 144 4 (by decide) (by decide)
  change Readable c.mem (stdout+144) 4 at rd
  have arg : Value.get 64 v[7]=word c.args 7 := r.arg
  rw [Thread.blockStep_enter lookup,Fn.putchar.b4_eval,addr,ite_eq_left rd,arg]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if line c then _ else _)=
    .next (if line c then block 7 Fn.putchar.b7 w c.mem s else block 5 Fn.putchar.b5 w c.mem s) ∧ _
  by_cases flush : line c
  all_goals
    first | simp only [ite_eq_left flush] | simp only [ite_eq_right flush]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.putchar.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.arg,r.saved⟩,rfl⟩

theorem spaceTest {c v} (r : Live c v) (file : FileAccess c.mem stdout) (s : List (Frame KernelData)) :
    ∃ w, (block 5 Fn.putchar.b5 v c.mem s).blockStep image=.next
      (if pos c=last c then block 7 Fn.putchar.b7 w c.mem s else block 6 Fn.putchar.b6 w c.mem s) ∧
      Live c w ∧ word w 0=word v 0 ∧ word w 2=pos c := by
  have a : place_putchar.pc Fn.putchar.code 12+7+(place_putchar.rel32 Fn.putchar.code 3).signExtend 64=stdout+40 := by decide +kernel
  have b : place_putchar.pc Fn.putchar.code 13+7+(place_putchar.rel32 Fn.putchar.code 4).signExtend 64=stdout+32 := by decide +kernel
  have wr := file.readAt 40 8 (by decide) (by decide)
  have end_ := file.readAt 32 8 (by decide) (by decide)
  change Readable c.mem (stdout+40) 8 at wr
  change Readable c.mem (stdout+32) 8 at end_
  rw [Thread.blockStep_enter lookup,Fn.putchar.b5_eval,a,b,ite_eq_left wr,ite_eq_left end_]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if pos c=last c then _ else _)=
    .next (if pos c=last c then block 7 Fn.putchar.b7 w c.mem s else block 6 Fn.putchar.b6 w c.mem s) ∧ _
  by_cases full : pos c=last c
  all_goals
    first | simp only [ite_eq_left full] | simp only [ite_eq_right full]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.putchar.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.arg,r.saved⟩,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.Putchar
