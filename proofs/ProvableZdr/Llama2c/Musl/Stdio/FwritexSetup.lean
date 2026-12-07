import ProvableZdr.Llama2c.Musl.Stdio.FwritexMode
import ProvableZdr.Llama2c.Musl.Stdio.FwritexReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev setup (c : Call) := if limit c=0 then modeMem c (pushed c) else pushed c
abbrev setupWrites (c : Call) := ranges c (spills c) ++ (if limit c=0 then modeWrites c else [])

theorem setupFrame (c : Call) : KeptBytes c.mem (setup c) (setupWrites c) := by
  by_cases fresh : limit c=0
  · simp only [setup,setupWrites,fresh,↓reduceIte]; exact (pushFrame c).trans (modeFrame c _)
  · simp only [setup,setupWrites,fresh,↓reduceIte,List.append_nil]; exact pushFrame c

theorem Entry.exitSetup {c} (e : Entry c) (ret : c.Returnable) : ExitFrame c (setup c) := by
  have base := ExitFrame.pushed e ret
  unfold setup; split
  · apply base.kept (modeFrame c _)
    intro i hi w hw
    apply Apart.of_space' (pushFrame c).space
    simp only [modeWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact e.room.apart i 6 (by intro eq; subst i; contradiction)
    · exact e.file.apartFrame (e.apart i) 136 4 (by decide) (by decide)
    · simpa using e.file.apartFrame (e.apart i) 0 4 (by decide) (by decide)
    · exact e.file.apartFrame (e.apart i) 8 16 (by decide) (by decide)
    · exact e.file.apartFrame (e.apart i) 56 8 (by decide) (by decide)
    · exact e.file.apartFrame (e.apart i) 32 16 (by decide) (by decide)
  · exact base

theorem outputAllowed {m p kind} (rep : FileRep m p kind) (which : kind=.stdout ∨ kind=.stderr) :
    Towrite.denied (memLoad m p 32)=false := by
  have f : memLoad m p 32 &&& ~~~48=5 := by rcases which with rfl|rfl <;> simpa [field,FileKind.baseFlags] using rep.flags
  have bit := congrArg (fun x : BitVec 32 => x.getLsbD 3) f
  rw [BitVec.getLsbD_and] at bit
  change ((memLoad m p 32).getLsbD 3 && true)=false at bit
  simp only [Bool.and_true] at bit
  unfold Towrite.denied
  change ((memLoad m p 32).setWidth 8 &&& BitVec.twoPow 8 3 != 0)=false
  rw [BitVec.and_twoPow]; simp only [BitVec.getLsbD_setWidth,bit]; rfl

/-- At a writable FILE's capacity test, both initially un-oriented and
already-oriented entries have the real current wend in RAX. -/
theorem setupEntry {c} (e : Entry c) (allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "__fwritex" c.args c.mem s=some t ∧
      StepsLe image 38 t (block 1 Fn.__fwritex.b1 v (setup c) s) ∧ Registers c v ∧ word v 0=field (setup c) (fp c) 32 64 := by
  obtain ⟨t,v,start,first,r,end_,arg⟩ := enter c e s
  by_cases fresh : limit c=0
  · rw [ite_eq_left fresh] at first
    obtain ⟨w,mode,wr,value⟩ := towrite e.modeRoom r (arg fresh) s
    have flags : memLoad (pushed c) (fp c) 32=memLoad c.mem (fp c) 32 := by simpa [field] using pushedField e 0 32 (by decide) (by decide)
    rw [flags,allowed] at value
    have pass : ∃ x, (block 8 Fn.__fwritex.b8 w (modeMem c (pushed c)) s).blockStep image =
        .next (block 9 Fn.__fwritex.b9 x (modeMem c (pushed c)) s) ∧ Registers c x := by
      have zero : Value.get 64 w[0]=0 := value
      rw [Thread.blockStep_enter lookup,Fn.__fwritex.b8_eval,zero]
      change ∃ x, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨wr.sp,wr.file,wr.source,wr.len,wr.df,wr.high,wr.ctrl⟩⟩
    obtain ⟨x,test,xr⟩ := pass
    have eq : setup c=modeMem c (pushed c) := ite_eq_left fresh
    have rd := (setupFrame c).readable (e.file.readAt 32 8 (by decide) (by decide))
    rw [eq] at rd
    have read : ∃ y, (block 9 Fn.__fwritex.b9 x (modeMem c (pushed c)) s).blockStep image =
        .next (block 1 Fn.__fwritex.b1 y (setup c) s) ∧ Registers c y ∧ word y 0=field (setup c) (fp c) 32 64 := by
      have file : Value.get 64 x[12]=fp c := xr.file
      rw [Thread.blockStep_enter lookup,Fn.__fwritex.b9_eval,file,eq]
      change Readable _ (fp c+32) 8 at rd
      rw [ite_eq_left rd]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨xr.sp,xr.file,xr.source,xr.len,xr.df,xr.high,xr.ctrl⟩,rfl⟩
    obtain ⟨y,read,yr,rax⟩ := read
    exact ⟨t,y,start,(((first.trans mode).trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 8).length≤2))).trans
      (StepsLe.blockAt lookup read (by decide : max 1 (Fn.__fwritex.counts 9).length≤2))).mono (by decide),yr,rax⟩
  · rw [ite_eq_right fresh] at first
    rw [setup,ite_eq_right fresh]
    exact ⟨t,v,start,first.mono (by decide),r,(end_ fresh).trans (pushedField e 32 64 (by decide) (by decide)).symm⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
