import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenPost

/-! Blocks 2–6 of `build_tokenizer`, from the scores malloc's return
(`TablesBack`) to the public fopen entry: the scores pointer, `sorted = 0`
and the 256 byte pieces are stored into the object, then the CALL. A
timer-aware span over the 69 instructions. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img
open Composition.CallLegs.LocalExpiry Build.BytePieces

set_option maxRecDepth 16000

set_option maxHeartbeats 4000000 in
/-- Blocks 2–6 keep the file pages: register moves, vector loads, the
    object's vector and pointer stores, and the CALL's push. -/
theorem openBodies : BodyKeeps (Fn.build_tokenizer.b2 place_build_tokenizer) ∧ BodyKeeps (Fn.build_tokenizer.b3 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b4 place_build_tokenizer) ∧ BodyKeeps (Fn.build_tokenizer.b5 place_build_tokenizer) ∧
    BodyKeeps (Fn.build_tokenizer.b6 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b2,Fn.build_tokenizer.b3,Fn.build_tokenizer.b4,Fn.build_tokenizer.b5,Fn.build_tokenizer.b6,
    BodyKeeps,and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [movR64R64Effect_components,movR32Imm32Effect_components,leaR64Effect_components,movR32R32Effect_components]; rfl))] at ev; cases ev; exact h)
    | (rw [exec_alignedLoad_kernel (by intro t; first | rfl | (simp only [movdqaXmmM128Effect_components]; rfl))] at ev; split at ev <;> cases ev; exact h)
    | (rw [exec_load_kernel (by intro t; first | rfl | (simp only [movR64M64Effect_components]; rfl))] at ev; split at ev <;> cases ev; exact h)
    | (erw [exec_store_kernel (by intro t; simp only [movupsM128XmmEffect_components]; rfl)] at ev
       split at ev <;> cases ev
       simp only [movupsM128XmmEffect,applyWrites_storeEffect_external_on,Op.state_external_kernel] at *
       exact h.store (by assumption))
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))
    | (erw [exec_store_kernel (by intro t; simp only [movM64R64Effect_components,movM64Imm32Effect_components]; rfl)] at ev
       simp only [movM64R64Effect,movM64Imm32Effect,applyWrites_storeEffect_external_on,Op.state_external_kernel] at ev
       split at ev <;> cases ev
       apply h.store
       assumption)

/-- Writes to writable ranges keep the file pages. -/
theorem filesKept {start m m' : KernelData} {W : List Range} (h : Files start m) (fr : KeptBytes m m' W)
    (wr : ∀ r ∈ W, Writable Img.code m r.1 r.2) : Files start m' := by
  obtain ⟨b,eq⟩ := fr.eq
  refine ⟨?_,?_,?_⟩
  · unfold Basic.Space.FilesApart; rw [fr.space,eq]; exact h.1
  · rw [eq]; exact h.2.1
  · intro p hp j bound
    apply Eq.trans (fr.cells p j bound ?_) (h.2.2 p hp j bound)
    intro r member i hi cell
    exact Mallocng.writable_noFile h.1 (wr r member) hi cell (h.2.1 ▸ hp)

/-- Block 2 on a given store. -/
noncomputable abbrev openThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 2 Fn.build_tokenizer.b2 v m entryStack

/-- The public fopen entered by block 6. -/
noncomputable abbrev fopenTarget (w : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"fopen",0,0,⟨w,Img.Fn.fopen.b0 Img.place_fopen,m⟩,Build.frames 7 0x404402 entryStack⟩

/-- The public fopen's entry address. -/
noncomputable abbrev fopenEntry : BitVec 64 :=
  Img.place_fopen.pc (Img.Fn.fopen.fn).code ((Img.Fn.fopen.fn).code.firsts.get 0 + 0)

/-- The stores after block 2, 3, 4 and 5. -/
noncomputable def openStore (v : Regs) (m : KernelData) : Nat → KernelData
  | 3 => initial v m
  | 4 => copy (Llama2c.word v 5) 5 7 (initial v m)
  | 5 => copy (Llama2c.word v 5) 12 7 (copy (Llama2c.word v 5) 5 7 (initial v m))
  | _ => copy (Llama2c.word v 5) 19 7 (copy (Llama2c.word v 5) 12 7 (copy (Llama2c.word v 5) 5 7 (initial v m)))

private theorem savedWord' {v w : Regs} {l : List Nat} (h : RegistersKeptBut l v w) (i : Nat)
    (valid : i<Reg.count) (kept : i∉l) : Llama2c.word w i valid=Llama2c.word v i valid :=
  congrArg (Value.get 64) (h.get i valid kept)

/-- Blocks 2–6 block by block, with each block's starting thread. -/
theorem openProgram (v : Regs) (m : KernelData) (room : Room m (Llama2c.word v 5))
    (wr : Writable Img.image.code m (Build.slot v) 8) :
    ∃ v3 v4 v5 v6 w,
      StepsN image 14 (openThread v m) (Build.block 3 Fn.build_tokenizer.b3 v3 (openStore v m 3) entryStack) ∧
      StepsN image 14 (Build.block 3 Fn.build_tokenizer.b3 v3 (openStore v m 3) entryStack)
        (Build.block 4 Fn.build_tokenizer.b4 v4 (openStore v m 4) entryStack) ∧
      StepsN image 14 (Build.block 4 Fn.build_tokenizer.b4 v4 (openStore v m 4) entryStack)
        (Build.block 5 Fn.build_tokenizer.b5 v5 (openStore v m 5) entryStack) ∧
      StepsN image 14 (Build.block 5 Fn.build_tokenizer.b5 v5 (openStore v m 5) entryStack)
        (Build.block 6 Fn.build_tokenizer.b6 v6 (openStore v m 6) entryStack) ∧
      StepsN image 13 (Build.block 6 Fn.build_tokenizer.b6 v6 (openStore v m 6) entryStack) (fopenTarget w (openedMem v m)) ∧
      Thread.enterFn image "fopen" w (openedMem v m) (Build.frames 7 0x404402 entryStack) = some (fopenTarget w (openedMem v m)) ∧
      OpenArgs v w := by
  let p := Llama2c.word v 5
  obtain ⟨v3,e2,path,mode,k2⟩ := beginCopy v m entryStack room
  have p3 := savedWord' k2 5 (by decide) (by decide)
  have fr2 := initialFrame v m
  obtain ⟨v4,e3,k3⟩ := copyGroup .first v3 _ entryStack (p3 ▸ room.kept fr2)
  have p4 := (savedWord' k3 5 (by decide) (by decide)).trans p3
  simp only [Group.start,p3] at e3
  have fr3 := fr2.trans (copyFrame p 5 7 _)
  obtain ⟨v5,e4,k4⟩ := copyGroup .second v4 _ entryStack (p4 ▸ room.kept fr3)
  have p5 := (savedWord' k4 5 (by decide) (by decide)).trans p4
  simp only [Group.start,p4] at e4
  have fr4 := fr3.trans (copyFrame p 12 7 _)
  obtain ⟨v6,e5,k5⟩ := copyGroup .third v5 _ entryStack (p5 ▸ room.kept fr4)
  have p6 := (savedWord' k5 5 (by decide) (by decide)).trans p5
  simp only [Group.start,p5] at e5
  have fr5 := fr4.trans (copyFrame p 19 7 _)
  have sp : Llama2c.word v6 4=Llama2c.word v 4 := (savedWord' k5 4 (by decide) (by decide)).trans
    ((savedWord' k4 4 (by decide) (by decide)).trans
    ((savedWord' k3 4 (by decide) (by decide)).trans (savedWord' k2 4 (by decide) (by decide))))
  have sl : Build.slot v6=Build.slot v := congrArg (fun a : BitVec 64 => a-8) sp
  obtain ⟨w,e6,ws,k6⟩ := openCall v6 _ entryStack (p6 ▸ room.kept fr5) (sl ▸ fr5.writable wr)
  have fn : image.func "fopen"=some (Img.Fn.fopen.ir Img.place_fopen) := rfl
  have enter : Thread.enterFn image "fopen" w (openedMem v m) (Build.frames 7 0x404402 entryStack)=
      some (fopenTarget w (openedMem v m)) := by
    rw [Thread.enterFn_of_func fn,Thread.enter_of_func fn]; rfl
  unfold Build.pushed at e6
  rw [p6,sl] at e6
  change _=Thread.Outcome.ofOption (Thread.enterFn image "fopen" w (openedMem v m) (Build.frames 7 0x404402 entryStack)) at e6
  rw [enter] at e6
  have l2 : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 2).length-0)=14 := by decide +kernel
  have l3 : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 3).length-0)=14 := by decide +kernel
  have l4 : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 4).length-0)=14 := by decide +kernel
  have l5 : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 5).length-0)=14 := by decide +kernel
  have l6 : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 6).length-0)=13 := by decide +kernel
  refine ⟨v3,v4,v5,v6,w,
    l2 ▸ StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup e2,
    l3 ▸ StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup e3,
    l4 ▸ StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup e4,
    l5 ▸ StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup e5,
    l6 ▸ StepsN.of_blockStep (F:=Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup e6,enter,?_,?_,ws.trans sl,?_⟩
  · exact (savedWord' k6 7 (by decide) (by decide)).trans ((savedWord' k5 7 (by decide) (by decide)).trans
      ((savedWord' k4 7 (by decide) (by decide)).trans ((savedWord' k3 7 (by decide) (by decide)).trans path)))
  · exact (savedWord' k6 6 (by decide) (by decide)).trans ((savedWord' k5 6 (by decide) (by decide)).trans
      ((savedWord' k4 6 (by decide) (by decide)).trans ((savedWord' k3 6 (by decide) (by decide)).trans mode)))
  · intro i hi
    have h : i.val≠4 ∧ i.val≠6 ∧ i.val≠7 ∧ i.val≠23 := by simpa using hi
    exact (k6 i (by simp [h])).trans ((k5 i (by simp [h])).trans
      ((k4 i (by simp [h])).trans ((k3 i (by simp [h])).trans (k2 i (by simp [h])))))

private theorem rangesWritable {m : KernelData} {p : BitVec 64} (room : Room m p) :
    ∀ i n, i + n ≤ 32 → ∀ r ∈ ranges p i n, Writable Img.code m r.1 r.2 := by
  intro i n
  induction n generalizing i with
  | zero => intro _ r hr; simp [ranges] at hr
  | succ n ih =>
    intro fit r hr
    simp only [ranges,List.mem_cons] at hr
    rcases hr with rfl|hr
    · exact room.dest ⟨i,by omega⟩
    · exact ih (i+1) (by omega) r hr

private theorem initialWritable {m : KernelData} {p : BitVec 64} (room : Room m p) :
    ∀ r ∈ initialRanges p, Writable Img.code m r.1 r.2 := by
  intro r hr
  simp only [initialRanges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl|rfl)|hr
  · exact room.scores
  · exact room.dest ⟨0,by decide⟩
  · exact room.sorted
  · exact room.dest ⟨1,by decide⟩
  · exact rangesWritable room 2 3 (by decide) r hr

/-- The file pages through the stores of each block. -/
theorem openFiles {v : Regs} {m : KernelData} (room : Room m (Llama2c.word v 5)) (apart : Basic.Space.FilesApart m) :
    Files m (openStore v m 3) ∧ Files m (openStore v m 4) ∧ Files m (openStore v m 5) ∧ Files m (openStore v m 6) := by
  let p := Llama2c.word v 5
  have f3 : Files m (initial v m) := filesKept ⟨apart,rfl,fun _ _ _ _ => rfl⟩ (initialFrame v m) (initialWritable room)
  have r3 := room.kept (initialFrame v m)
  have f4 := filesKept f3 (copyFrame p 5 7 _) (rangesWritable r3 5 7 (by decide))
  have r4 := r3.kept (copyFrame p 5 7 _)
  have f5 := filesKept f4 (copyFrame p 12 7 _) (rangesWritable r4 12 7 (by decide))
  have r5 := r4.kept (copyFrame p 12 7 _)
  have f6 := filesKept f5 (copyFrame p 19 7 _) (rangesWritable r5 19 7 (by decide))
  exact ⟨f3,f4,f5,f6⟩

private theorem fopenAvoided : avoidsAddr fopenEntry = true := by decide +kernel

/-- Inside one of blocks 2–6, from its first instruction. -/
private theorem inBlock {b : Nat} {body : Placement → Body KernelData} {vb : Regs} {mb m : KernelData} {t i}
    (path : StepsN image i (Build.block b body vb mb entryStack) t)
    (short : i < ((Fn.build_tokenizer.ir place_build_tokenizer).counts b).length)
    (loc : ExpiryLocal code (body place_build_tokenizer)) (keeps : BodyKeeps (body place_build_tokenizer))
    (files : Files m mb) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some fopenEntry ∧
      Files m t.cursor.store := by
  have inside : (Build.block b body vb mb entryStack).index + i <
      ((Fn.build_tokenizer.ir place_build_tokenizer).counts (Build.block b body vb mb entryStack).label).length := by
    change 0 + i < ((Fn.build_tokenizer.ir place_build_tokenizer).counts b).length; omega
  obtain ⟨fn,_,_,local_⟩ := localInsideBlock path Build.lookup inside loc
  have fs := insideBlock path Build.lookup inside keeps files
  exact ⟨fn,local_,builderPcNe fn fopenAvoided,fs.2⟩

/-- Strictly inside the walk the thread is the builder's, expiry-local, away
    from the fopen entry, with the source store's file pages. -/
theorem openInside {v m t j} (room : Room m (Llama2c.word v 5)) (wr : Writable Img.image.code m (Build.slot v) 8)
    (apart : Basic.Space.FilesApart m) (path : StepsN image j (openThread v m) t) (lt : j < 69) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some fopenEntry ∧
      Files m t.cursor.store := by
  obtain ⟨v3,v4,v5,v6,w,s2,s3,s4,s5,_,_,_⟩ := openProgram v m room wr
  obtain ⟨f3,f4,f5,f6⟩ := openFiles room apart
  obtain ⟨b2,b3,b4,b5,b6⟩ := openBodies
  have len (b : Nat) (n : Nat) (h : ((Fn.build_tokenizer.ir place_build_tokenizer).counts b).length = n) := h
  rcases Nat.lt_or_ge j 14 with h2|h2
  · exact inBlock path (by rw [show ((Fn.build_tokenizer.ir place_build_tokenizer).counts 2).length = 14 by decide +kernel]; exact h2)
      (Locality.b2 _ _) b2 ⟨apart,rfl,fun _ _ _ _ => rfl⟩
  have r3 := Musl.Fmt.Scan.stepsPrefix' s2 path h2
  rcases Nat.lt_or_ge j 28 with h3|h3
  · exact inBlock r3 (by rw [show ((Fn.build_tokenizer.ir place_build_tokenizer).counts 3).length = 14 by decide +kernel]; omega)
      (Locality.b3 _ _) b3 f3
  have r4 := Musl.Fmt.Scan.stepsPrefix' s3 r3 (by omega)
  rcases Nat.lt_or_ge j 42 with h4|h4
  · exact inBlock r4 (by rw [show ((Fn.build_tokenizer.ir place_build_tokenizer).counts 4).length = 14 by decide +kernel]; omega)
      (Locality.b4 _ _) b4 f4
  have r5 := Musl.Fmt.Scan.stepsPrefix' s4 r4 (by omega)
  rcases Nat.lt_or_ge j 56 with h5|h5
  · exact inBlock r5 (by rw [show ((Fn.build_tokenizer.ir place_build_tokenizer).counts 5).length = 14 by decide +kernel]; omega)
      (Locality.b5 _ _) b5 f5
  have r6 := Musl.Fmt.Scan.stepsPrefix' s5 r5 (by omega)
  exact inBlock r6 (by rw [show ((Fn.build_tokenizer.ir place_build_tokenizer).counts 6).length = 13 by decide +kernel]; omega)
    (Locality.b6 _ _) b6 f6

end ProvableZdr.Llama2c.BuildTokenizer.Machine
