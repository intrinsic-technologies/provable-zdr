import ProvableZdr.Llama2c.Musl.Fmt.Print.StringProgram
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfLive

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

structure SnCore (c : PrintCall) (core : Call) : Prop where
  base : coreBase core=stringBase c+64#64
  fileArg : word core.args 7=stringFile (stringBase c)
  format : word core.args 6=word c.args 6
  va : word core.args 2=stringBase c+440#64
  ret : core.Returnable
  kept : KeptBytes c.mem core.mem [output c,scratch c]
  file : SnFile (stringBase c) (output c).1 (payload c).length 0 0 core.mem
  flags : memLoad core.mem (stringFile (stringBase c)) 32=0
  gp : memLoad core.mem (stringBase c+440#64) 32=16
  saveArea : memLoad core.mem (stringBase c+440#64+16#64) 64=stringBase c+1136#64
  slots : SprintfSlots c.toCall (stringBase c) core.mem

private theorem SnCore.inputs {c core} (h : SnCore c core) (entry : SprintfEntry c) :
    let B := stringBase c
    let D := (output c).1
    let L := (payload c).length
    SnTables B D L core.mem ∧ ProvableZdr.Llama2c.CString core.mem (word c.args 6) ((callItems c).flatMap Item.bytes) ∧
    Away core.mem (word c.args 6) (((callItems c).flatMap Item.bytes).length+1) [(B,1320),(D,L+1)] ∧
    OpsAt core.mem B D L 2 ((callItems c).flatMap Item.operands) := by
  dsimp only
  have inputAway {p : BitVec 64} {bs : Bytes} (s : InputString c p bs) :
      Away core.mem p (bs.length+1) [scratch c,output c] := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact Apart.of_space' h.kept.space s.frameApart
    · exact Apart.of_space' h.kept.space s.dstApart
  have fmt : (callItems c).flatMap Item.bytes=c.format.template :=
    (stringBindings ..).text.trans (templateBytes (.string c.format))
  rw [fmt]
  refine ⟨?_,entry.format.afterSetup h.kept,inputAway entry.format,?_⟩
  · intro t ht
    have table := entry.tables t (List.mem_cons_of_mem _ ht)
    have value := sprintfKeptTable h.kept table
    exact ⟨value.readable,value.load,fun w hw => Apart.of_space' h.kept.space (table.apart w hw)⟩
  · have a := h.slots.first
    have b := h.slots.second
    have slotA : memLoad core.mem (stringBase c+1136#64+u64 (8*2)) 64=word c.args 2 := by
      rw [show stringBase c+1136#64+u64 (8*2)=stringBase c+1152#64 by bv_omega]; exact a
    have slotB : memLoad core.mem (stringBase c+1136#64+u64 (8*3)) 64=word c.args 1 := by
      rw [show stringBase c+1136#64+u64 (8*3)=stringBase c+1160#64 by bv_omega]; exact b
    cases f : c.format <;> simp only [callItems,stringItems,f,List.flatMap_cons,List.flatMap_nil,Item.operands,
      List.cons_append,List.nil_append,OpsAt]
    all_goals refine ⟨by decide,slotA,entry.first.1,entry.first.2.afterSetup h.kept,inputAway entry.first.2,?_⟩
    all_goals first | trivial | (have arg := entry.second (by rw [f]; rfl)
                                 exact ⟨by decide,slotB,arg.1,arg.2.afterSetup h.kept,inputAway arg.2,trivial⟩)

theorem snEmitEntry {c core} (entry : SprintfEntry c) (h : SnCore c core) (df : core.args[22].get 1=0) :
    EmitEntry (.string c.format) (snContext c core) := by
  let B := stringBase c
  let D := (output c).1
  let L := (payload c).length
  have fr : Region core.mem B 1328 := h.file.frame
  have low := fr.low
  have base : coreBase core=B+64#64 := h.base
  have room : Region core.mem (coreBase core) 336 := h.base ▸ fr.sub 64 336 (by decide) (by decide)
  refine ⟨?_,stringBindings ..,h.ret,room,?_⟩
  · cases f : c.format <;> simp [snContext,callItems,stringItems,f,Item.operands,Operand.kind,PrintTemplate.args]
  intro m saved kept file va
  change memLoad m (coreBase core+144#64) 64=word core.args 7 at file
  change memLoad m (coreBase core+120#64) 64=word core.args 2 at va
  change SuccessfulBytes (stringSink D) (word core.args 7) [] core.mem m ∧ _
  change SavedFrame core (coreBase core) m at saved
  change KeptBytes core.mem m [(coreBase core,328)] at kept
  rw [base] at saved kept file va
  rw [h.fileArg] at file
  rw [h.va] at va
  rw [h.fileArg]
  have step : KeptBytes core.mem m [(B+64#64,328)] := kept
  have initial : SnFile B D L 0 0 core.mem := h.file
  obtain ⟨newFile,quiet,quietFlags⟩ := initial.keep step (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; sn_arith low)
  have gp : memLoad m (B+440#64) 32=u32 (8*2) := by
    apply Eq.trans _ h.gp
    apply step.load (fr.readAt 440 4 (by decide) (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw; apply fr.apartNat <;> sn_arith low
  have flags := quietFlags.trans h.flags
  have byte : memLoad m (stringFile B) 8=0 := by
    have eq := extractLsb'_memLoad m (stringFile B) (n:=32) 0 8 (by decide) (by decide) (by decide)
    rw [flags] at eq; simpa using eq.symm
  obtain ⟨tables,text,apart,ops⟩ := h.inputs entry
  have start : SnHead B D L core (callItems c) (word c.args 6) 0 2 m := by
    refine ⟨?_,⟨0,0,rfl,newFile⟩,flags,byte,file,va,saved,gp,?_,text,apart,ops,h.saveArea,
      fr.readAt 440 24 (by decide) (by decide)⟩
    · apply snWallAbsorb fr h.file.out (KeptBytes.refl ..) step
      intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨by sn_arith low,by sn_arith low⟩
    · have out := (stringBindings c.format (word c.args 2) (word c.args 1) c.first c.second).outputs
      change (callItems c).flatMap Item.chunks=writeChunks _ _ at out
      have types : ((snContext c core).values.map ArgVal.kind)=(PrintTemplate.string c.format).args := by
        cases f : c.format <;> simp [EmitContext.values,snContext,callItems,stringItems,f,Item.operands,Operand.value,
          ArgVal.kind,PrintTemplate.args]
      change 0+((callItems c).flatMap Item.chunks).flatten.length=(payload c).length
      rw [Nat.zero_add,out]
      change (writeChunks _ (snContext c core).values).flatten.length=_
      rw [releaseWrites _ _ types]
      exact congrArg List.length (snContextBytes c core)
  refine ⟨fun clear => ⟨by unfold clearFile at *; rwa [←quietFlags],?_⟩,?_⟩
  · change snBytes D (stringFile B) m=snBytes D (stringFile B) core.mem++[]
    simpa using quiet
  · change EmitReady (snChoice B D L) core (coreBase core) (word core.args 7) ((snContext c core).bytes _).length
      (SnFinal B D L core) (callItems c) (word core.args 6) 0 0 m
    rw [h.base,h.fileArg,h.format,snContextBytes]
    exact (releaseStrings ..).ready tables df start

end ProvableZdr.Llama2c.Musl.Fmt.Print
