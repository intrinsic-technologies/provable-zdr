import ProvableZdr.Llama2c.RunState.Machine.EntryControl

namespace ProvableZdr.Llama2c.RunState.Machine.EntryEdges
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Mallocng.ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

private noncomputable abbrev symbol : X86Proofs.VM.Entry KernelData := ⟨Fn.calloc.fn,place_calloc⟩

set_option maxRecDepth 24000 in
private theorem addresses : ∀ b : Fin 23, ∀ i : Fin (symbol.func.counts b).length,
    symbol.place.pc symbol.fn.code (symbol.fn.code.firsts.get b+i) = 0x406040 → b.val=0 ∧ i.val=0 := by decide +kernel

/-- The compiled block table identifies the unique instruction at the exported
    calloc address. Reaching that address after a productive run is impossible. -/
theorem outsidePC {x tid t outer} (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (member : CallocReach.certificate.Member t.fn) (past : PastEntry outer t) : x.machine.RIP ≠ 0x406040 := by
  intro same
  have h := (running_relation ag run).boundary
  by_cases name : t.fn="calloc"
  · obtain ⟨e,found,pc⟩ := h.rip
    obtain ⟨e',found',⟨body,block⟩,is,_,_,_,counters,_⟩ := h
    rw [name] at found found'
    have linked : image.entry "calloc"=some symbol :=
      Image.ofList_entry (code:=code) namesNodup (e:=symbol)
        (i:=entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "calloc")) rfl
    cases Option.some.inj (linked.symm.trans found)
    cases Option.some.inj (linked.symm.trans found')
    have bound : t.label < 23 := by
      apply Nat.lt_of_not_ge;intro beyond
      change (Fn.calloc.ir place_calloc).blocks t.label = some body at block
      rw [Fn.calloc.blocks_past place_calloc _ beyond] at block
      contradiction
    have short := congrArg List.length counters
    have pos := List.length_pos_iff.mpr is.counts_ne_nil
    simp only [List.length_drop] at short
    have ix : t.index < (symbol.func.counts t.label).length := by omega
    obtain ⟨b,i⟩ := addresses ⟨_,bound⟩ ⟨_,ix⟩ (pc.symm.trans same)
    exact (past.after_ name).elim (fun neq => neq b) (fun neq => neq i)
  · have loc := CallocReach.certificate.runningPC ag run member
    change CallocReach.pcOK t.fn x.machine.RIP=true at loc
    rw [same] at loc
    simp only [CallocReach.pcOK,if_neg name] at loc
    by_cases m : t.fn="malloc"
    · rw [m] at loc; exact (by decide : ¬MallocReach.pcOK "malloc" 0x406040=true) loc
    · simp only [MallocReach.pcOK,if_neg m] at loc
      exact (by decide : ¬MallocReach.ordinaryPC 0x406040=true) loc


/-- A pending memory syscall resumes two bytes after its site. Even if its
    function were calloc, the physical return address cannot be calloc's entry. -/
theorem syscallContinuation {f F site cont} (sys : SysCall image f F site cont) :
    jump f (.local cont) = true := by
  by_cases name : f="calloc"
  · subst f
    by_cases atZero : cont=0
    · subst cont
      obtain ⟨a,fromSite,back⟩ := sys.cont
      have found : image.entry "calloc" = some symbol :=
        Image.ofList_entry (code:=code) namesNodup (e:=symbol)
          (i:=entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "calloc")) rfl
      obtain rfl := Option.some.inj ((Image.func_of_entry found).symm.trans sys.func)
      obtain ⟨body,atBlock,_⟩ := sys.block.callsSys
      have low : site < 23 := by
        apply Nat.lt_of_not_ge;intro beyond
        change (Fn.calloc.ir place_calloc).blocks site = some body at atBlock
        rw [Fn.calloc.blocks_past place_calloc _ beyond] at atBlock
        contradiction
      obtain rfl := Option.some.inj ((Image.blockAddr_of_entry found _).symm.trans fromSite)
      have later := Option.some.inj ((Image.blockAddr_of_entry found _).symm.trans back)
      have allSites : ∀ b : Fin 23, symbol.place.blockAddr symbol.fn.code 0 ≠
          (symbol.place.blockAddr symbol.fn.code b)+2 := by decide +kernel
      exact (allSites ⟨site,low⟩ later).elim
    · simp [jump,atZero]
  · simp [jump,name]

end ProvableZdr.Llama2c.RunState.Machine.EntryEdges
