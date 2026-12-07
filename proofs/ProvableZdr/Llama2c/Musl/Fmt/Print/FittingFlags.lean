import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio Fwritex

set_option maxRecDepth 4096

/-- A fitting copy leaves the FILE flags intact, including on the route
which first calls __towrite to install the output window. -/
theorem fittingFlags {c o} (h : FittingRoom c) (post : FittingPost c o) :
    memLoad o.store (fp c) 8=memLoad c.mem (fp c) 8 := by
  have view := (setupFrame c).space
  have file := WriteRequest.fileAccessOfSpace h.entry.file view
  have copy : field o.store (fp c) 0 8=field (setup c) (fp c) 0 8 := by
    apply post.copy.frame.load (file.readAt 0 1 (by decide) (by decide)).1
    intro w hw
    simp only [copyTailWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact (file.apartFrame (Apart.of_space' view (h.entry.apart 6)) 0 1 (by decide) (by decide)).symm
    · exact (file.apartFrame (Apart.of_space' view h.buffer) 0 1 (by decide) (by decide)).symm
    · exact file.apartAt 0 1 40 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have keptFlag :=  pushedField h.entry 0 8 (by decide) (by decide)
  suffices old : field (setup c) (fp c) 0 8=field (pushed c) (fp c) 0 8 by
    simpa only [field,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using (copy.trans old).trans keptFlag
  by_cases zero : limit c=0
  · have allow : Towrite.denied (memLoad (pushed c) (fp c) 32)=false := by
      have eq := pushedField h.entry 0 32 (by decide) (by decide)
      simp [field] at eq
      rw [eq]; exact h.allowed
    simp only [setup,ite_eq_left zero,modeMem,allow,Bool.false_eq_true,↓reduceIte]
    let m := modeLink c (pushed c)
    have linked : KeptBytes (pushed c) m [(childSlot c,8)] := KeptBytes.store ..
    have access := WriteRequest.fileAccessOfSpace h.entry.file (linked.space.trans (pushFrame c).space)
    have win := Towrite.frame m (fp c)
    have after : field (Towrite.win m (fp c)) (fp c) 0 8=field m (fp c) 0 8 := by
      apply win.load (access.readAt 0 1 (by decide) (by decide)).1
      intro w hw
      simp only [Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> dsimp only [Prod.fst,Prod.snd] <;> exact access.apartAt 0 1 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    apply after.trans
    have pushedFile := WriteRequest.fileAccessOfSpace h.entry.file (pushFrame c).space
    apply linked.load (pushedFile.readAt 0 1 (by decide) (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact (pushedFile.apartFrame (Apart.of_space' (pushFrame c).space (h.entry.apart 6)) 0 1 (by decide) (by decide)).symm
  · rw [setup,ite_eq_right zero]

theorem stdoutEmptyFlags {s ctx o rs} {d : Call}
    (pre : (stdoutWriter s).pre ctx d.args d.mem)
    (post : (stdoutWriter s).post ctx o rs) (empty : word d.args 6=0) :
    memLoad o.store (fp d) 8=memLoad d.mem (fp d) 8 := by
  obtain ⟨room,fit,_⟩ := stdoutEmptyFitting pre post empty
  exact fittingFlags room fit

end ProvableZdr.Llama2c.Musl.Fmt.Print
