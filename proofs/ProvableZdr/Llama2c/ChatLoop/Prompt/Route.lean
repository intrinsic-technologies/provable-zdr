import ProvableZdr.Llama2c.ChatLoop.Prompt.LineRun
import ProvableZdr.Llama2c.ChatLoop.Prompt.Encode

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 14000

/-- The release has no command-line user prompt. After stripping the system
    line, chat therefore takes its first user guide, with the system-buffer
    pointer and all saved registers available to the next calls. -/
theorem nextUser (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (cli : word v 12=0) :
    ∃ w, StepsLe Img.image 2 (Strip.block .system .next v m st) (start .first w m st) ∧
      Keep v w ∧ w[22]=v[22] := by
  have test : (testFlags (v[12].get 64 &&& v[12].get 64)).ZF.getD false=true := by
    change ((word v 12 &&& word v 12)==0)=true; rw [cli]; decide
  have step : ∃ w, (Strip.block .system .next v m st).blockStep Img.image=.next (start .first w m st) ∧
      Keep v w ∧ w[22]=v[22] := by
    simp only [Strip.block,Strip.label,Strip.codeAt,Thread.blockStep_enter lookup,b5_eval,test,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,go,kept,df⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by decide),kept,df⟩

def formatSite (system : List UInt8) : Prompt.Site := if system=[] then .first else .system

/-- The first user line selects its sprintf template from the first byte of
    the retained, stripped system C string. -/
theorem nextFormat (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    {sys : List UInt8} (str : CString m (word v 4+144) sys) :
    ∃ w, StepsLe Img.image 2 (Strip.block .first .next v m st) ((Prompt.entry (formatSite sys) w m).withStack st) ∧
      Keep v w ∧ w[22]=v[22] := by
  have head := str.head
  have rd : Readable m (v[4].get 64+144) 1 := head.1
  have step : ∃ w, (Strip.block .first .next v m st).blockStep Img.image=.next ((Prompt.entry (formatSite sys) w m).withStack st) ∧
      Keep v w ∧ w[22]=v[22] := by
    simp only [Strip.block,Strip.label,Strip.codeAt,Thread.blockStep_enter lookup,b7_eval]
    rw [ite_eq_left rd]
    have val : memLoad m (v[4].get 64+144) 8=(sys.headD 0).toBitVec := head.2
    rw [val]
    cases sys with
    | nil =>
      change ∃ w, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
      rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    | cons h t =>
      have nz := str.head_nonzero
      have check : ∀ x : BitVec 8, x≠0 → (cmpSpec x 0).ZF=false := by decide +kernel
      have flag := check h.toBitVec nz
      simp only [List.headD_cons,flag,Bool.not_false,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
        ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,go,kept,df⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by decide),kept,df⟩

theorem repeatFormat (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    Strip.block .again .next v m st=(Prompt.entry .repeatUser v m).withStack st := rfl

end ProvableZdr.Llama2c.ChatLoop.Guide
