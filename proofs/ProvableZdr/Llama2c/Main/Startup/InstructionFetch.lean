import ProvableZdr.Spec.Llama2c.TtyLaunch
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec (features64 fetchBytes Forbidden)
open ProvableZdr.Spec.Llama2c (AllowedIn allowedAt)
open Prelude (ImageSections)
set_option maxRecDepth 12000

/-- The fifteen bytes offered to the decoder at an interior PC of the linked text. -/
noncomputable def window (a : BitVec 64) : ByteArray :=
  ⟨((List.range 15).map fun i => Img.load1Section.bytes.getD (a.toNat-0x401000+i)).toArray⟩

/-- Recover the actual RIP and fetch window from the VM agreement even
    when the current task's backing has changed since startup. -/
theorem fetch {x : State Img.image} {tid t} (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) :
    let pc := (LinuxUser.Machine.ThreadContext.capture x.machine).RIP
    Thread.pc Img.image t=some pc ∧
    (0x401000≤pc.toNat → pc.toNat+15≤0x401000+69718 → fetchBytes x.machine=window pc) := by
  obtain ⟨task,ctx,found,context,_,boundary,_,_,_⟩ := ag.tasks tid _ run.position
  obtain ⟨_,found',user⟩ := run.user
  rw [found] at found'; cases found'
  rw [user] at context
  simp only [userContext?,run.current,↓reduceIte,Option.some.injEq] at context
  subst context
  refine ⟨(Img.instrs.lifting.resumes boundary).1,?_⟩
  intro low high
  obtain ⟨⟨sid,code,spaces⟩,_,_⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨_,ft,same⟩ := spaces tid _ run.position
  rw [found] at ft; cases ft
  obtain ⟨sp,hsp,_⟩ := id code
  have cur : x.machine.external.currentSpace?=some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,run.current,Option.bind_some,found,same,hsp]
  have bytes : ∀ b∈Img.load1Section.toCodeMap, b∈Img.image.code :=
    fun _ hb => ImageSections.mem_toCodeMap.mpr ⟨_,List.mem_singleton_self _,hb⟩
  have read := Linux.Decode.readPrefix_section code hsp bytes (by decide +kernel) low high
  unfold fetchBytes window
  simp only [cur]
  rw [read]
  rfl

/-- A linked instruction whose static selector succeeds outside the forbidden
    forms satisfies the frozen per-decision rule for every processor state. -/
def cleanForm : Except String X86.Syntax.Form → Bool
  | .ok f => !Forbidden f
  | .error _ => false

noncomputable def ordinary (pc : BitVec 64) := cleanForm (X86.Decode.selectForm features64 (window pc))

private theorem ofClean (r : Except String X86.Syntax.Form) (good : cleanForm r=true) :
    ∃ f, r=.ok f ∧ (!Forbidden f)=true := by
  cases r with
  | error _ => cases good
  | ok f => exact ⟨f,rfl,good⟩

theorem allowed {x : State Img.image} {tid t pc} (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (at_ : Thread.pc Img.image t=some pc) (low : 0x401000≤pc.toNat) (high : pc.toNat+15≤0x401000+69718)
    (cert : ordinary pc=true) :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  obtain ⟨actual,read⟩ := fetch ag run
  have eq := Option.some.inj (actual.symm.trans at_)
  rw [eq] at read
  have same := read low high
  obtain ⟨f,dec,clean⟩ := ofClean _ cert
  refine ⟨f,?_,?_⟩
  · rw [same]; exact dec
  · simp only [AllowedIn,allowedAt,clean,Bool.true_or]

end ProvableZdr.Llama2c.Main.Startup.Instruction
