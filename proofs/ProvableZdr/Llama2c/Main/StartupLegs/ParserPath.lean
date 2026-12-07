import ProvableZdr.Llama2c.Main.Argv.Run

namespace ProvableZdr.Llama2c.Main.Argv

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl

/-- The release parser runs in the caller frames installed by libc.
    Every proper prefix stays in the parser's certified function set. -/
theorem parsedInScope {d : Call} (ready : Ready d) {t : Thread KernelData} {stack}
    (entry : Thread.enterFn Img.image "main" d.args d.mem stack = some t) :
    ∃ w m, At d 5 w m ∧ ScopedLe Img.image parserFns 678 t
      ((head 5 w m).withStack stack) := by
  obtain ⟨v,prologue,regs,mx,sw,tw,cw,fs⟩ := fromEntryScoped d ready.entry
  have first : At d 0 v (initialStore d) :=
    ⟨prologue.steps,regs,.start,fs,congrArg (Value.get 32) mx,fun _ => ⟨mx,sw,tw,cw⟩⟩
  have begin_ : ScopedLe Img.image parserFns 40
      (block 0 (Img.Fn.main.b0 Img.place_main) d.args d.mem) (head 0 v (initialStore d)) :=
    prologue.weaken (by simp [parserFns])
  obtain ⟨v₁,m₁,a₁,p₁⟩ := nextInScope ready 0 first
  obtain ⟨v₂,m₂,a₂,p₂⟩ := nextInScope ready 1 a₁
  obtain ⟨v₃,m₃,a₃,p₃⟩ := nextInScope ready 2 a₂
  obtain ⟨v₄,m₄,a₄,p₄⟩ := nextInScope ready 3 a₃
  obtain ⟨v₅,m₅,a₅,p₅⟩ := nextInScope ready 4 a₄
  have members : ∀ name ∈ flagFns, name ∈ parserFns := fun _ h =>
    List.mem_append_left ("atoi" :: Musl.Fmt.Cuts.chain) h
  have path := ((((begin_.trans (p₁.weaken members)).trans (p₂.weaken members)).trans p₃).trans p₄).trans p₅
  obtain ⟨n,bound,steps⟩ := path
  rw [Thread.enterFn_of_func Main.lookup] at entry
  cases entry
  exact ⟨v₅,m₅,a₅,n,bound,steps.append stack⟩

end ProvableZdr.Llama2c.Main.Argv
