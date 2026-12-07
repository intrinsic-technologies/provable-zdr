import ProvableZdr.Llama2c.Musl.Fmt.Print.LineCost

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio Fwritex

/-- Ordinary stdio invariants and separation for each of the three actual
__fwritex branches. Empty calls protect the core's saved va_list pointer. -/
def WriterGeometry (s : Session) (k : FileWriter) (a : k.spec.Ctx) : Prop :=
  let c := k.caller a
  ∃ fs H phase, StdioInv s (FileHeap.owns H) fs phase c.mem ∧ OutputRoom s c.mem (count c).toNat ∧
    match k,a with
    | .fitting,d => SetupRoom d fs ∧ OutputRetained d.mem (fp d) fs (copyTailWrites d (currentPos d) (count d)) ∧
        (count d=0 → Away d.mem (d.rsp+128#64) 8 (fittingWrites d))
    | .direct,(d,first) => SetupRoom d fs ∧ ∀ a, TailChild d (WriterCase.caller first a) (setup d) →
        WriterCase.ready first a → WriterCase.Persistent first a s fs
    | .line,(d,first) => Nonempty (LinePersistent d first s fs)

def stdoutWriter (s : Session) : CallsSpec true :=
  { fileWriterSpec with pre := fun a v m => fileWriterSpec.pre a v m ∧ WriterGeometry s a.1 a.2 }

theorem stdoutWriterContract (s : Session) : SatisfiesCalls image "__fwritex" (stdoutWriter s) := by
  intro limit
  obtain ⟨budget,run⟩ := fileWriterContract limit
  exact ⟨budget,fun a v m size pre => run a v m size pre.1⟩

theorem stdoutWriteCost {s ctx o rs} {d : Call}
    (admitted : (stdoutWriter s).pre ctx d.args d.mem)
    (returned : (stdoutWriter s).post ctx o rs) :
    outputUsed s o.store ≤ outputUsed s d.mem+(word d.args 6).toNat := by
  rcases ctx with ⟨k,a⟩
  obtain ⟨pre,fs,H,phase,inv,room,g⟩ := admitted
  cases k with
  | fitting =>
    obtain ⟨⟨v,m⟩,h,_⟩ := pre
    have amt := fittingCost returned.1 h g.1 g.2.1 inv room
    simpa only [v,m] using amt
  | direct =>
    rcases a with ⟨c,first⟩
    obtain ⟨⟨v,m⟩,h⟩ := pre
    have amt := directCost returned.1 h g.1 g.2 inv room
    simpa only [v,m] using amt
  | line =>
    rcases a with ⟨c,first⟩
    obtain ⟨⟨v,m⟩,h⟩ := pre
    obtain ⟨geom⟩ := g
    have amt := lineCost returned.1 h geom inv room
    simpa only [v,m] using amt

theorem stdoutEmptyFitting {s ctx o rs} {d : Call}
    (admitted : (stdoutWriter s).pre ctx d.args d.mem)
    (returned : (stdoutWriter s).post ctx o rs) (empty : word d.args 6=0) :
    FittingRoom d ∧ FittingPost d o ∧ Away d.mem (d.rsp+128#64) 8 (fittingWrites d) := by
  rcases ctx with ⟨k,a⟩
  obtain ⟨pre,fs,H,phase,inv,room,g⟩ := admitted
  cases k with
  | fitting =>
    obtain ⟨⟨v,m⟩,h,_⟩ := pre
    have same : d=a := by cases d; cases a; cases v; cases m; rfl
    subst d
    exact ⟨h,returned.1,g.2.2 empty⟩
  | direct =>
    rcases a with ⟨c,first⟩
    obtain ⟨⟨v,_⟩,h⟩ := pre
    have zero : count c=0 := by change word c.args 6=0; rwa [v] at empty
    have fail := h.overflow
    rw [zero] at fail; contradiction
  | line =>
    rcases a with ⟨c,first⟩
    obtain ⟨⟨v,_⟩,h⟩ := pre
    have zero : count c=0 := by change word c.args 6=0; rwa [v] at empty
    have le := throughLF_le c c.mem (count c).toNat
    change lineCount c≤(count c).toNat at le
    rw [zero] at le
    exact (h.nonempty (Nat.eq_zero_of_le_zero le)).elim

theorem stdoutEmptyFrame {s ctx o rs} {d : Call}
    (admitted : (stdoutWriter s).pre ctx d.args d.mem)
    (returned : (stdoutWriter s).post ctx o rs) (empty : word d.args 6=0)
    (low : (d.rsp+128#64).toNat+8≤Memory.userLimit) :
    Memory.space o.store=Memory.space d.mem ∧
      memLoad o.store (d.rsp+128#64) 64=memLoad d.mem (d.rsp+128#64) 64 := by
  obtain ⟨_,post,away⟩ := stdoutEmptyFitting admitted returned empty
  exact ⟨post.frame.space,post.frame.load low away⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
