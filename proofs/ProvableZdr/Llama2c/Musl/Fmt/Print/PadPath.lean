import ProvableZdr.Llama2c.Musl.Fmt.Print.PadExit
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

attribute [local irreducible] X86Proofs.memStore

abbrev padBase (c : Call) := c.rsp-304#64

structure PadEntry (c : Call) : Prop where
  room : Region c.mem (padBase c) 312
  char : word c.args 6=48
  precision : word c.args 2=1
  length : word c.args 1=0
  read : Readable c.mem (word c.args 7) 4
  clear : memLoad c.mem (word c.args 7) 32 &&& 32#32=0
  apart : Apart c.mem (word c.args 7) 4 (padBase c) 304

theorem filledFoot {c : Call} {B} (fr : Region c.mem B 312) :
    KeptBytes c.mem (padFilled c B) [(B,304)] := by
  have scratch : Region c.mem B 304 := by simpa using fr.sub 0 304 (by decide) (by decide)
  unfold padFilled padFillLink
  kept_chain scratch

theorem PadWriterChild.footprint {c : Call} {B d} (child : PadWriterChild c B d)
    (fr : Region c.mem B 312) : KeptBytes c.mem d.mem [(B,304)] := by
  rw [child.mem]
  have sub : Region c.mem B 304 := by simpa using fr.sub 0 304 (by decide) (by decide)
  exact sub.keptStore0 (filledFoot fr) (by simp) _ (by decide)

theorem padWritePath (c : Call) (h : PadEntry c) :
    ∃ d : Call, PadWriterChild c (padBase c) d ∧ ∀ u,
      Thread.enterFn image "__fwritex" d.args d.mem [padWriterFrame]=some u →
        StepsLe image 49 (padAt 0 Fn.pad_part_0.b0 c.args c.mem) u := by
  have sp : c.rsp=padBase c+304#64 := by unfold padBase; bv_omega
  obtain ⟨w,first,regs⟩ := padFill c h.room sp h.char h.precision h.length
  have foot := filledFoot h.room
  have flag := foot.load (n:=32) h.read.1 (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact h.apart)
  obtain ⟨d,child,tail_⟩ := padWrite h.room regs (foot.readable h.read) (by rw [flag]; exact h.clear)
  exact ⟨d,child,fun u ent => first.trans (tail_ u ent)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
