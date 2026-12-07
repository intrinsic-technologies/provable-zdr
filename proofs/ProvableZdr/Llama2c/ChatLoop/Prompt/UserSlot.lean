import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadRange

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

/-- Geometry for a word kept across the public fgets, its nested __uflow
    and reader, and the final copies to the caller's prompt buffer. -/
structure KeepWord (a : Fgets.Prompt) (body : List UInt8) (p : Musl.Stdio.Ptr) : Prop where
  stack : ∀ w∈StackWords.ranges a.caller (Fgets.allSpills a.caller), Apart a.caller.mem p 8 w.1 w.2
  nested : ∀ inner, Fgets.Child a.caller inner → Uflow.Keeps ⟨inner,a.op body⟩ p 8
  output : ∀ w∈outputWrites a.caller body, Apart a.caller.mem p 8 w.1 w.2

theorem keptWord {a : Fgets.Prompt} {body p o rs} (geometry : KeepWord a body p)
    (low : p.toNat+8≤Memory.userLimit) (pre : (Fgets.promptSpec body).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec body).post a o rs) : memLoad o.store p 64=memLoad a.caller.mem p 64 :=
  keptLoad (bits:=64) ⟨geometry.stack,geometry.nested,geometry.output⟩ low pre post

/-- In the first user's call block the machine stores the buffer pointer at
    RSP+16. The repeated-user block reads the same word before its CALL. -/
theorem passedWord {s v m r} (args : ReadArgs s v m r) (user : s≠.system)
    (slot : Musl.Fmt.Region m (word v 4+16) 8) (apart : Apart m (word v 4+16) 8 (word v 4-8) 8) :
    memLoad r.mem (word v 4+16) 64=Fgets.dest r := by
  have view : Memory.space (savedUser s v m)=Memory.space m := by
    cases s with
    | first => exact space_memStore ..
    | system | again => rfl
  have keep := (KeptBytes.store (savedUser s v m) (word v 4-8) s.readPC).load (n:=64) slot.read.1
    (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' view apart)
  rw [args.mem]
  change memLoad (readStore s v m) (word v 4+16) 64=word r.args 7
  rw [args.buffer]
  apply keep.trans
  cases s with
  | system => exact False.elim (user rfl)
  | again => rfl
  | first =>
    exact memLoad_memStore_kernel Img.code m (word v 4+16) (by decide) (by decide) (word v 4+656) slot.write

end ProvableZdr.Llama2c.ChatLoop.Guide
