import ProvableZdr.Llama2c.Compute.Forward.Scores.Prepare

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open WeightedSum (cursor)

structure Buffers (cm : CodeMap) (v : Regs) (m : KernelData) (head pos : Nat) : Prop where
  groups : memLoad m (word v 4+44) 32=32
  stride : memLoad m (word v 4+16) 64=4096
  query : Readable m (firstQuery v m) 512
  keys : Readable m (firstKey v m head) (16384*pos+512)
  read : Readable m (headRow v m head) (4*(pos+1))
  write : Writable cm m (headRow v m head) (4*(pos+1))
  apart : Apart m (headRow v m head) (4*(pos+1)) (word v 4) 168

/-- The four setup stores make the selected query, key and score slice
    available to the full time loop with its actual block 51 registers. -/
theorem input {cm v w m n head pos} (p : Setup cm v m head pos) (b : Buffers cm v m head pos)
    (r : Prepared v w m n head pos) (f : KeptBytes m n (Slots.writes (word v 4))) : Inputs cm w n pos := by
  have field (off bits : Nat) (fit : Fits off (bits/8) 168) (away : Slots.untouched off (bits/8)=true) :=
    Slots.unchanged p.addr.stack f fit away
  refine ⟨p.addr.posLt,?_,?_,r.width,r.divisor,MxcsrMasked.of_saved r.controls (Rope.maskedControl p.controls),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r.sp]; simpa using f.readable ((⟨by decide,by decide⟩ : Fits 0 48 168).read p.addr.stack.read)
  · rw [r.sp]; exact (field 44 32 ⟨by decide,by decide⟩ (by decide)).trans b.groups
  · rw [r.query]; exact f.readable b.query
  · rw [r.key]; exact f.readable b.keys
  · rw [r.sp]; exact (field 40 32 ⟨by decide,by decide⟩ (by decide)).trans p.limit
  · rw [r.sp]; exact (field 16 64 ⟨by decide,by decide⟩ (by decide)).trans b.stride
  · rw [r.score,r.stop]
  · rw [r.score]; exact f.writable b.write
  · rw [r.score,r.sp]; exact Apart.of_space' f.space (b.apart.sub p.addr.stack.read.1 (by omega) (by omega))

end ProvableZdr.Llama2c.Compute.Forward.Scores
