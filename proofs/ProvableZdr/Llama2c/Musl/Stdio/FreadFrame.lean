import ProvableZdr.Llama2c.Musl.Stdio.FreadDispatch
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileStores

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The words still needed at fread's return after each nested callback. -/
structure LiveFrame (c : Call) (m : KernelData) : Prop where
  exit : Fgets.ExitFrame c m
  read : Readable m (flag c) 4
  unlocked : memLoad m (flag c) 32=0
  unarmed : NoArmedTimer m

structure ApartFrame (c : Call) (m : KernelData) (ranges : List Range) : Prop where
  saved : ∀ i : Slot, i.val≤6 → ∀ w ∈ ranges, Apart m (slot c i) 8 w.1 w.2
  lock : ∀ w ∈ ranges, Apart m (flag c) 4 w.1 w.2

theorem LiveFrame.of_memory {c k m W} (f : LiveFrame c k) (away : ApartFrame c k W)
    (view : Memory.space m=Memory.space k)
    (load : ∀ p n, p.toNat+n/8≤Memory.userLimit → (∀ w ∈ W, Apart k p (n/8) w.1 w.2) → memLoad m p n=memLoad k p n)
    (nt : NoArmedTimer m) : LiveFrame c m := by
  have rd {p n} (r : Readable k p n) : Readable m p n := ⟨r.1,Accessible.of_space' view r.2⟩
  exact ⟨⟨fun i hi => rd (f.exit.read i hi),fun i hi => (load _ 64 (f.exit.read i hi).1 (away.saved i hi)).trans (f.exit.saved i hi),
    f.exit.low⟩,rd f.read,(load _ 32 f.read.1 away.lock).trans f.unlocked,nt⟩

theorem LiveFrame.kept {c k m W} (f : LiveFrame c k) (fr : KeptBytes k m W) (away : ApartFrame c k W) : LiveFrame c m := by
  apply f.of_memory away fr.space (fun _ _ lo h => fr.load lo h)
  obtain ⟨b,eq⟩ := fr.eq; rw [eq]; exact f.unarmed

theorem LiveFrame.callback {c k a o rs} (f : LiveFrame c k) (slot : a.caller.mem=memStore k (childSlot c) dataPC)
    (apart : ApartFrame c k [(childSlot c,8)]) (safe : ApartFrame c a.caller.mem (ReadFile.footprint a.caller a.buf))
    (r : ReadFile.Ready a) (post : ReadFile.Post a o rs) : LiveFrame c o.store := by
  have fr : KeptBytes k a.caller.mem [(childSlot c,8)] := slot ▸ KeptBytes.store _ _ _
  obtain ⟨view,load⟩ := post.memory r
  exact (f.kept fr apart).of_memory safe view load (post.noTimer r)

theorem Buffered.live {c m} (b : Buffered c m) (g : Layout c c.mem) (nt : NoArmedTimer c.mem) : LiveFrame c m := by
  refine ⟨b.exitFrame,b.frame.readable (g.read .flag),b.unlocked,?_⟩
  obtain ⟨back,eq⟩ := b.frame.eq; rw [eq]; exact nt

end ProvableZdr.Llama2c.Musl.Stdio.Fread
