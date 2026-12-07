import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Reads
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint Mallocng

/-- A read into a low local preserves every disjoint upper-frame cell. -/
theorem readLocalLoad {c initial inode pages body pos o rs}
    (it : TimerItem c 488 initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs)
    {off bits : Nat} (bound : off + bits/8 ≤ 488) (start : off < 488)
    (apart : NumDisjoint (c.rsp + BitVec.ofNat 64 off, bits/8)
      (Fread.dst c, (Fread.size c).toNat)) :
    memLoad o.store (c.rsp + BitVec.ofNat 64 off) bits =
      memLoad c.mem (c.rsp + BitVec.ofNat 64 off) bits := by
  let win := it.room.window
  have addr := toNat_add_ofNat win.high (i:=off) start
  have base : (c.rsp-2208).toNat = c.rsp.toNat-2208 := win.base
  have low := win.low
  have sub : Within (c.rsp + BitVec.ofNat 64 off,bits/8) (windowRange c.rsp 2208 488) := by
    change (c.rsp-2208).toNat ≤ _ ∧ _ ≤ (c.rsp-2208).toNat + (2208+488)
    rw [addr,base]; omega
  have rd := win.read.sub sub.1 sub.2
  apply (it.frameAtReturn post).load (Basic.Frame.Mapped.of_readable rd)
  intro r hr
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · apply win.injective.apart rd.1 (win.readAt (k:=256) (n:=256) (by decide) (by decide)).1
    right; change (c.rsp-256).toNat+256 ≤ _
    rw [show (c.rsp-256).toNat = c.rsp.toNat-256 from win.at_ (k:=256) (by decide),addr]; omega
  · exact win.injective.apart rd.1 it.room.allocated.1
      (NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ it.room.offStack.symm)
  · exact win.injective.apart rd.1 it.room.destWrite.1 apart
  · apply win.injective.apart rd.1 it.state.tls.errnoWrite.1
    rcases it.state.tls.errnoOut.2 with lo|hi
    · right; change (Musl.errnoSlotOf c.args c.mem).toNat+4 ≤ _
      change (Musl.errnoSlotOf c.args c.mem).toNat+4 ≤ c.rsp.toNat-2208 at lo
      rw [addr]; omega
    · left; change _ ≤ (Musl.errnoSlotOf c.args c.mem).toNat
      change c.rsp.toNat+488 ≤ (Musl.errnoSlotOf c.args c.mem).toNat at hi
      rw [addr]; omega

theorem pushLocalLoad {c initial inode pages body pos o rs k}
    (it : TimerItem c 488 initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs)
    (push : KeptBytes o.store k [(c.rsp,8)]) {off bits : Nat}
    (above : 8 ≤ off) (bound : off + bits/8 ≤ 488) (start : off < 488) :
    memLoad k (c.rsp + BitVec.ofNat 64 off) bits =
      memLoad o.store (c.rsp + BitVec.ofNat 64 off) bits := by
  have win := it.room.window
  have addr := toNat_add_ofNat win.high (i:=off) start
  have top := win.high
  apply push.load_disj (win.injective.of_space (it.returnedState post).view) (by rw [addr]; omega)
  intro r member; obtain rfl := List.mem_singleton.mp member
  exact ⟨by change c.rsp.toNat + 8 ≤ _; omega, .inr (by change c.rsp.toNat+8 ≤ _; rw [addr]; omega)⟩

theorem configAfterLocal {c initial inode pages body pos o rs k}
    (it : TimerItem c 488 initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs)
    (push : KeptBytes o.store k [(c.rsp,8)])
    (low : (Fread.dst c).toNat + (Fread.size c).toNat ≤ c.rsp.toNat + 200)
    {s t : KernelState} (before : s.external = c.mem) (after_ : t.external = k)
    (cfg : CheckpointConfigAt s (c.rsp+200)) : CheckpointConfigAt t (c.rsp+200) := by
  obtain ⟨rd,fields⟩ := cfg
  rw [before] at rd
  refine ⟨after_ ▸ Musl.Stdio.Exit.readableOfSpace (push.space.trans (it.returnedState post).view) rd,?_⟩
  intro off val member
  have fits : ∀ p ∈ ([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat × Nat)), p.1 + 4 ≤ 28 := by decide
  have fit := fits _ member
  have field := fields off val member
  rw [before] at field
  have add : c.rsp+200+BitVec.ofNat 64 off = c.rsp+BitVec.ofNat 64 (200+off) := by rw [BitVec.ofNat_add,←BitVec.add_assoc]; rfl
  rw [after_,add,pushLocalLoad it post push (by omega) (by change 200+off+4 ≤ 488; omega) (by omega),
    readLocalLoad it post (by change 200+off+4 ≤ 488; omega) (by omega) (.inr (by
      change (Fread.dst c).toNat + (Fread.size c).toNat ≤ (c.rsp + BitVec.ofNat 64 (200+off)).toNat
      rw [toNat_add_ofNat it.room.window.high (by omega)]; omega)),←add]
  exact field

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
