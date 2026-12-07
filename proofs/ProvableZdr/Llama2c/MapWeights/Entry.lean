import ProvableZdr.Llama2c.MapWeights.Contract
import ProvableZdr.Llama2c.MapWeights.Prologue

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Img.Fn.memory_map_weights

abbrev scratch (p : Plan) : Range := (p.outer.rsp-1168,1168)
abbrev StackWrites (p : Plan) (m : KernelData) := KeptBytes p.outer.mem m [scratch p]

private theorem part {p : Plan} (ready : Ready p) {k n : Nat} (hk : k≤1168) (hn : n≤k) :
    Within (p.outer.rsp-BitVec.ofNat 64 k,n) (scratch p) := by
  have win := ready.heap.window
  have low := win.low
  change (p.outer.rsp-BitVec.ofNat 64 1168).toNat≤(p.outer.rsp-BitVec.ofNat 64 k).toNat ∧
    (p.outer.rsp-BitVec.ofNat 64 k).toNat+n≤(p.outer.rsp-BitVec.ofNat 64 1168).toNat+1168
  rw [win.base,win.at_ hk]; omega

theorem StackWrites.slot {p m} (ready : Ready p) (h : StackWrites p m) {k n : Nat}
    (hk : k≤1168) (hn : n/8≤k) (v : BitVec n) :
    StackWrites p (memStore m (p.outer.rsp-BitVec.ofNat 64 k) v) := by
  obtain ⟨lo,hi⟩ := part ready hk hn
  exact h.extend (KeptBytes.store ..) (List.mem_singleton_self _) lo hi ready.heap.window.write.1

/-- A stack spill preserves each part of the reader's explicitly protected ranges. -/
theorem StackWrites.load {p m} (ready : Ready p) (h : StackWrites p m) {a : BitVec 64} {bits : Nat}
    (rd : Readable p.outer.mem a (bits/8)) {r} (member : r∈keep p) (sub : Within (a,bits/8) r) :
    memLoad m a bits=memLoad p.outer.mem a bits := by
  apply h.load_disj ready.heap.window.injective rd.1
  intro x hx; obtain rfl := List.mem_singleton.mp hx
  exact ⟨ready.heap.window.write.1,NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ (ready.disjoint r member).2⟩

theorem StackWrites.config {p m} (ready : Ready p) (h : StackWrites p m) {off val : Nat}
    (fields : (off,val)∈([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat×Nat)))
    (fits : off+4≤28) :
    RunState.Field.Has32 m (word p.outer.args 6+BitVec.ofNat 64 off) (BitVec.ofNat 32 val) := by
  have addr := toNat_add_ofNat ready.config.1 (by omega : off<28)
  have rd : Readable p.outer.mem (word p.outer.args 6+BitVec.ofNat 64 off) 4 :=
    ready.config.sub (by rw [addr]; omega) (by rw [addr]; omega)
  have contains : Within (word p.outer.args 6+BitVec.ofNat 64 off,4) (word p.outer.args 6,28) := by
    unfold Within; dsimp only; rw [addr]; omega
  have same := h.load ready (bits:=32) rd (r:=(word p.outer.args 6,28)) (by simp [keep]) contains
  exact ⟨h.readable rd,same.trans (ready.fields off val fields)⟩

theorem savesInScratch {p} (r : Ready p) : StackWrites p (RunState.saved p.outer) := by
  apply (KeptBytes.refl p.outer.mem [scratch p]).absorb (StackWords.save_kept ..)
  intro x hx
  obtain ⟨⟨i,v⟩,hi,rfl⟩ := List.mem_map.mp hx
  have nz : i≠0 := by
    intro e; subst i
    simp [RunState.savedWords] at hi
  have pos : i.val≠0 := fun e => nz (Fin.ext e)
  have small := i.isLt
  have sub := part r (k:=8*i.val) (n:=8) (by omega) (by omega)
  exact ⟨_,List.mem_singleton_self _,sub.1,sub.2,r.heap.window.write.1⟩

theorem localsInScratch {p} (r : Ready p) : StackWrites p (Prologue.locals p.outer) :=
  ((savesInScratch r).slot r (k:=112) (by decide) (by decide) _).slot r (k:=92) (by decide) (by decide) _

/-- Entry to block 1 follows directly from the reader-facing physical precondition. -/
theorem enterBody {p} (r : Ready p) (s : Frames) :
    ∃ w, StepsLe Img.image 12 (block 0 (b0 π) p.outer.args p.outer.mem s)
      (block 1 (b1 π) w (Prologue.locals p.outer) s) ∧ Prologue.Started p.outer w := by
  have win := r.heap.window
  have dim := (savesInScratch r).config r (off:=0) (val:=4096) (by decide) (by decide)
  rw [show word p.outer.args 6+BitVec.ofNat 64 0=word p.outer.args 6 from BitVec.add_zero _] at dim
  exact Prologue.start _ _ (win.room _ rfl rfl (by decide) (by have := r.callerWords; omega)) dim
    (win.writeAt (k:=112) (by decide) (by decide)) (win.writeAt (k:=92) (by decide) (by decide))

end ProvableZdr.Llama2c.MapWeights
