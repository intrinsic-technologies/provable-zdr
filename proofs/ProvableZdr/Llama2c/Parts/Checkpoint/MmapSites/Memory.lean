import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Basic Llama2c.Calls Llama2c.ReadCheckpoint Musl.Stdio
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- The static cells and the portions of the caller stack outside both b20/b21 stores. -/
def PreservedRange (base addr : Ptr) (n : Nat) : Prop :=
  addr.toNat + n ≤ 0x4180ac ∨
    (base.toNat + 8 ≤ addr.toNat ∧
      (addr.toNat + n ≤ base.toNat + 472 ∨ base.toNat + 480 ≤ addr.toNat))

structure MemoryView (base : Ptr) (src dst : KernelData) : Prop where
  read : ∀ {addr n}, Readable src addr n → Readable dst addr n
  load : ∀ {addr bits}, Readable src addr (bits/8) → PreservedRange base addr (bits/8) →
    memLoad dst addr bits = memLoad src addr bits

theorem MemoryView.trans {base k m u} (h : MemoryView base k m) (g : MemoryView base m u) :
    MemoryView base k u := ⟨fun r => g.read (h.read r), fun r p => (g.load (h.read r) p).trans (h.load r p)⟩

theorem MemoryView.timers {base k m} (hist : TimersExpired k m) : MemoryView base k m :=
  ⟨fun r => Exit.readableOfSpace (congrArg (·.getD {}) hist.memory.1) r,
   fun _ _ => Musl.memLoad_of_memory hist.memory.1 hist.memory.2.1 ..⟩

theorem returnView {l c a o rs} (h : MapEntry l c a) (floor : 0x419000+64 ≤ a.caller.rsp.toNat)
    (post : Mmap.MmapFile.timerFileSpec.post a o rs) : MemoryView a.caller.rsp a.caller.mem o.store := by
  have maps := (mmapResultWith h.ready post).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,frame⟩ := post
  refine ⟨fun rd => maps.readable (Basic.Frame.Mapped.of_readable rd).2 rd,?_⟩
  intro addr bits rd protect
  apply frame.toSurvives.load (Basic.Frame.Mapped.of_readable rd)
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · have pos : (a.caller.rsp-64).toNat = a.caller.rsp.toNat-64 := h.frame.window.at_ (k:=64) (by decide)
    have bound := h.frame.window.readAt (k:=64) (n:=64) (by decide) (by decide)
    apply h.frame.window.injective.apart rd.1 bound.1
    change addr.toNat + bits/8 ≤ (a.caller.rsp-64).toNat ∨ (a.caller.rsp-64).toNat+64 ≤ addr.toNat
    rw [pos]
    unfold PreservedRange at protect
    omega
  · obtain rfl := List.mem_singleton.mp hw
    change Apart _ _ _ (Musl.errnoSlot a.caller.mem (word a.caller.args 53)) 4
    rw [h.fs,h.frame.errno]
    apply h.frame.window.injective.apart rd.1 (by decide)
    change addr.toNat + bits/8 ≤ 0x4180ac ∨ 0x4180ac+4 ≤ addr.toNat
    unfold PreservedRange at protect
    omega

theorem storeView {base k ptr} (inj : AllInjective k) (value : Ptr)
    (floor : 0x419000 ≤ base.toNat) (upper : ptr.toNat+8 ≤ Memory.userLimit)
    (where_ : ptr.toNat = base.toNat ∨ ptr.toNat = base.toNat+472) :
    MemoryView base k (memStore k ptr value) := by
  let w := KeptBytes.store k ptr value
  refine ⟨fun rd => w.readable rd,?_⟩
  intro addr bits rd protect
  apply w.load_disj inj rd.1
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨upper,?_⟩
  change addr.toNat+bits/8 ≤ ptr.toNat ∨ ptr.toNat+8 ≤ addr.toNat
  unfold PreservedRange at protect
  omega

theorem MemoryView.exitReads {base k m} (h : MemoryView base k m) (old : ExitReads k) : ExitReads m :=
  ⟨⟨h.read old.fini.1,(h.load old.fini.1 (.inl (by decide))).trans old.fini.2⟩,
   ⟨h.read old.weak.1,(h.load old.weak.1 (.inl (by decide))).trans old.weak.2⟩,
   ⟨h.read old.lock.1,(h.load old.lock.1 (.inl (by decide))).trans old.lock.2⟩,
   h.read old.tid,h.read old.flag⟩

/-- Stack loads for the mapper arguments and transformer fields. -/
theorem MemoryView.stackWord {l c a k} (map : MapEntry l c a) (view : MemoryView a.caller.rsp a.caller.mem k)
    (i bits : Nat) (lo : 8 ≤ i) (hi : i < 488) (end_ : i+bits/8 ≤ 488)
    (away : i+bits/8 ≤ 472 ∨ 480 ≤ i) :
    memLoad k (a.caller.rsp+BitVec.ofNat 64 i) bits = memLoad a.caller.mem (a.caller.rsp+BitVec.ofNat 64 i) bits := by
  apply view.load (map.frame.read hi end_) (.inr ?_)
  rw [map.frame.addr hi]
  omega


theorem MemoryView.config {l c a k} (map : MapEntry l c a) (view : MemoryView a.caller.rsp a.caller.mem k)
    {x y : KernelState} (src : x.external = a.caller.mem) (dst : y.external = k)
    (old : CheckpointConfigAt x (a.caller.rsp+200)) : CheckpointConfigAt y (a.caller.rsp+200) := by
  obtain ⟨rd,words⟩ := old
  refine ⟨dst ▸ view.read (src ▸ rd),?_⟩
  intro off value member
  have wordAt := words _ _ member
  rw [src] at wordAt
  rw [dst]
  have limit : off ≤ 24 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
    omega
  have eqn : a.caller.rsp+200+BitVec.ofNat 64 off = a.caller.rsp+BitVec.ofNat 64 (200+off) := by
    rw [BitVec.add_assoc,BitVec.ofNat_add]; rfl
  rw [eqn] at wordAt ⊢
  exact (view.stackWord map (200+off) 32 (by omega) (by omega) (by omega) (.inl (by omega))).trans wordAt

theorem frameBounds {sp base : Ptr} (stack : base = sp-96)
    (floor : 0x419000+2304 ≤ sp.toNat)
    (high : base.toNat+488 ≤ Memory.userLimit) {depth : Nat} (dlo : 96 ≤ depth) (dhi : depth ≤ 4096) {ptr : Ptr}
    (write : ptr = base ∨ ptr = base+472) :
    ((sp-BitVec.ofNat 64 depth).toNat ≤ ptr.toNat ∧ ptr.toNat+8 ≤ (sp-48).toNat) ∨
    ((sp+104).toNat ≤ ptr.toNat ∧ ptr.toNat+8 ≤ (sp+392).toNat) := by
  have b : base.toNat = sp.toNat-96 := by
    rw [stack,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega))]
    rfl
  rcases write with rfl | rfl
  · left
    rw [rsp_sub_toNat (show depth ≤ sp.toNat by omega),
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ _; omega)),b]
    change sp.toNat-depth ≤ sp.toNat-96 ∧ sp.toNat-96+8 ≤ sp.toNat-48
    omega
  · right
    have addr (n : Nat) (hn : n ≤ 488) : (base+BitVec.ofNat 64 n).toNat = base.toNat+n := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      unfold Memory.userLimit at high
      rw [Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    rw [show sp+104 = base+200 by rw [stack]; bv_omega,show sp+392 = base+488 by rw [stack]; bv_omega]
    change (base+BitVec.ofNat 64 200).toNat ≤ (base+BitVec.ofNat 64 472).toNat ∧
      (base+BitVec.ofNat 64 472).toNat+8 ≤ (base+BitVec.ofNat 64 488).toNat
    rw [addr 200 (by decide),addr 472 (by decide),addr 488 (by decide)]
    omega

end ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites
