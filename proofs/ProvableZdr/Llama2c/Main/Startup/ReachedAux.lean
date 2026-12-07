import ProvableZdr.Llama2c.Main.Startup.HeapWindow

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Mallocng

variable {s c o rs d} (h : Input s c) (init : Initialized s c o rs) (main : MainInput s o d)
include h init main

/-- An entire word at or above the launch stack pointer survives the TLS
    initializer, the constructor and the hardware call to main. -/
theorem MainInput.stackWord {a : BitVec 64} (above : (Boot.initialRsp s).toNat ≤ a.toNat)
    (low : a.toNat+8 ≤ Memory.userLimit) : memLoad d.mem a 64 = memLoad c.mem a 64 := by
  obtain ⟨n,xs,early,late⟩ := main.memory
  let raw := Boot.initialRsp s
  have space := (congrArg (fun x => x.getD {}) early.memory.1).trans init.frame.1
  have win : Constructor.Window raw n := ⟨h.stack.ofSpace space,h.injective.of_space space,h.high,
    by have := h.tables.range; dsimp only [raw]; omega⟩
  rw [memLoad_of_memory late.memory.1 late.memory.2.1]
  refine ((Constructor.Window.writes xs).load_disj win.inj low ?_).trans (outsideWord h init early a low (.inr above))
  intro r member
  have end_ := (win.bounds member).2
  exact ⟨Nat.le_trans end_ win.top,Or.inr (Nat.le_trans end_ above)⟩

/-- The first allocator sees the original auxv witness. Both the vector
    and all AT_RANDOM reads are above the launch stack pointer. -/
theorem MainInput.coldAuxv {tid input launch} (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) :
    let p := memLoad d.mem libcAuxvAddr 64
    Readable d.mem libcAuxvAddr 8 ∧ c.aux.length≤64 ∧ (Boot.initialRsp s).toNat≤p.toNat ∧
      AuxvAt d.mem p c.aux ∧ ∀ e∈c.aux, e.1=25 →
        (Boot.initialRsp s).toNat≤(BitVec.ofNat 64 e.2+8).toNat ∧ Readable d.mem (BitVec.ofNat 64 e.2+8) 8 := by
  let raw := Boot.initialRsp s
  let vector := auxp raw
  have av : c.auxv = vector := by
    rw [InitLibcCall.auxv,h.envs,h.envp]; change raw+112+8=raw+120; bv_omega
  have ptr : memLoad d.mem libcAuxvAddr 64 = vector :=
    (main.afterInit h init (by decide)).trans (init.globals.auxv.trans av)
  have sp := main.space h init
  have rd {a n} (before : Readable c.mem a n) : Readable d.mem a n :=
    ⟨before.1,Accessible.of_space' (sp.trans h.memory.space.symm) before.2⟩
  have static := ((Musl.Stdio.LaunchImage.dataAtLaunch load).access libcAuxvAddr 8 (by decide) (by decide)).1
  have count := h.tables.count
  have range := h.tables.range
  have base : vector.toNat = raw.toNat+120 := toNat_add_ofNat range (by decide : 120<464)
  have vec : AuxvAt c.mem vector c.aux := h.tables.vector
  have bound := vec.1.1
  have same (j : Nat) (end_ : j+8 ≤ 16*c.aux.length+8) :
      memLoad d.mem (vector+BitVec.ofNat 64 j) 64 = memLoad c.mem (vector+BitVec.ofNat 64 j) 64 := by
    have pos := toNat_add_ofNat bound (show j<16*c.aux.length+8 by omega)
    exact main.stackWord h init (by change raw.toNat ≤ _; omega) (by omega)
  dsimp only
  rw [ptr]
  refine ⟨⟨static.1,Accessible.of_space' sp static.2⟩,by omega,by change raw.toNat≤_; omega,⟨rd vec.1,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨nz,k,v,key,value⟩ := vec.2.1 i hi
    exact ⟨nz,k,v,(same _ (by omega)).trans key,(same _ (by omega)).trans value⟩
  · exact (same _ (by omega)).trans vec.2.2
  · intro e he key
    obtain ⟨above,read⟩ := h.tables.random e he key
    exact ⟨above,rd read⟩

/-- The first call's stack scratch ends below the original vector and every
    random word. The libc pointer cell is in the linked writable image. -/
theorem MainInput.auxvIn {tid input launch} (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid)
    (w : Range) (afterData : 0x419000 ≤ w.1.toNat) (below : w.1.toNat+w.2 ≤ (Boot.initialRsp s).toNat) :
    AuxvIn w d.mem := by
  obtain ⟨rd,count,above,vec,random⟩ := main.coldAuxv h init load
  exact ⟨rd,.inl (Nat.le_trans (by decide) afterData),c.aux,count,vec,.inr (Nat.le_trans below above),
    fun e he tag => ⟨(random e he tag).2,.inr (Nat.le_trans below (random e he tag).1)⟩⟩

/-- At the first heap call the pointer cell, vector and random words miss the
    whole malloc context, errno and the private stack. The launch heap is empty. -/
theorem MainInput.coldAuxvRanges {tid input launch} (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid)
    (w : Range) (afterData : 0x419000≤w.1.toNat) (below : w.1.toNat+w.2≤(Boot.initialRsp s).toNat) :
    AuxvOutside (auxvRanges w 0x418078 (emptyHeap (spaceDataPages (Memory.space s.external)))) d.mem := by
  obtain ⟨rd,count,above,vec,random⟩ := main.coldAuxv h init load
  refine ⟨rd,c.aux,count,vec,fun e he tag => (random e he tag).2,?_⟩
  intro r member
  change r∈[w,(errnoAddr 0x418078,4),(ctxAddr,ctxSize)] at member
  have high : 0x419000≤(Boot.initialRsp s).toNat := Nat.le_trans afterData (by omega)
  have placed : NumDisjoint (libcAuxvAddr,8) r ∧ r.1.toNat+r.2≤(Boot.initialRsp s).toNat := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact ⟨.inl (Nat.le_trans (by decide) afterData),below⟩
    · exact ⟨.inl (by decide),Nat.le_trans (by decide) high⟩
    · exact ⟨.inl (by decide),Nat.le_trans (by decide) high⟩
  exact ⟨placed.1,.inr (Nat.le_trans placed.2 above),
    fun e he tag => .inr (Nat.le_trans placed.2 (random e he tag).1)⟩

end ProvableZdr.Llama2c.Main.Startup
