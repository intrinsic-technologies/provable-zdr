import ProvableZdr.Llama2c.BuildTokenizer.BuildBeforeOpen
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- The actual tokenizer object is on the caller's stack and separate from
    the read-only segment and the fopen return-word push. -/
structure Layout (m : KernelData) (p guard : BitVec 64) : Prop where
  object : Writable Img.image.code m p 544
  injective : AllInjective m
  rom : NumDisjoint (p,544) (0x4134b0,512)
  guardLow : guard.toNat+8≤Memory.userLimit
  guardObject : NumDisjoint (p,544) (guard,8)

theorem Layout.kept {m k p guard W} (g : Layout m p guard) (f : KeptBytes m k W) : Layout k p guard :=
  ⟨f.writable g.object,g.injective.of_space f.space,g.rom,g.guardLow,g.guardObject⟩

private theorem srcNat (i : Nat) (hi : i<32) : (rom i).toNat=0x4134b0+16*i :=
  Nat.mod_eq_of_lt (by omega)

theorem Layout.destinationNat {m p guard i} (g : Layout m p guard) (hi : i<32) :
    (dest p i).toNat=p.toNat+(32+16*i) :=
  toNat_add_ofNat g.object.1 (by omega : 32+16*i<544)

def Sources (m : KernelData) : Prop := ∀ i<32, memLoad m (rom i) 128=romLoad (0x4134b0+16*i) 128

theorem sources {m} (r : RodataAtLaunch m) : Sources m := by
  intro i hi
  have x := srcNat i hi
  exact x ▸ r.load _ _ (by rw [x]; omega) (by rw [x]; change 0x4134b0+16*i+16≤0x415de8; omega)

private theorem sourcesKept {m k p guard W} (g : Layout m p guard) (src : Sources m)
    (fr : KeptBytes m k W) (inside : ∀ x∈W, Within x (p,544)) : Sources k := by
  intro i hi
  have a := srcNat i hi
  have low : (rom i).toNat+16≤Memory.userLimit := by rw [a]; change _≤0x800000000000; omega
  apply (fr.load low ?_).trans (src i hi)
  intro w hw
  have sub := inside w hw
  apply g.injective.apart low (Nat.le_trans sub.2 g.object.1)
  exact NumDisjoint.within (show Within (rom i,16) (0x4134b0,512) from ⟨by change 0x4134b0≤(rom i).toNat; omega,
    by change (rom i).toNat+16≤0x4134b0+512; omega⟩) sub g.rom.symm

def Prefix (m : KernelData) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i<n, memLoad m (dest p i) 128=romLoad (0x4134b0+16*i) 128

private theorem keepPrefix {m k p guard n W} (g : Layout m p guard) (h : Prefix m p n) (cap : n≤32)
    (fr : KeptBytes m k W) (away : ∀ i<n, ∀ w∈W, w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint (dest p i,16) w) : Prefix k p n := by
  intro i hi
  have addr := g.destinationNat (by omega : i<32)
  have low : (dest p i).toNat+16≤Memory.userLimit := by have bound := g.object.1; rw [addr]; omega
  exact (fr.load low (fun w hw => g.injective.apart low (away i hi w hw).1 (away i hi w hw).2)).trans (h i hi)

private theorem vector {m p guard n} (g : Layout m p guard) (h : Prefix m p n) (src : Sources m)
    (inside : n<32) {value : BitVec 128} (loaded : value=romLoad (0x4134b0+16*n) 128) :
    let k := memStore m (dest p n) value
    Prefix k p (n+1) ∧ Sources k := by
  have addr := g.destinationNat inside
  have sub : Within (dest p n,16) (p,544) := ⟨by change p.toNat≤(dest p n).toNat; omega,by change (dest p n).toNat+16≤p.toNat+544; omega⟩
  have fr := KeptBytes.store m (dest p n) value
  have old := keepPrefix g h (by omega) fr (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    have earlier := g.destinationNat (by omega : i<32)
    exact ⟨Nat.le_trans sub.2 g.object.1,.inl (show (dest p i).toNat+16≤(dest p n).toNat by omega)⟩)
  refine ⟨fun i hi => ?_,sourcesKept g src fr (fun w hw => (List.mem_singleton.mp hw) ▸ sub)⟩
  by_cases same : i=n
  · subst i
    rw [memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ (g.object.sub sub.1 sub.2)]
    exact loaded
  · exact old i (by omega)

/-- Every remaining copy reads the unchanged embedded vector and writes
    the next nonoverlapping 16-byte slot. -/
theorem copyPrefix {m p guard i} (g : Layout m p guard) (h : Prefix m p i) (src : Sources m)
    (n : Nat) (bound : i+n≤32) : Prefix (copy p i n m) p (i+n) ∧ Sources (copy p i n m) := by
  induction n generalizing m i with
  | zero => exact ⟨h,src⟩
  | succ n ih =>
    have ⟨cur,rom⟩ := vector g h src (by omega) (src i (by omega))
    have next := ih (g.kept (KeptBytes.store _ _ _)) cur rom (by omega)
    simpa only [copy,show i+1+n=i+(n+1) by omega] using next

/-- Scalar pointer-field writes in the first 24 bytes preserve the ROM
    and all vectors already written starting at object+32. -/
theorem lowStore {m p guard n off bits} (g : Layout m p guard) (h : Prefix m p n) (src : Sources m)
    (cap : n≤32) (lower : off+bits/8≤32) (value : BitVec bits) :
    let k := memStore m (p+BitVec.ofNat 64 off) value
    Prefix k p n ∧ Sources k := by
  have addr := toNat_add_ofNat g.object.1 (by omega : off<544)
  have sub : Within (p+BitVec.ofNat 64 off,bits/8) (p,544) := ⟨by change p.toNat≤(p+BitVec.ofNat 64 off).toNat; omega,by change (p+BitVec.ofNat 64 off).toNat+bits/8≤p.toNat+544; omega⟩
  have fr := KeptBytes.store m (p+BitVec.ofNat 64 off) value
  refine ⟨keepPrefix g h cap fr ?_,sourcesKept g src fr (fun w hw => (List.mem_singleton.mp hw) ▸ sub)⟩
  intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
  have at_ := g.destinationNat (by omega : i<32)
  exact ⟨Nat.le_trans sub.2 g.object.1,.inr (show (p+BitVec.ofNat 64 off).toNat+bits/8≤(dest p i).toNat by omega)⟩


theorem initialPrefix (v : Regs) (m : KernelData) {guard}
    (g : Layout m (word v 5) guard) (src : Sources m) : Prefix (initial v m) (word v 5) 5 ∧ Sources (initial v m) := by
  let p := word v 5
  let a := memStore m (p+8) (word v 0)
  let b := memStore a (dest p 0) (memLoad m (rom 0) 128)
  let c := memStore b (p+16) (0:BitVec 64)
  have empty : Prefix m p 0 := by intro i hi; omega
  have ⟨h0,s0⟩ := lowStore (off:=8) g empty src (by decide) (by decide) (word v 0)
  have ga : Layout a p guard := g.kept (KeptBytes.store _ _ _)
  have ⟨h1,s1⟩ := vector ga h0 s0 (by decide) (src 0 (by decide))
  have gb : Layout b p guard := ga.kept (KeptBytes.store _ _ _)
  have ⟨hs,ss⟩ := lowStore (off:=16) gb h1 s1 (by decide) (by decide) (0:BitVec 64)
  have gc : Layout c p guard := gb.kept (KeptBytes.store _ _ _)
  have ⟨h2,s2⟩ := vector gc hs ss (by decide) (s1 1 (by decide))
  exact copyPrefix (gc.kept (KeptBytes.store _ _ _)) h2 s2 3 (by decide)

/-- All 32 vectors are present in the actual store passed to fopen, including
    the two loads interleaved with the initial pointer stores. -/
theorem openedPrefix (v : Regs) (m : KernelData) (g : Layout m (word v 5) (slot v)) (src : Sources m) :
    Prefix (openedMem v m) (word v 5) 32 := by
  let p := word v 5
  obtain ⟨h5,r5⟩ := initialPrefix v m g src
  have g5 := g.kept (initialFrame v m)
  obtain ⟨h12,r12⟩ := copyPrefix g5 h5 r5 7 (by decide)
  have g12 := g5.kept (copyFrame p 5 7 _)
  obtain ⟨h19,r19⟩ := copyPrefix g12 h12 r12 7 (by decide)
  have g19 := g12.kept (copyFrame p 12 7 _)
  obtain ⟨h26,r26⟩ := copyPrefix g19 h19 r19 7 (by decide)
  have g26 := g19.kept (copyFrame p 19 7 _)
  obtain ⟨h32,_⟩ := copyPrefix g26 h26 r26 6 (by decide)
  have g32 := g26.kept (copyFrame p 26 6 _)
  apply keepPrefix g32 h32 (by decide) (KeptBytes.store _ (slot v) (0x404402:BitVec 64))
  intro i hi w hw
  obtain rfl := List.mem_singleton.mp hw
  have at_ := g.destinationNat hi
  exact ⟨g.guardLow,NumDisjoint.within (show Within (dest p i,16) (p,544) from
    ⟨by change p.toNat≤(dest p i).toNat; dsimp only [p] at *; omega,
     by change (dest p i).toNat+16≤p.toNat+544; dsimp only [p] at *; omega⟩)
    (show Within (slot v,8) (slot v,8) from ⟨Nat.le_refl _,Nat.le_refl _⟩) g.guardObject⟩

private theorem romPair : ∀ x : Fin 256,
    let val := romLoad (0x4134b0+16*(x.val/8)) 128
    storedByte val (2*(x.val % 8))=UInt8.ofNat x.val ∧ storedByte val (2*(x.val % 8)+1)=0 := by
  decide +kernel

/-- The two loads used by decode select the original byte and its NUL
    terminator from the vector written by build_tokenizer. -/
theorem Prefix.byte {m p} (h : Prefix m p 32) (x : UInt8) :
    let q := p+BitVec.ofNat 64 (2*x.toNat)+32
    memLoad m q 8=x.toBitVec ∧ memLoad m (q+1) 8=0 := by
  let n := x.toNat
  have nb : n<256 := x.toNat_lt
  let j := n/8
  let k := 2*(n % 8)
  have hi : j<32 := by dsimp [j]; omega
  have pair := romPair ⟨n,nb⟩
  have load := h j hi
  have addr : dest p j+BitVec.ofNat 64 k=p+BitVec.ofNat 64 (2*n)+32 := by
    change p+BitVec.ofNat 64 (32+16*j)+BitVec.ofNat 64 k = p+BitVec.ofNat 64 (2*n)+BitVec.ofNat 64 32
    rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.add_assoc,←BitVec.ofNat_add]
    congr 2
    dsimp [j,k]; omega
  have next : dest p j+BitVec.ofNat 64 (k+1)=p+BitVec.ofNat 64 (2*n)+32+1 := by rw [BitVec.ofNat_add,←BitVec.add_assoc,addr]; rfl
  have both (i : Nat) (inside : i<16) : memLoad m (dest p j+BitVec.ofNat 64 i) 8 = (storedByte (romLoad (0x4134b0+16*j) 128) i).toBitVec := by
    rw [←load,storedByte_memLoad m _ i inside]
    simp [memLoad]
  change memLoad m (p+BitVec.ofNat 64 (2*n)+32) 8=_ ∧ memLoad m (p+BitVec.ofNat 64 (2*n)+32+1) 8=_
  rw [←next,←addr,both k (by dsimp [k]; omega),both (k+1) (by dsimp [k]; omega)]
  exact ⟨congrArg UInt8.toBitVec (by simpa [n,j,k] using pair.1),congrArg UInt8.toBitVec pair.2⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build.BytePieces
