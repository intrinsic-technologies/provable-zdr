import ProvableZdr.Mallocng.AllocSlot.InitRun
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range)
set_option maxRecDepth 8192

/-- The full write list for the common initialization and the take of slot zero. -/
def initWrites (g : Meta) : List Range :=
  [(usageAddr g.sc,8), (g.addr+16,8), (g.addr+24,4), (g.addr+28,4), (g.group,8),
   (g.group+8,1), (g.addr+32,2), (g.addr+24,4)]

theorem groupInit_kept (m : KernelData) (g : Meta) : KeptBytes m (groupInitOutput m g) (initWrites g) :=
  (((KeptBytes.store m _ _).trans (KeptBytes.store _ (g.addr+16) g.group)).trans
    (maskStore_kept _ g)).trans (takeNewStore_kept _ g)

private theorem readAtStore {m m' : KernelData} {p : BitVec 64} {n : Nat} {v : BitVec n}
    (same : Memory.space m' = Memory.space m) (byteWidth : n % 8 = 0) (size : n ≤ 128)
    (w : Writable image.code m p (n/8)) : memLoad (memStore m' p v) p n = v :=
  memLoad_memStore_kernel image.code _ _ byteWidth size _ ⟨w.1, ProvableZdr.Llama2c.Accessible.of_space' same w.2.1,
    fun b hb => ProvableZdr.Llama2c.Apart.of_space' same (w.2.2 b hb)⟩

/-- Values after all eight stores. The first two links still hold their incoming
values. The page-count bits above the two-byte store come from the backing path. -/
structure InitReads (m : KernelData) (g : Meta) : Prop where
  prev : memLoad (groupInitOutput m g) g.addr 64 = memLoad m g.addr 64
  next : memLoad (groupInitOutput m g) (g.addr+8) 64 = memLoad m (g.addr+8) 64
  group : memLoad (groupInitOutput m g) (g.addr+16) 64 = g.group
  avail : memLoad (groupInitOutput m g) (g.addr+24) 32 = g.avail-1
  freed : memLoad (groupInitOutput m g) (g.addr+28) 32 = g.freed
  back : memLoad (groupInitOutput m g) g.group 64 = g.addr
  active : memLoad (groupInitOutput m g) (g.group+8) 8 = g.activeByte
  flags : memLoad (groupInitOutput m g) (g.addr+32) 16 = g.word.setWidth 16
  pages : memLoad (groupInitOutput m g) (g.addr+34) 48 = memLoad m (g.addr+34) 48
  usage : memLoad (groupInitOutput m g) (usageAddr g.sc) 64 =
    memLoad m (usageAddr g.sc) 64 + BitVec.ofNat 64 (g.lastIdx+1)

theorem groupInit_reads {m g} (a : InitArea m g) (inj : AllInjective m)
    (uw : Writable image.code m (usageAddr g.sc) 8)
    (metaUsage : NumDisjoint (g.addr,40) (usageAddr g.sc,8))
    (groupUsage : NumDisjoint (g.group,9) (usageAddr g.sc,8)) : InitReads m g := by
  have ml := a.metaR.1
  have gl := a.groupR.1
  have ul := uw.1
  have apart := a.separate
  simp only [NumDisjoint] at apart metaUsage groupUsage
  have metaOff (off : Nat) (ok : off ≤ 40) : (g.addr+BitVec.ofNat 64 off).toNat = g.addr.toNat+off :=
    toNat_add_small (by unfold Memory.userLimit at ml; omega)
  have d8 : (g.addr+8).toNat = g.addr.toNat+8 := metaOff 8 (by decide)
  have d16 : (g.addr+16).toNat = g.addr.toNat+16 := metaOff 16 (by decide)
  have d24 : (g.addr+24).toNat = g.addr.toNat+24 := metaOff 24 (by decide)
  have d28 : (g.addr+28).toNat = g.addr.toNat+28 := metaOff 28 (by decide)
  have d32 : (g.addr+32).toNat = g.addr.toNat+32 := metaOff 32 (by decide)
  have d34 : (g.addr+34).toNat = g.addr.toNat+34 := metaOff 34 (by decide)
  have g8 : (g.group+8).toNat = g.group.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at gl; omega)
  have w16 := (a.metaRW 16 8 (by decide)).2
  have w24 := (a.metaRW 24 4 (by decide)).2
  have w28 := (a.metaRW 28 4 (by decide)).2
  have w32 := (a.metaRW 32 2 (by decide)).2
  have w0 : Writable image.code m g.group 8 := a.groupW.sub (by omega) (by omega)
  have w8 := (a.groupRW 8 1 (by decide)).2
  constructor <;>
    simp (disch := first | assumption | rfl | (solve | simp only [space_memStore]) | (solve | simp only [NumDisjoint]; omega) | omega)
      only [groupInitOutput,initGroupStore,maskStore,takeNewStore,
        ProvableZdr.Llama2c.load_store_apart inj,readAtStore (m:=m)]

end ProvableZdr.Mallocng.AllocSlot
