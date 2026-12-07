import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader
open Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace AtFopenExtra

private theorem readValue {sp : AddressSpace} {b : BackingStore} {x byte}
    (h : sp.readByte? b .read x=some byte) : Memory.byte sp b x=byte := by
  unfold AddressSpace.readByte? at h
  unfold Memory.byte Memory.location
  cases hit : sp.resolve x with
  | none => simp [hit] at h
  | some cell =>
    obtain ⟨mp,pg,off⟩ := cell
    simp only [hit,Option.map_some] at h ⊢
    change (if mp.permissions.allows .read then some (b.read pg off) else none)=some byte at h
    split at h
    · exact Option.some.inj h
    · contradiction

private theorem readAt {k : KernelData} {p n} (r : Readable k p n) {i : Nat} (hi : i<n) :
    (Memory.space k).readByte? k.backing .read (p.toNat+i)=some (Memory.byte (Memory.space k) k.backing (p.toNat+i)) := by
  obtain ⟨mp,mapping,allowed⟩ := r.2 i hi
  obtain ⟨pg,bk⟩ := Memory.backed_of_page_permissions allowed
  have perm : mp.permissions.allows .read=true := by
    cases mp with
    | mk b perm kind grows state =>
      obtain ⟨r,w,e⟩ := perm
      cases kind <;> cases state <;> cases r <;> cases w <;>
        simp_all [AddressSpace.Mapping.pagePermissions,AddressSpace.Permissions.allows,Machine.Platform.access]
  simp [AddressSpace.readByte?,Memory.byte,Memory.location,AddressSpace.resolve,mapping,bk,perm]

theorem pathBytesOfLoad {m k : KernelData} {p token}
    (old : OpenLookup.PathWord (Memory.space m) m.backing p token)
    (load : memLoad k p 64=memLoad m p 64) (read : Readable k p 8) :
    PathBytes (Memory.space k) k.backing p token := by
  have held (i : Nat) (hi : i<8) : (Memory.space k).readByte? k.backing .read (p.toNat+i)=
      some (Memory.byte (Memory.space m) m.backing (p.toNat+i)) := by
    have eq := memByte_of_memLoad_eq load i (by omega)
    have addr := toNat_add_ofNat read.1 hi
    have limit : (p+BitVec.ofNat 64 i).toNat<Memory.userLimit := by rw [addr]; have := read.1; omega
    rw [memByte_kernel _ _ limit,memByte_kernel _ _ limit,addr] at eq
    exact (readAt read hi).trans (congrArg some eq)
  exact ⟨old.low,by simpa using (held 0 (by decide)).trans (congrArg some (by simpa using readValue old.slash)),
    (held 1 (by decide)).trans (congrArg some (readValue old.name)),(held 2 (by decide)).trans (congrArg some (readValue old.nul))⟩

theorem keptTimers {l ds H} (cut : CutState l .checkpoint ds H)
    {m k k' : KernelData} {ws} (rd : Readable m (reg (atPrefix l ds) .rdi) 8)
    (old : memLoad m (reg (atPrefix l ds) .rdi) 64 =
      memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rdi) 64)
    (unmapped : InodesUnmapped m) (kept : KeptBytes m k ws)
    (timers : TimersExpired k k') (inj : AllInjective m)
    (below : ∀ r ∈ ws, r.1.toNat + r.2 ≤ (reg (atPrefix l ds) .rdi).toNat) :
    ReaderExtra l ds k' := by
  have tm := timers.memory
  have space := (congrArg (·.getD {}) tm.1).trans kept.space
  have read := Musl.Stdio.Exit.readableOfSpace space rd
  have load := (Musl.memLoad_of_memory tm.1 tm.2.1 _ 64).trans
    ((kept.load_disj (n := 64) inj rd.1 (fun r hr => ⟨by have := below r hr; have := rd.1; omega,
      .inr (below r hr)⟩)).trans old)
  obtain ⟨_, hk⟩ := kept.eq
  exact ⟨read, load, pathBytesOfLoad (checkpointPathWord cut.extra cut.kernel.toKernelStore) load read,
    unmapped.of_view space ((expiredFileFrame timers).1.trans (by rw [hk]))⟩

end AtFopenExtra

/-- Establish `ReaderExtra` at the `fopen` entry.

    Proof: `CheckpointSlot` (`cut.extra`) gives `Readable`/`PathWord` at `rdi` and `InodesUnmapped` at `ds0`; `timers` only expires timers, so memory, mappings and the file system are those of `readerEntryStore`, whose stores (pushes, RDX spill, return word) are below `sp0` while the path is at or above `sp0 + 992`. -/
theorem atFopenExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.atFopenExtraType l := by
  intro ds0 H ds y cut _ _ _ _ _ _ timers _ _
  let s := atPrefix l ds0
  let c := checkpointReaderCall s
  have slot : CheckpointSlot l ds0 H s := cut.extra
  have sp : c.rsp = reg s .rsp := (checkpointReaderCall_regs cut).1
  have win := slot.locals.heap.window
  let top := reg s .rsp + 24 + 968
  have eq : c.rsp = top - 992 := by rw [sp]; dsimp [top]; bv_omega
  apply AtFopenExtra.keptTimers cut slot.modelPath.1 rfl slot.inodesUnmapped (entryFrame c) timers win.injective
  intro r hr
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hr
  have bounds : ∀ n ∈ entryOffsets, 8 ≤ n ∧ n ≤ 96 := by decide
  obtain ⟨lo, hi⟩ := bounds n hn
  change (c.rsp - BitVec.ofNat 64 n).toNat + 8 ≤ (reg s .rdi).toNat
  have addr : c.rsp - BitVec.ofNat 64 n = top - BitVec.ofNat 64 (992+n) := by
    rw [eq, BitVec.ofNat_add]; bv_omega
  rw [addr, win.at_ (by omega : 992+n ≤ 32712)]
  have low : 32712 ≤ top.toNat := win.low
  have high : top.toNat ≤ (reg s .rdi).toNat := slot.modelPath.2.2.2.2.1
  change top.toNat - (992+n) + 8 ≤ (reg s .rdi).toNat
  omega

end ProvableZdr.Llama2c.Parts.Checkpoint
