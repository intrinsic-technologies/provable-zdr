import ProvableZdr.Llama2c.Launch.Foreign.Segments
import LinuxUserProofs.Musl.InitTls

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
set_option maxRecDepth 12000

/-- The six records consumed by musl, in ELF order. -/
def phdrs : List Phdr := [
  ⟨0x400040,1,0x400000,0x190,0x190,0x1000⟩,
  ⟨0x400078,1,0x401000,0x11056,0x11056,0x1000⟩,
  ⟨0x4000b0,1,0x413000,0x2de8,0x2de8,0x1000⟩,
  ⟨0x4000e8,1,0x416fa0,0x378,0x1220,0x1000⟩,
  ⟨0x400120,0x6474e551,0,0,0,0x10⟩,
  ⟨0x400158,0x6474e552,0x416fa0,0x60,0x60,1⟩]

private noncomputable abbrev bits (q : Phdr) (offset : Nat) := Mallocng.romLoad (q.addr.toNat+offset) 64
private theorem values : ∀ i : Fin phdrs.length, let q := phdrs[i]
    q.addr=0x400040+BitVec.ofNat 64 i.val*56 ∧ 0x400040≤q.addr.toNat ∧ q.addr.toNat+56≤0x400190 ∧
    Mallocng.romLoad q.addr.toNat 32=q.type ∧ bits q 16=q.vaddr ∧ bits q 32=q.filesz ∧
    bits q 40=q.memsz ∧ bits q 48=q.align := by decide +kernel

/-- The words in the header PT_LOAD which the TLS scan can read. -/
structure HeaderData (m : KernelData) : Prop where
  read : ∀ (a : BitVec 64) (n : Nat), 0x400000≤a.toNat → a.toNat+n≤0x400190 → Readable m a n
  load : ∀ (a : BitVec 64) (bits : Nat), 0x400000≤a.toNat → a.toNat+bits/8≤0x400190 →
    memLoad m a bits=Mallocng.romLoad a.toNat bits

theorem headersAtLaunch {s tid launch input}
    (h : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) : HeaderData s.external := by
  refine ⟨fun _ _ lo hi => (Launch.Foreign.headerAtLaunch h lo hi).1,?_⟩
  intro a bits lo hi
  have bytes := (Launch.Foreign.headerAtLaunch h lo hi).2
  unfold memLoad Mallocng.romLoad
  generalize e : List.range (bits/8)=xs
  have within (i : Nat) (mem : i∈xs) : i<bits/8 := List.mem_range.mp (e ▸ mem)
  clear e
  generalize (0 : BitVec bits)=acc
  induction xs generalizing acc with
  | nil => simp only [List.foldl_nil]
  | cons i rest ih =>
    simp only [List.foldl_cons,bytes i (within i (.head _))]
    exact ih (fun j hj => within j (.tail _ hj)) _

theorem HeaderData.afterWrites {m n W} (h : HeaderData m) (inj : AllInjective m) (fr : KeptBytes m n W)
    (above : ∀ r∈W, 0x400190≤r.1.toNat ∧ r.1.toNat+r.2≤Memory.userLimit) : HeaderData n := by
  refine ⟨fun a k lo hi => fr.readable (h.read a k lo hi),?_⟩
  intro a len lo hi
  exact (fr.load_disj inj (h.read a (len/8) lo hi).1 fun r hr =>
    ⟨(above r hr).2,Or.inl (Nat.le_trans hi (above r hr).1)⟩).trans (h.load a len lo hi)

theorem HeaderData.phdrsAt {m} (h : HeaderData m) : PhdrsAt m 0x400040 56 phdrs := by
  intro i hi
  let q := phdrs[i]
  obtain ⟨a,lo,upper,ty,v,fs,ms,al⟩ := values ⟨i,hi⟩
  change 0x400040≤q.addr.toNat at lo
  change q.addr.toNat+56≤0x400190 at upper
  have low : q.addr.toNat+56≤Memory.userLimit := by unfold Memory.userLimit; omega
  have field (k : Nat) (end_ : k+8≤56) : memLoad m (q.addr+BitVec.ofNat 64 k) 64=bits q k := by
    have ad := toNat_add_ofNat low (show k<56 by omega)
    rw [h.load _ 64 (by omega) (by change _+8≤_; omega),ad]
  exact ⟨a,h.read q.addr 56 (by omega) upper,(h.load q.addr 32 (by omega) (by change _+4≤_; omega)).trans ty,
    (field 16 (by decide)).trans v,(field 32 (by decide)).trans fs,(field 40 (by decide)).trans ms,
    (field 48 (by decide)).trans al⟩

/-- No header defines a TLS module or changes the default thread stack size. -/
theorem scanHeaders (phdr dynamic : BitVec 64) (stack : BitVec 32) :
    scanPhdrs phdr dynamic stack phdrs=(0,none,stack) := by
  simp [scanPhdrs,scanPhdr,phdrs,PT_PHDR,Elf.PT_DYNAMIC,Elf.PT_TLS,Elf.PT_GNU_STACK]

end ProvableZdr.Llama2c.Main.Startup
