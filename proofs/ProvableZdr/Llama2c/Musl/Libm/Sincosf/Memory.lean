import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Libm.Sincosf
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

def slot (c : Call) (d : Nat) := c.rsp - BitVec.ofNat 64 d
def sinOut (c : Call) := word c.args 7
def cosOut (c : Call) := word c.args 6

/-- The callee area includes the pushes made by the short remainder helper.
The four registers saved by sincosf occupy the next 32 bytes. -/
def scratch (c : Call) : List Range := [(slot c 96, 64), (sinOut c, 4), (cosOut c, 4)]
def savedRegs (c : Call) : List Range := [(slot c 8, 8), (slot c 16, 8), (slot c 24, 8), (slot c 32, 8)]

structure MemPre (code : CodeMap) (c : Call) : Prop where
  ret : c.Returnable
  stackLo : 96 ≤ c.rsp.toNat
  stackRead : Readable c.mem (slot c 96) 104
  stackWrite : Writable code c.mem (slot c 96) 96
  sinWrite : Writable code c.mem (sinOut c) 4
  cosWrite : Writable code c.mem (cosOut c) 4
  sinSep : NumDisjoint (slot c 96, 104) (sinOut c, 4)
  cosSep : NumDisjoint (slot c 96, 104) (cosOut c, 4)
  inj : AllInjective c.mem

theorem MemPre.slotNat {cm c} (p : MemPre cm c) {d : Nat} (hd : d ≤ 96) :
    (slot c d).toNat = c.rsp.toNat - d := rsp_sub_toNat (Nat.le_trans hd p.stackLo)

theorem MemPre.rstack {cm c} (p : MemPre cm c) {d n : Nat} (lo : d ≤ 96) (hi : n ≤ d + 8) :
    Readable c.mem (slot c d) n := by
  have low := p.stackLo
  apply p.stackRead.sub <;> rw [p.slotNat lo, p.slotNat (Nat.le_refl 96)] <;> omega

theorem MemPre.wstack {cm c} (p : MemPre cm c) {d n : Nat} (lo : d ≤ 96) (hi : n ≤ d) :
    Writable cm c.mem (slot c d) n := by
  have low := p.stackLo
  apply p.stackWrite.sub <;> rw [p.slotNat lo, p.slotNat (Nat.le_refl 96)] <;> omega

theorem MemPre.stackApart {cm c} (p : MemPre cm c) {d e n k : Nat}
    (hd : d ≤ 96) (he : e ≤ 96) (hn : n ≤ d + 8) (hk : k ≤ e + 8) (disj : e + n ≤ d ∨ d + k ≤ e) :
    Apart c.mem (slot c d) n (slot c e) k := by
  apply p.inj.apart (p.rstack hd hn).1 (p.rstack he hk).1
  change (slot c d).toNat + n ≤ (slot c e).toNat ∨ (slot c e).toNat + k ≤ (slot c d).toNat
  rw [p.slotNat hd, p.slotNat he]
  have low := p.stackLo
  omega

theorem MemPre.protected {cm c} (p : MemPre cm c) {d : Nat} (hd : d ≤ 32)
    (w : Range) (hw : w ∈ scratch c) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (slot c d, 8) w := by
  have low := p.stackLo
  have ds := p.slotNat (d := d) (by omega)
  have bottom := p.slotNat (Nat.le_refl 96)
  have shp (a : BitVec 64) (sep : NumDisjoint (slot c 96,104) (a,4)) : NumDisjoint (slot c d,8) (a,4) := by
    change (slot c 96).toNat + 104 ≤ a.toNat ∨ a.toNat + 4 ≤ (slot c 96).toNat at sep
    change (slot c d).toNat + 8 ≤ a.toNat ∨ a.toNat + 4 ≤ (slot c d).toNat
    omega
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · refine ⟨(p.rstack (d := 96) (n := 64) (by decide) (by decide)).1, Or.inr ?_⟩
    change (slot c 96).toNat + 64 ≤ (slot c d).toNat
    omega
  · exact ⟨p.sinWrite.1, shp _ p.sinSep⟩
  · exact ⟨p.cosWrite.1, shp _ p.cosSep⟩

def mem14 (c : Call) := memStore c.mem (slot c 8) (word c.args 14)
def mem12 (c : Call) := memStore (mem14 c) (slot c 16) (word c.args 12)
def memBP (c : Call) := memStore (mem12 c) (slot c 24) (word c.args 5)
def pushed (c : Call) := memStore (memBP c) (slot c 32) (word c.args 3)

theorem pushedFrame (c : Call) : KeptBytes c.mem (pushed c) (savedRegs c) :=
  (((KeptBytes.store c.mem (slot c 8) (word c.args 14)).trans
    (KeptBytes.store (mem14 c) (slot c 16) (word c.args 12))).trans
    (KeptBytes.store (mem12 c) (slot c 24) (word c.args 5))).trans
    (KeptBytes.store (memBP c) (slot c 32) (word c.args 3))

abbrev BodyMem (c : Call) (m : KernelData) := KeptBytes (pushed c) m (scratch c)

theorem BodyMem.total {c m} (h : BodyMem c m) :
    KeptBytes c.mem m (savedRegs c ++ scratch c) := (pushedFrame c).trans h

theorem BodyMem.storeSlot {cm c m d n} (p : MemPre cm c) (h : BodyMem c m)
    (x : BitVec n) (dlo : d ≤ 96) (dhi : 32 + n / 8 ≤ d) :
    BodyMem c (memStore m (slot c d) x) := by
  have low := p.stackLo
  apply h.extend (KeptBytes.store m (slot c d) x) (a := slot c 96) (n := 64) (by simp [scratch])
  · rw [p.slotNat dlo, p.slotNat (Nat.le_refl 96)]; omega
  · rw [p.slotNat dlo, p.slotNat (Nat.le_refl 96)]; omega
  · exact (p.rstack (d := 96) (n := 64) (by decide) (by decide)).1

theorem BodyMem.storeSin {cm c m} (p : MemPre cm c) (h : BodyMem c m) (x : BitVec 32) :
    BodyMem c (memStore m (sinOut c) x) :=
  h.extend (KeptBytes.store ..) (a := sinOut c) (n := 4) (by simp [scratch]) (by omega) (by omega) p.sinWrite.1

theorem BodyMem.storeCos {cm c m} (p : MemPre cm c) (h : BodyMem c m) (x : BitVec 32) :
    BodyMem c (memStore m (cosOut c) x) :=
  h.extend (KeptBytes.store ..) (a := cosOut c) (n := 4) (by simp [scratch]) (by omega) (by omega) p.cosWrite.1

theorem BodyMem.readSaved {cm c m d} (p : MemPre cm c) (h : BodyMem c m) (hd : d ≤ 32) :
    memLoad m (slot c d) 64 = memLoad (pushed c) (slot c d) 64 :=
  h.load_disj (p.inj.of_space (pushedFrame c).space)
    (p.rstack (d := d) (n := 8) (by omega) (by omega)).1 (p.protected hd)

private theorem MemPre.readOther {cm c m} (p : MemPre cm c)
    (hs : Memory.space m = Memory.space c.mem) {d e : Nat}
    (hd : d ≤ 32) (he : e ≤ 32) (disj : e + 8 ≤ d ∨ d + 8 ≤ e) (x : BitVec 64) :
    memLoad (memStore m (slot c e) x) (slot c d) 64 = memLoad m (slot c d) 64 :=
  memLoad_memStore_apart_kernel m x (p.rstack (d := d) (n := 8) (by omega) (by omega)).1
    (Apart.of_space' hs (p.stackApart (by omega) (by omega) (by omega) (by omega) disj))

private theorem MemPre.readOwn {cm c m} (p : MemPre cm c)
    (hs : Memory.space m = Memory.space c.mem) {d : Nat} (hd : d ≤ 32) (lo : 8 ≤ d) (x : BitVec 64) :
    memLoad (memStore m (slot c d) x) (slot c d) 64 = x := by
  have w := p.wstack (d := d) (n := 8) (by omega) lo
  apply memLoad_memStore_kernel cm _ _ (by decide) (by decide)
  simpa only [Writable, Apart, Accessible, hs] using w

theorem BodyMem.load32 {cm c m} (p : MemPre cm c) (h : BodyMem c m) :
    memLoad m (slot c 32) 64 = word c.args 3 := by
  rw [h.readSaved p (by decide)]
  unfold pushed
  exact p.readOwn (m := memBP c) (by simp only [memBP, mem12, mem14, space_memStore]) (by decide) (by decide) _

theorem BodyMem.load24 {cm c m} (p : MemPre cm c) (h : BodyMem c m) :
    memLoad m (slot c 24) 64 = word c.args 5 := by
  rw [h.readSaved p (by decide)]
  unfold pushed
  rw [p.readOther (m := memBP c) (by simp only [memBP, mem12, mem14, space_memStore]) (d := 24) (e := 32) (by decide) (by decide) (by decide) _]
  unfold memBP
  exact p.readOwn (m := mem12 c) (by simp only [mem12, mem14, space_memStore]) (by decide) (by decide) _

theorem BodyMem.load16 {cm c m} (p : MemPre cm c) (h : BodyMem c m) :
    memLoad m (slot c 16) 64 = word c.args 12 := by
  rw [h.readSaved p (by decide)]
  unfold pushed
  rw [p.readOther (m := memBP c) (by simp only [memBP, mem12, mem14, space_memStore]) (d := 16) (e := 32) (by decide) (by decide) (by decide) _]
  unfold memBP
  rw [p.readOther (m := mem12 c) (by simp only [mem12, mem14, space_memStore]) (d := 16) (e := 24) (by decide) (by decide) (by decide) _]
  unfold mem12
  exact p.readOwn (m := mem14 c) (by simp only [mem14, space_memStore]) (by decide) (by decide) _

theorem BodyMem.load8 {cm c m} (p : MemPre cm c) (h : BodyMem c m) :
    memLoad m (slot c 8) 64 = word c.args 14 := by
  rw [h.readSaved p (by decide)]
  unfold pushed
  rw [p.readOther (m := memBP c) (by simp only [memBP, mem12, mem14, space_memStore]) (d := 8) (e := 32) (by decide) (by decide) (by decide) _]
  unfold memBP
  rw [p.readOther (m := mem12 c) (by simp only [mem12, mem14, space_memStore]) (d := 8) (e := 24) (by decide) (by decide) (by decide) _]
  unfold mem12
  rw [p.readOther (m := mem14 c) (by simp only [mem14, space_memStore]) (d := 8) (e := 16) (by decide) (by decide) (by decide) _]
  unfold mem14
  exact p.readOwn (m := c.mem) rfl (by decide) (by decide) _

theorem BodyMem.load0 {cm c m} (p : MemPre cm c) (h : BodyMem c m) :
    memLoad m (slot c 0) 64 = c.ret := by
  rw [h.readSaved p (by decide)]
  unfold pushed
  rw [p.readOther (m := memBP c) (by simp only [memBP, mem12, mem14, space_memStore]) (d := 0) (e := 32) (by decide) (by decide) (by decide) _]
  unfold memBP
  rw [p.readOther (m := mem12 c) (by simp only [mem12, mem14, space_memStore]) (d := 0) (e := 24) (by decide) (by decide) (by decide) _]
  unfold mem12
  rw [p.readOther (m := mem14 c) (by simp only [mem14, space_memStore]) (d := 0) (e := 16) (by decide) (by decide) (by decide) _]
  unfold mem14
  rw [p.readOther (m := c.mem) rfl (d := 0) (e := 8) (by decide) (by decide) (by decide) _]
  simp [slot, Call.ret]

end ProvableZdr.Llama2c.Musl.Libm.Sincosf
