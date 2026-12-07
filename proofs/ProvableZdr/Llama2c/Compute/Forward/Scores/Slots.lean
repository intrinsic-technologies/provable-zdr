import ProvableZdr.Llama2c.Compute.Forward.Scores.Row

namespace ProvableZdr.Llama2c.Compute.Forward.Scores.Slots
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

def slot (sp : BitVec 64) (offset : Nat) := sp+BitVec.ofNat 64 offset
def writes (sp : BitVec 64) : List Range := [(sp+96,8),(sp+104,8),(sp+32,8),(sp+64,8)]

structure Stack (cm : CodeMap) (m : KernelData) (sp : BitVec 64) : Prop where
  read : Readable m sp 168
  write : Writable cm m sp 168
  injective : AllInjective m

def saved (m : KernelData) (sp table index offset row : BitVec 64) :=
  memStore (memStore (memStore (memStore m (sp+96) table) (sp+104) index) (sp+32) offset) (sp+64) row

theorem frame (m : KernelData) (sp table index offset row : BitVec 64) :
    KeptBytes m (saved m sp table index offset row) (writes sp) :=
  (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)

theorem other {cm m n sp} (s : Stack cm m sp) (hs : Memory.space n=Memory.space m) (readOff writeOff bits : Nat)
    (readFit : Fits readOff (bits/8) 168) (writeFit : Fits writeOff 8 168) (val : BitVec 64)
    (apart : readOff+bits/8≤writeOff ∨ writeOff+8≤readOff) :
    memLoad (memStore n (slot sp writeOff) val) (slot sp readOff) bits = memLoad n (slot sp readOff) bits := by
  apply load_store_apart s.injective hs (readFit.read s.read).1 (writeFit.write s.write).1
  have rr := readFit.ending
  have wp := writeFit.ending
  have rp := readFit.positive
  unfold NumDisjoint slot
  dsimp only
  rw [toNat_add_ofNat s.read.1 (by omega : readOff<168),toNat_add_ofNat s.read.1 (by omega : writeOff<168)]
  omega

structure Values (m : KernelData) (sp table index offset row : BitVec 64) : Prop where
  table : memLoad m (sp+96) 64=table
  index : memLoad m (sp+104) 64=index
  query : memLoad m (sp+32) 64=offset
  row : memLoad m (sp+64) 64=row

theorem values {cm m sp} (s : Stack cm m sp) (table index offset row : BitVec 64) :
    Values (saved m sp table index offset row) sp table index offset row := by
  let m1 := memStore m (sp+96) table
  let m2 := memStore m1 (sp+104) index
  let m3 := memStore m2 (sp+32) offset
  have f1 : KeptBytes m m1 [(sp+96,8)] := KeptBytes.store ..
  have f2 := f1.trans (KeptBytes.store m1 (sp+104) index)
  have f3 := f2.trans (KeptBytes.store m2 (sp+32) offset)
  have field (m' : KernelData) (hs : Memory.space m'=Memory.space m) (i j : Nat)
      (fi : Fits i 8 168) (fj : Fits j 8 168) (val : BitVec 64) (d : i+8≤j ∨ j+8≤i) :=
    other s hs i j 64 fi fj val d
  have store (m' : KernelData) (i : Nat) (x : BitVec 64) (wr : Writable cm m' (slot sp i) 8) :=
    memLoad_memStore_kernel cm m' (slot sp i) (by decide) (by decide) x wr
  constructor
  · exact (field m3 f3.space 96 64 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ row (by decide)).trans
      ((field m2 f2.space 96 32 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ offset (by decide)).trans
        ((field m1 f1.space 96 104 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ index (by decide)).trans
          (store m 96 table ((show Fits 96 8 168 from ⟨by decide,by decide⟩).write s.write))))
  · exact (field m3 f3.space 104 64 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ row (by decide)).trans
      ((field m2 f2.space 104 32 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ offset (by decide)).trans
        (store m1 104 index (f1.writable ((show Fits 104 8 168 from ⟨by decide,by decide⟩).write s.write))))
  · exact (field m3 f3.space 32 64 ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ row (by decide)).trans
      (store m2 32 offset (f2.writable ((show Fits 32 8 168 from ⟨by decide,by decide⟩).write s.write)))
  · exact store m3 64 row (f3.writable ((show Fits 64 8 168 from ⟨by decide,by decide⟩).write s.write))

end ProvableZdr.Llama2c.Compute.Forward.Scores.Slots
