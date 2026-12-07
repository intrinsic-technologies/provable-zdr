import ProvableZdr.Mallocng.Public.ColdEntry

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86Proofs LinuxUser LinuxUserProofs
open AllocSlot

/-- The actual outer frames leading from a public allocator entry to a recursive call.
Any later metadata prefix in that callee extends this same sequence of frames. -/
def ParentPrefix (root sc : Nat) (H I : HeapState) : Prop :=
  ∀ {J}, Budget.MetaPrefix sc I J → Budget.MetaPrefix root H J

theorem ParentPrefix.here (sc : Nat) (H : HeapState) : ParentPrefix sc sc H H := fun h => h

theorem ParentPrefix.descend {root sc H I K} (ancestors : ParentPrefix root sc H I)
    (usage : Nat) (overhead : K.dataPages≤I.dataPages+2) (cls : sc<48)
    (half : 16*(sizeClass sc*groupCount sc usage)+16≤2048) :
    ParentPrefix root (parentClass (sizeClass sc*groupCount sc usage)) H K :=
  fun later => ancestors (.nested overhead cls half later)

theorem ParentPrefix.room {c root sc I J m} (ancestors : ParentPrefix root sc c.H I)
    (hp : HeapPre c c.call.args c.call.mem) (grouped : request c<mmapThreshold)
    (localPages : J.dataPages=I.dataPages) (process : m.currentProcess?=c.call.mem.currentProcess?)
    (base : J.dataBase=c.H.dataBase) : DataRoom m J 2 := by
  have admitted := hp.room (request c) rfl (by unfold mmapThreshold at grouped; omega)
  exact Budget.metaRoom (ancestors (.here localPages)) grouped admitted process base

end ProvableZdr.Mallocng.Malloc.Public
