import ProvableZdr.Llama2c.Main.Cleanup.TransformerAdmission

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng Llama2c.RunState Llama2c.Calls

set_option maxRecDepth 8192

/-- Grow the inner free's keep list with the linked caller's stack slots.
    The surrounding HeapHere already supplies the window and heap separation. -/
theorem bankHere {l H s base m keep} (res : Resources l s base)
    (old : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56) (tailCall : Bool) :
    HeapHere (heapEnv l) H 0x418078 (protectedRanges base tailCall keep) m (base+968) 32712 56 := by
  have inside (r) (hr : r∈saved base tailCall) :
      InWindow (base+968) 32712 56 r ∧ r.2=8 := by
    have cases_ : r=(base-16,8) ∨ r=(base-8,8) := by
      cases tailCall with
      | false => simpa [saved] using hr
      | true => exact .inr (by simpa [saved] using hr)
    rcases cases_ with rfl|rfl
    · exact ⟨⟨984,by decide,by change 8≤984+56; decide,by change base-16=base+968-984; bv_omega⟩,rfl⟩
    · exact ⟨⟨976,by decide,by change 8≤976+56; decide,by change base-8=base+968-976; bv_omega⟩,rfl⟩
  refine { old with keepOff := ?_, keepMapped := ?_ }
  · intro r hr
    rcases List.mem_append.mp hr with bank|prior
    · obtain ⟨slot,size⟩ := inside r bank
      have off := HeapHere.offWindow old.stackOff old.window slot
      have lo := (HeapHere.within old.window slot).1
      change ((base+968)-BitVec.ofNat 64 32712).toNat≤r.1.toNat at lo
      rw [old.window.base] at lo
      have same : keepRange r=r := Prod.ext rfl (Nat.max_eq_right (by omega))
      exact ⟨fun g present => by rw [same]; exact (off.regions g present).symm,off.ctx.symm,
        .inr (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4≤0x419000)
          (Nat.le_trans res.stackBase lo))⟩
    · exact old.keepOff r prior
  · intro r hr
    rcases List.mem_append.mp hr with bank|prior
    · obtain ⟨⟨k,room,hi,pos⟩,size⟩ := inside r bank
      rw [Nat.max_eq_right (by omega : 1≤r.2),pos]
      exact old.window.readAt room hi
    · exact old.keepMapped r prior

/-- The two possible stack writes in a release block are precisely the RBX
    spill at entry and the inner CALL's return address. -/
theorem ordinalHeap {l H base m v keep} {k : Free.Owner} {i : Nat}
    (old : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56)
    (spill : i=0 → word v 4-8=base-16) (call : Free.pushSP i v=base-24) :
    HeapHere (heapEnv l) H 0x418078 keep (k.pushed i v m) (base+968) 32712 56 := by
  apply old.kept (Free.pushedFrame k i v m)
  intro r member
  rcases List.mem_append.mp member with first|second
  · split at first
    next zero =>
      obtain rfl := List.mem_singleton.mp first
      exact ⟨984,by decide,by change 8≤984+56; decide,(spill zero).trans (by change base-16=base+968-984; bv_omega)⟩
    next => cases first
  · obtain rfl := List.mem_singleton.mp second
    exact ⟨992,by decide,by change 8≤992+56; decide,call.trans (by change base-24=base+968-992; bv_omega)⟩

/-- Both linked mandatory release loops discharge the callee precondition at
    the actual RDI, RSP, pushed word and store passed by Free.game. -/
theorem ordinalPre {l H s base m v w keep} {k : Free.Owner} {i : Nat}
    (res : Resources l s base) (old : HeapHere (heapEnv l) H 0x418078 keep m (base+968) 32712 56)
    (site : i<k.calls) (room : Free.Room k i v m) (args : Free.Args k i v m w)
    (spill : i=0 → word v 4-8=base-16) (call : Free.pushSP i v=base-24)
    (fs : word v 53=0x418078) (df : v[22].get 1=0)
    (owned : let p:=memLoad (Free.saved i v m) (k.addr i v) 64
             p=0 ∨ ∃ n, (p,n)∈H.allocs)
    (clear : ∀ r∈keep, NumDisjoint r (base+968-BitVec.ofNat 64 (992+freeScratch),freeScratch)) :
    let d : Call := ⟨w,k.pushed i v m⟩
    Free.callee.pre ⟨d,heapEnv l,H,0x418078,protectedRanges base false keep⟩ d.args d.mem := by
  let d : Call := ⟨w,k.pushed i v m⟩
  have heap := ordinalHeap (bankHere res old false) spill call (k:=k)
  have sp : d.rsp=base+968-992 := args.sp.trans (call.trans (by bv_omega))
  have write : Writable Img.code (Free.saved i v m) (Free.pushSP i v) 8 := by
    by_cases first : i=0
    · subst i; exact (KeptBytes.store ..).writable room.push
    · rw [Free.saved,ite_eq_right first]; exact room.push
  have guard : d.ret=k.pc i := by
    change memLoad (memStore _ (Free.pushSP i v) (k.pc i)) (word w 4) 64=_
    rw [args.sp]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ write
  have cap : i<16 := by cases k <;> simp only [Free.Owner.calls] at site <;> omega
  have low : (k.pc i).toNat<Memory.userLimit := by
    cases k <;> unfold Free.Owner.pc <;> dsimp only <;> change (BitVec.ofNat 64 (_+9*i)).toNat<0x800000000000 <;>
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega
  exact innerFree (d:=d) res false heap sp
    ⟨sp ▸ heap.window.readAt (k:=992) (by decide) (by decide),guard ▸ low⟩
    ((congrArg (Value.get 64) (args.kept.get 53 (by decide) (by decide))).trans fs)
    ((congrArg (Value.get 1) (args.kept.get 22 (by decide) (by decide))).trans df)
    (args.ptr ▸ owned) (scratchProtected old.window false clear)

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
