import ProvableZdr.Llama2c.BuildTokenizer.BuildCloseKept

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls Calls.Tokenizer

/-- A write in the caller's foreign stack window preserves every live
    allocation, including the completed pieces and their array entries. -/
theorem mainAllocationsStack {E H tp R below above m k W}
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp R below above) (inv : HeapInv E m H) (win : Window m R below above)
    (fr : KeptBytes m k W) (inside : ∀ x∈W, InWindow R below above x) : BytesKept m k H.allocs := by
  rintro ⟨p,n⟩ own i hi
  change i<n at hi
  have rd : Readable m p n := (FileHeap.allocationAccess inv own).1
  have bound := rd.1
  have gap := alloc_foreign inv own layout.stackForeign
  have addr := toNat_add_ofNat rd.1 hi
  have one : Within (p+BitVec.ofNat 64 i,1) (p,n) := by
    change p.toNat≤(p+BitVec.ofNat 64 i).toNat ∧ (p+BitVec.ofNat 64 i).toNat+1≤p.toNat+n; rw [addr]; omega
  apply fr.bytes _ (by change (p+BitVec.ofNat 64 i).toNat<Memory.userLimit; rw [addr]; omega)
  intro x hx
  have sub := HeapHere.within win (inside x hx)
  obtain ⟨j,low,fit,at_⟩ := inside x hx
  exact win.injective.apart (by rw [addr]; omega) (at_ ▸ (win.readAt low fit).1) (NumDisjoint.within one sub gap)

theorem mainRecordsAfterClose {e d t count tid o rs H'} (room : CloseRoom e d)
    (layout : Llama2c.ReadCheckpoint.StdioLayout e.env e.tp d.rsp e.below e.above)
    (old : Records t e.heap d.mem count) (release : Fclose.FreeAt (e.context d).toContext tid o rs H')
    (view : Fclose.FreeView (e.context d).toContext o.store H') : Records t H' o.store count := by
  have inv := room.geometry.heap.here.inv
  have fp := room.geometry.heap.owned
  have survivor {p n} (own : (p,n)∈e.heap.allocs) (pos : 0<n) (size : n≠allocationBytes) : (p,n)∈H'.allocs := by
    apply (view.owns p n).mpr
    refine ⟨own,?_⟩
    intro equal
    have gap := apartMembers (Calloc.allocs_disjoint inv) own fp (fun eq => size (congrArg Prod.snd eq))
    change p.toNat+n≤(Fclose.fp d).toNat ∨ (Fclose.fp d).toNat+allocationBytes≤p.toNat at gap
    change p=Fclose.fp d at equal; rw [equal] at gap
    have positive : 0<allocationBytes := by decide
    omega
  have same : Records t H' d.mem count := by
    refine ⟨old.bound,survivor old.vocab (by decide) (by decide),survivor old.scores (by decide) (by decide),?_,old.distinct⟩
    intro i hi
    have entry := old.entries i hi
    have small := (recordBytes (Nat.lt_of_lt_of_le hi old.bound)).2
    have lim : (piece i).length+1≠allocationBytes := by change _≠1264; omega
    exact ⟨survivor entry.owned (by omega) lim,entry.string,entry.score⟩
  exact same.acrossHeap view.heap (fun _ h => h) (fun ⟨_,_⟩ own => closePayload room release view own layout)

theorem MainClose.records {e caller v m keep w tid o rs H' t} (h : MainClose e caller v m keep)
    (args : CloseArgs v w) (old : Records t e.heap m 32000)
    (release : Fclose.FreeAt ((mainCloseEnv e caller).context (closeCtx v w m)).toContext tid o rs H')
    (view : Fclose.FreeView ((mainCloseEnv e caller).context (closeCtx v w m)).toContext o.store H') :
    Records t H' o.store 32000 := by
  obtain ⟨layout,room⟩ := h.layoutRoom args
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [h.stack]; bv_omega
  have within_ (x : Range) (mem : x∈[(slot v,8)]) : InWindow caller.rsp 32712 56 x := by
    obtain rfl := List.mem_singleton.mp mem; exact ⟨1056,by decide,by change 8≤1056+56; decide,guard⟩
  have frame := KeptBytes.store m (slot v) (0x4044db#64)
  have payload := mainAllocationsStack h.layout h.heap.inv h.heap.window frame within_
  exact mainRecordsAfterClose room layout (old.acrossHeap (h.heap.kept frame within_).inv (fun _ hx => hx) payload) release view

end ProvableZdr.Llama2c.BuildTokenizer.Build
