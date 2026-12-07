import ProvableZdr.Llama2c.BuildTokenizer.FreePlan

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86Proofs LinuxUser LinuxUserProofs Mallocng Musl.Stdio

/-- Initial caller bytes and separation at teardown, before either PUSH.
    Object offsets are the same ones written by the builder and encoder. -/
structure InitialArea (p : Plan) : Prop where
  object : Readable p.outer.mem p.obj 544
  table : memLoad p.outer.mem p.obj 64=p.tables.vocab
  scores : memLoad p.outer.mem (p.obj+8) 64=p.tables.scores
  sorted : memLoad p.outer.mem (p.obj+16) 64=p.sorted
  count : memLoad p.outer.mem (p.obj+24) 32=32000
  bank : Readable p.outer.mem p.bank 24
  writeBX : Writable Img.image.code p.outer.mem p.bank 8
  writeBP : Writable Img.image.code p.outer.mem (p.outer.rsp-8) 8
  injective : AllInjective p.outer.mem
  objApart : ∀ r∈[(p.outer.rsp-8,8),(p.bank,8)], Apart p.outer.mem p.obj 544 r.1 r.2
  vocabApart : ∀ r∈[(p.outer.rsp-8,8),(p.bank,8)], Apart p.outer.mem p.tables.vocab 256000 r.1 r.2
  live : p.frame (saves p.outer) p.initial

private theorem inside {m k W addr len} (frame : KeptBytes m k W) (start : Readable m addr len)
    (away : ∀ z∈W, Apart m addr len z.1 z.2) (off bits : Nat) (fit : off+bits/8≤len) (pos : 0<bits/8) :
    field k addr off bits=field m addr off bits := by
  have loc := toNat_add_ofNat start.1 (by omega : off<len)
  have bound := start.1
  exact frame.load (by change (addr+BitVec.ofNat 64 off).toNat+bits/8≤Memory.userLimit; omega)
    (fun z hz => ((away z hz).symm.sub start.1 (by omega) (by omega)).symm)

theorem InitialArea.admits {p} (h : InitialArea p) (a : Allocations p) : EntryRoom p.outer ∧ State p 0 (saves p.outer) p.initial := by
  let m := p.outer.mem
  have fr := savedFrame p.outer
  have table := (FileHeap.allocationAccess a.heap a.records.vocab).1
  have obj (off bits : Nat) (fit : off+bits/8≤544) (pos : 0<bits/8) := inside fr h.object h.objApart off bits fit pos
  have data (i : Nat) (hi : i<32000) := inside fr table h.vocabApart (8*i) 64 (by omega) (by decide)
  have pos : (p.obj+24).toNat=p.obj.toNat+24 := toNat_add_ofNat h.object.1 (by decide : 24<544)
  have bankEnd := h.bank.1
  have b8 : p.bank+8=p.outer.rsp-8 := by unfold Plan.bank; bv_omega
  have b16 : p.bank+16=p.outer.rsp := by unfold Plan.bank; bv_omega
  have step8 : (p.bank+8).toNat=p.bank.toNat+8 := toNat_add_ofNat h.bank.1 (by decide : 8<24)
  have step16 : (p.bank+16).toNat=p.bank.toNat+16 := toNat_add_ofNat h.bank.1 (by decide : 16<24)
  have rd : Readable m (p.obj+24) 4 := h.object.sub (by omega) (by omega)
  have entry : EntryRoom p.outer := ⟨h.writeBP,h.writeBX,rd,h.count,
    fun z hz => ((h.objApart z hz).symm.sub h.object.1 (by change p.obj.toNat≤(p.obj+24).toNat; omega) (by change (p.obj+24).toNat+4≤p.obj.toNat+544; omega)).symm⟩
  let saveBP := KeptBytes.store m (p.outer.rsp-8) (word p.outer.args 5)
  let saveBX := KeptBytes.store (memStore m (p.outer.rsp-8) (word p.outer.args 5)) p.bank (word p.outer.args 3)
  have savedBX : memLoad (saves p.outer) p.bank 64=word p.outer.args 3 :=
    memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ (saveBP.writable h.writeBX)
  have split : Apart m (p.bank+8) 8 p.bank 8 := h.injective.apart (by omega) (by omega) (.inr (by try dsimp only; omega))
  have savedBP : memLoad (saves p.outer) (p.bank+8) 64=word p.outer.args 5 := by
    refine (saveBX.load (by change (p.bank+8).toNat+8≤_; omega) (fun z hz => List.mem_singleton.mp hz ▸ Apart.of_space' saveBP.space split)).trans ?_
    rw [b8]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ h.writeBP
  have ret : memLoad (saves p.outer) (p.bank+16) 64=p.outer.ret := by
    refine (fr.load (by change (p.bank+16).toNat+8≤_; omega) ?_).trans (by rw [b16]; rfl)
    intro z hz; rcases List.mem_cons.mp hz with rfl|last
    · rw [←b8]; exact h.injective.apart (by change (p.bank+16).toNat+8≤Memory.userLimit; omega)
        (by change (p.bank+8).toNat+8≤Memory.userLimit; omega) (.inr (by change (p.bank+8).toNat+8≤(p.bank+16).toNat; omega))
    · obtain rfl := List.mem_singleton.mp last; exact h.injective.apart (by omega) (by change p.bank.toNat+8≤_; omega) (.inr (by change p.bank.toNat+8≤(p.bank+16).toNat; omega))
  have tbl : memLoad (saves p.outer) p.obj 64=p.tables.vocab := by simpa [field] using (obj 0 64 (by decide) (by decide)).trans (by simpa [field] using h.table)
  exact ⟨entry,⟨⟨fr.readable (h.object.sub (by omega) (by omega)),tbl,(obj 8 64 (by decide) (by decide)).trans h.scores,
    (obj 16 64 (by decide) (by decide)).trans h.sorted,(obj 24 32 (by decide) (by decide)).trans h.count,fr.readable h.bank,
    savedBX,savedBP,ret,fun _ => fr.readable table,fun j _ hj => data j hj⟩,rfl,h.live⟩⟩

end ProvableZdr.Llama2c.BuildTokenizer.Free
