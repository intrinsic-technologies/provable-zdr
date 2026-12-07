import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenStepDischarged
import ProvableZdr.Mallocng.Calloc.LiveBytes

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls Llama2c.BuildTokenizer.Machine

private theorem spillsIn {R : Ptr} {d n : Nat} (c : Call)
    (sp : c.rsp = R - BitVec.ofNat 64 d) (fits : d + 8*n ≤ 32712)
    (xs : List (Fin (n+1) × Ptr)) :
    ∀ x ∈ StackWords.ranges c xs, InWindow R 32712 56 x := by
  intro x hx
  obtain ⟨⟨i,val⟩, _, rfl⟩ := List.mem_map.mp hx
  refine ⟨d + 8*i.val, by have := i.isLt; omega, by dsimp; omega, ?_⟩
  change c.rsp - BitVec.ofNat 64 (8*i.val) = _
  rw [sp, BitVec.sub_sub, BitVec.ofNat_add]

/-- All writes before the nested malloc lie in the caller's stack window.
    The intervening open syscall and timer steps preserve its memory view. -/
private theorem mallocEntryAgree {a : Fopen.Context} {tid ev v m inner R}
    (win : Window a.caller.mem R 32712 56)
    (sp : a.caller.rsp = R - 1056)
    (reply : Fopen.TimerReply a tid ev (Fopen.fd a.token) m)
    (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    Agree a.caller.mem (OpenEntry.callMem inner true) R 32712 56 := by
  have req := Agree.of_kept win (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem)
    (spillsIn (d := 1056) _ sp (by decide) _)
  obtain ⟨start, times, before⟩ := reply.before
  obtain ⟨k, ret, after_⟩ := reply.result
  have view := Fopen.memory ret
  have b := before.memory (before.current.symm.trans reply.current)
  have f := after_.memory (view.1.trans reply.current)
  have same : Fopen.ReplyMemory a.caller m :=
    ⟨f.1.trans (view.2.2.2.2.2.trans (b.1.trans times.memory.1)),
     f.2.trans (view.2.2.2.1.trans (b.2.trans times.memory.2.1))⟩
  have g : Agree a.caller.mem m R 32712 56 := req.trans
    ⟨congrArg (·.getD {}) same.space, fun p n _ => Musl.memLoad_of_memory same.space same.backing p n⟩
  have s6 : StackWords.slot a.caller (6 : Fopen.Slot) = R - 1104 := by
    change a.caller.rsp - 48 = _; rw [sp]; bv_omega
  have s5 : word v 4 - 8 = R - 1104 := by
    have h : word v 4 = a.caller.rsp - 40 := saved.sp
    rw [h, sp]; bv_omega
  have entered := g.trans (Agree.of_kept (g.window win) child.frame (by
    intro x hx
    simp only [Fopen.childWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨1104, by decide, by dsimp only; decide, s5⟩
    · exact ⟨1104, by decide, by dsimp only; decide, s6⟩))
  exact entered.trans (Agree.of_kept (entered.window win) (Fdopen.prefixFrame inner)
    (spillsIn (d := 1104) inner (child.sp.trans s6) (by decide) _))

private theorem finishWrites {a : Fopen.Context} {inner : Call} {alloc nominal : Fopen.Out}
    {H R} (fin : Fdopen.Finished (a.wrap inner) alloc H nominal)
    (old : a.old = 0) (innerSp : inner.rsp = R - 1104)
    (allocSp : word alloc.values 4 = R - 1144)
    (bound : (word nominal.values 0).toNat + allocationBytes ≤ Memory.userLimit) :
    ∃ ws, KeptBytes alloc.store nominal.store ws ∧ ∀ x ∈ ws,
      InWindow R 32712 56 x ∨ x = (ListAdd.head,8) ∨ Within x (word nominal.values 0,allocationBytes) := by
  let fp := word nominal.values 0
  obtain ⟨ws, fr, kinds⟩ := fin.frame
  refine ⟨ws, fr, fun x hx => ?_⟩
  rcases kinds x hx with (rfl | ⟨j,rfl⟩) | ins
  · exact .inr (.inr ⟨Nat.le_refl _, by change fp.toNat + 232 ≤ fp.toNat + 1264; omega⟩)
  · left
    refine ⟨1144 + 8*j.val, by have := j.isLt; omega, by dsimp; omega, ?_⟩
    unfold StackWords.slot Call.rsp
    rw [allocSp, BitVec.sub_sub, BitVec.ofNat_add]; rfl
  · change x ∈ Fdopen.insertRanges inner fp a.old at ins
    have cs : Fdopen.childSlot inner = R - 1152 := by
      change inner.rsp - 48 = _; rw [innerSp]; bv_omega
    simp only [Fdopen.insertRanges, old, ite_true, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, cs] at ins
    rcases ins with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨1152, by decide, by dsimp only; decide, rfl⟩
    · exact .inl ⟨1160, by decide, by dsimp only; decide, by dsimp; bv_omega⟩
    · exact .inl ⟨1168, by decide, by dsimp only; decide, by dsimp; bv_omega⟩
    · exact .inl ⟨1184, by decide, by dsimp only; decide, by dsimp; bv_omega⟩
    · exact .inr (.inl rfl)
    · right; right
      change fp.toNat ≤ (fp + BitVec.ofNat 64 112).toNat ∧
        (fp + BitVec.ofNat 64 112).toNat + 8 ≤ fp.toNat + 1264
      have pos := toNat_add_ofNat (a := fp) bound (by decide : 112 < allocationBytes)
      rw [pos]; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- Memory transport across the successful native fopen activation. -/
theorem fopenMemory : FopenMemory := by
  intro l entry H₀ ds J y v w k tables a out rs e shape _ready original zero imageFacts post opened
  let R := reg (atPrefix l entry) .rsp + 8 + 968
  have win : Window y.machine.external R 32712 56 := e.frame.heap.window
  have sp : a.caller.rsp = R - 1056 := by rw [shape.rsp]; dsimp [R]; bv_omega
  have cm : a.caller.mem = y.machine.external := congrArg Call.mem shape.caller
  obtain ⟨_, _, _, _, _, _, _, success, _⟩ :=
    openPostCore (y1 := y) [] e shape (by simp) post
  have v4 : word v 4 = reg (atPrefix l entry) .rsp - 72 := by
    have h : a.caller.rsp = Llama2c.BuildTokenizer.Build.slot v := by rw [shape.caller]; exact e.args.stack
    change a.caller.rsp = word v 4 - 8 at h
    rw [shape.rsp] at h; bv_omega
  have queues := (success opened).2.pristine.source.trans
    (stdioAndPristineOnY e v4 shape.obj).2.source.symm
  cases post.2.2 with
  | denied => exact (opened (by assumption)).elim
  | failed => exact (opened (by assumption)).elim
  | @opened ev m v' inner mid log reply saved child returned nz valEq expiry =>
    obtain ⟨nominal, actual, fdTimers, sameMid⟩ := returned
    obtain ⟨H', z, alloc, A, _, fail | fin⟩ := actual.allocation
    · exact (nz (by rw [sameMid]; exact fail.1)).elim
    let hc := (a.wrap inner).heap z
    let fp := word nominal.values 0
    have agree : Agree y.machine.external hc.call.mem R 32712 56 := by
      rw [← cm]; exact mallocEntryAgree (cm ▸ win) sp reply saved child
    have innerSp : inner.rsp = R - 1104 := by
      rw [child.sp]; change a.caller.rsp - 48 = _; rw [sp]; bv_omega
    have hsp : hc.call.rsp = R - 1152 := by
      have h : hc.call.rsp = Fdopen.childSlot inner := A.live.stack
      rw [h]; change inner.rsp - 48 = _; rw [innerSp]; bv_omega
    have allocSp : word alloc.values 4 = R - 1144 := by rw [A.heap.returns.2.1]; change hc.call.rsp + 8 = _; rw [hsp]; bv_omega
    have inv : HeapInv hc.E y.machine.external hc.H := by
      change HeapInv a.E _ a.H; rw [shape.env, shape.heap]; exact e.frame.heap.inv
    have bound := (FileHeap.allocationAccess A.heap.inv fin.owned).1.1
    obtain ⟨ws, fr, kinds⟩ := finishWrites fin shape.old innerSp allocSp bound
    have finalSpace := (timersSpaceEq expiry).trans ((timersSpaceEq fdTimers).trans fr.space)
    have self (x : Range) : Within x x := ⟨Nat.le_refl _, Nat.le_refl _⟩
    have carry (p : Ptr) (lim : p.toNat + 1 ≤ Memory.userLimit)
        (sGap : NumDisjoint (p,1) (windowRange R 32712 56))
        (hGap : NumDisjoint (p,1) (ListAdd.head,8))
        (fGap : NumDisjoint (p,1) (fp,allocationBytes))
        (malloc : memByte alloc.store p = memByte hc.call.mem p) :
        memByte out.store p = memByte y.machine.external p := by
      have outside : Outside R 32712 56 p 1 := by
        change p.toNat+1 ≤ (R-BitVec.ofNat 64 32712).toNat ∨
          (R-BitVec.ofNat 64 32712).toNat + (32712+56) ≤ p.toNat at sGap
        rw [win.base] at sGap
        exact ⟨lim, by have := win.low; omega⟩
      have pre := memByte_of_memLoad_eq (agree.load p 8 outside) 0 (by decide)
      refine (timersMemByteEq expiry _).trans ((timersMemByteEq fdTimers _).trans
        ((fr.bytes p (by omega) ?_).trans (malloc.trans (by simpa using pre))))
      intro x hx
      apply A.heap.inj.apart lim
      · rcases kinds x hx with hw | rfl | hf
        · exact Nat.le_trans (HeapHere.within win hw).2 win.read.1
        · decide
        · exact Nat.le_trans hf.2 bound
      · rcases kinds x hx with hw | rfl | hf
        · exact NumDisjoint.within (self _) (HeapHere.within win hw) sGap
        · exact hGap
        · exact NumDisjoint.within (self _) hf fGap
    have floor : 0x419000 ≤ R.toNat-32712 := e.frame.layout.stackBase
    have scratchFloor : 0x419000 ≤ (scratchBase hc).toNat := by
      have eq : scratchBase hc = R - BitVec.ofNat 64 2176 := by unfold scratchBase stackScratch; rw [hsp]; bv_omega
      rw [eq, win.at_ (k := 2176) (by decide)]
      exact Nat.le_trans floor (Nat.sub_le_sub_left (by decide : 2176 ≤ 32712) _)
    have staticByte (p : Ptr) (below : p.toNat < 0x417400) (foreign : FileHeap.Foreign hc.E p 1) :
        memByte out.store p = memByte y.machine.external p := by
      apply carry p (by change _ ≤ 2^47; omega)
      · left; change p.toNat+1 ≤ (R-BitVec.ofNat 64 32712).toNat; rw [win.base]; omega
      · left; change p.toNat+1 ≤ 0x4177c0; omega
      · exact (alloc_foreign A.heap.inv fin.owned foreign).symm
      · apply A.heap.frame.bytes p (by change _ < 2^47; omega)
        · simpa only [Nat.add_zero] using FileHeap.offHeap inv A.heap foreign 0 (by decide)
        · intro w hw
          simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl | rfl | rfl
          · change ¬ (0x417400 ≤ p.toNat ∧ _); omega
          · change ¬ ((errnoAddr a.tp).toNat ≤ p.toNat ∧ _); rw [shape.tp]
            change ¬ (0x4180ac ≤ p.toNat ∧ _); omega
          · change ¬ ((scratchBase hc).toNat ≤ p.toNat ∧ _); omega
    have layout : Llama2c.ReadCheckpoint.StdioLayout hc.E 0x418078 R 32712 56 := by
      change Llama2c.ReadCheckpoint.StdioLayout a.E _ _ _ _; rw [shape.env]; exact e.frame.layout
    have data {p : Ptr} {n : Nat} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat+n ≤ 0x4181c0) :
        FileHeap.Foreign hc.E p n :=
      ⟨(0x416fa0,0x1220), layout.dataSeg,lo,hi⟩
    have rom {p : Ptr} {n : Nat} (lo : 0x413000 ≤ p.toNat) (hi : p.toNat+n ≤ 0x415de8) :
        FileHeap.Foreign hc.E p n :=
      ⟨(0x413000,0x2de8), layout.rodata,lo,hi⟩
    have read {p n} (rd : Readable y.machine.external p n) (f : FileHeap.Foreign hc.E p n) :
        Readable out.store p n :=
      Musl.Stdio.Exit.readableOfSpace finalSpace (FileHeap.foreignReadable inv A.heap f (agree.readable rd))
    have staticLoad (p : Ptr) (bits : Nat) (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat+bits/8 ≤ 0x417400) :
        memLoad out.store p bits = memLoad y.machine.external p bits := by
      apply memLoad_congr
      intro i hi'
      have pos := toNat_add_ofNat (a := p) (n := bits/8) (Nat.le_trans hi (by decide)) hi'
      exact staticByte _ (by rw [pos]; omega) (data (by rw [pos]; omega) (by rw [pos]; omega))
    refine ⟨?_, ⟨⟨fun p n lo hi => read (imageFacts.1.access p n lo hi) (rom lo hi),
        fun p lo hi => (staticByte p (by omega) (rom lo (by omega))).trans (imageFacts.1.byte p lo hi),
        A.heap.inj.of_space finalSpace⟩, (staticLoad _ _ (by decide) (by decide)).trans imageFacts.2.1,
        fun eof => queues.trans (imageFacts.2.2 ?_)⟩, ⟨?_, read e.memory.gs.1 (data (by decide) (by decide)),
        (staticLoad _ _ (by decide) (by decide)).trans e.memory.gs.2⟩⟩
    · rw [finalSpace, A.heap.mappingAt_pageZero inv.1 (by decide : 0 < BackingStore.pageSize), agree.space]
      exact zero
    · change (memLoad out.store stdin 32 &&& 16) ≠ 0 at eof
      rwa [staticLoad _ _ (by decide) (by decide)] at eof
    · intro r hr i hi
      have member : r ∈ hc.H.allocs := by
        change r ∈ a.H.allocs; rw [shape.heap]; exact original r hr
      have limit := (FileHeap.allocationAccess inv member).1.1
      let p := r.1 + BitVec.ofNat 64 i
      have pos : p.toNat = r.1.toNat+i := toNat_add_ofNat limit hi
      have sub : Within (p,1) r := ⟨by dsimp only; rw [pos]; omega, by dsimp only; rw [pos]; omega⟩
      refine (carry p (Nat.le_trans sub.2 limit) ?_ ?_ ?_ (A.kept r member i hi)).trans (e.memory.bytes r hr i hi)
      · exact NumDisjoint.within sub (self _) (alloc_foreign inv member (layout.stackForeign))
      · exact NumDisjoint.within sub (self _) (alloc_foreign inv member (data (by decide) (by decide)))
      · exact NumDisjoint.within sub (self _) ((Calloc.new_user_apart A.heap.inv fin.allocs r member).symm)

end ProvableZdr.Llama2c.Parts.Tokenizer
