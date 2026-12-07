import ProvableZdr.Llama2c.BuildTokenizer.BuildMainFront
import ProvableZdr.Llama2c.BuildTokenizer.BuildReply
import ProvableZdr.Llama2c.BuildTokenizer.FileCursorHeap

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open BytePieces
set_option maxRecDepth 5000

/-- The singleton tokenizer FILE, exact descriptor offset and unread buffer,
    and the registers used by the first four-byte fread on the success branch. -/
structure MainHeader (e : OpenEnv) (caller c : Call) (v : Regs) (m : KernelData) (rs : Log) : Prop where
  regs : AtScores caller c v e.tp
  window : Window m caller.rsp 32712 56
  nonnull : word v 0≠0
  file : ∃ H, StdioInv e.streams (FileHeap.owns H) [⟨word v 0,.tokenizer⟩] e.phase m ∧
    (word v 0,allocationBytes)∈H.allocs
  cursor : File.Cursor m (word v 0) e.streams.tok Spec.Llama2c.tokBytes.toList 0 0
  history : SafeLog rs

theorem BeforeMainOpen.returnRegs {e caller c keep v m w o rs x}
    (h : BeforeMainOpen e caller c keep v m) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs)
    (next : RegistersKeptBut [19] o.values x) : AtScores caller c x e.tp := by
  have ret := reply.1.1
  have output (i : Nat) (hi : i<Reg.count) (keep : i∉([19] : List Nat)) :=
    congrArg (Value.get 64) (next.get i hi keep)
  have input (i : Nat) (hi : i<Reg.count) (keep : i∉([4,6,7,23] : List Nat)) :=
    congrArg (Value.get 64) (arg.saved.get i hi keep)
  obtain ⟨bx,bp,_,r13,_,r15,ctl⟩ := ret.2.2
  refine ⟨(output 5 (by decide) (by decide)).trans (bp.trans ((input 5 (by decide) (by decide)).trans h.regs.object)),
    (output 3 (by decide) (by decide)).trans (bx.trans ((input 3 (by decide) (by decide)).trans h.regs.path)),?_,
    (output 13 (by decide) (by decide)).trans (r13.trans ((input 13 (by decide) (by decide)).trans h.regs.bytes)),
    (output 15 (by decide) (by decide)).trans (r15.trans ((input 15 (by decide) (by decide)).trans h.regs.count)),
    (output 53 (by decide) (by decide)).trans ((congrArg Prod.fst ctl).trans ((input 53 (by decide) (by decide)).trans h.regs.fs)),
    (congrArg (Value.get 1) (next.get 22 (by decide) (by decide))).trans reply.1.2.df⟩
  have sp := ret.2.1
  change word o.values 4=word w 4+8 at sp
  rw [show word x 4=word o.values 4 from output 4 (by decide) (by decide),sp,arg.stack]
  unfold slot; rw [h.regs.stack]; bv_omega

theorem BeforeMainOpen.opened {e caller c keep v m w o rs x prior}
    (h : BeforeMainOpen e caller c keep v m) (previous : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (next : RegistersKeptBut [19] o.values x) : MainHeader e caller c x o.store (prior++rs) := by
  let d := openCtx v w m
  have layout := h.layoutAt arg
  obtain ⟨H,opened,streams⟩ := reply.2
  have same : word x 0=word o.values 0 := congrArg (Value.get 64) (next.get 0 (by decide) (by decide))
  have live : StdioInv e.streams (FileHeap.owns H) [⟨word o.values 0,.tokenizer⟩] e.phase o.store := by
    change StdioInv _ _ (if word o.values 0=0 then [] else [⟨word o.values 0,.tokenizer⟩]) _ _ at streams
    rwa [ite_eq_right nz] at streams
  have own := (live.heapFiles ⟨word o.values 0,.tokenizer⟩ List.mem_cons_self).2.1
  obtain ⟨table,_,_,selected,_⟩ := layout.stdio.staticFds 0 (by decide)
  have before : Window d.mem caller.rsp 32712 56 := h.heap.window.of_space (openFrame v m).space
  have win := Llama2c.ReadCheckpoint.openedWindow opened nz layout.heap (Nat.le_refl _) layout.top
    h.layout.codeEq h.layout.instructions before h.layout.stackForeign
  refine ⟨h.returnRegs arg reply next,win,same ▸ nz,⟨H,same ▸ live,same ▸ own⟩,?_,
    safeAppend previous (safeOfAllowed reply.1.2.allowed)⟩
  rw [same]; exact File.Cursor.opened opened rfl nz selected

/-- Populate the physical and budget fields of the open edge from the two
    table returns. The success continuation sees a FILE positioned at byte
    zero. On failure, it sees the public empty stream list and allowed log. -/
theorem BeforeMainOpen.openAtWith {e caller c keep v m prior p} (h : BeforeMainOpen e caller c keep v m)
    (tid : e.tid=p.tid) (session : e.streams=p.session) (previous : SafeLog prior)
    (full : ∀ w, OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
      word o.values 0≠0 → ∀ x, RegistersKeptBut [19] o.values x → MainHeader e caller c x o.store (prior++rs) → p.holds .header 0 x o.store (prior++rs))
    (fail : ∀ w, OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
      word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x →
      SafeLog (prior++rs) → (∃ H, StdioInv e.streams (FileHeap.owns H) [] e.phase o.store) →
      MessageReady .openFile e.streams x o.store p.limit ∧
      ∀ tail, Reported .openFile e.streams x o.store tail → SafeLog tail) : OpenAt p v m prior e := by
  refine ⟨tid,session,mainOpenRoom h.heap h.regs (by decide) h.ro,(mainScoresRoom h.heap h.regs (by decide)).2,
    fun w arg => ⟨h.layoutAt arg,Nat.zero_le _⟩,?_,?_⟩
  · intro w arg o rs reply nz x kept
    exact full w arg o rs reply nz x kept (h.opened previous arg reply nz kept)
  · intro w arg o rs reply zero x kept
    have history := safeAppend previous (safeOfAllowed reply.1.2.allowed)
    obtain ⟨H,_,streams⟩ := reply.2
    change StdioInv _ _ (if word o.values 0=0 then [] else [⟨word o.values 0,.tokenizer⟩]) _ _ at streams
    rw [ite_eq_left zero] at streams
    obtain ⟨ready,diag⟩ := fail w arg o rs reply zero x kept history ⟨H,streams⟩
    exact ⟨ready,fun tail report => List.append_assoc .. ▸ safeAppend history (diag tail report)⟩

theorem BeforeMainOpen.openAt {e caller c keep v m prior p} (h : BeforeMainOpen e caller c keep v m)
    (tid : e.tid=p.tid) (session : e.streams=p.session) (previous : SafeLog prior)
    (full : ∀ w, OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
      ∀ x, MainHeader e caller c x o.store (prior++rs) → p.holds .header 0 x o.store (prior++rs))
    (fail : ∀ w, OpenArgs v w → ∀ o rs, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs →
      word o.values 0=0 → ∀ x, RegistersKeptBut [19] o.values x →
      SafeLog (prior++rs) → (∃ H, StdioInv e.streams (FileHeap.owns H) [] e.phase o.store) →
      MessageReady .openFile e.streams x o.store p.limit ∧
      ∀ tail, Reported .openFile e.streams x o.store tail → SafeLog tail) : OpenAt p v m prior e :=
  h.openAtWith tid session previous (fun w arg o rs reply _ x _ head => full w arg o rs reply x head) fail

end ProvableZdr.Llama2c.BuildTokenizer.Build
