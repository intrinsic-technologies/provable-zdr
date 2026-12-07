import ProvableZdr.Llama2c.Musl.Stdio.FdopenFinish

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The non-FILE cells of the list routine and the original return words
are physically separate from the newly allocated header and local scratch. -/
structure SuccessRoom (c : Call) (p old : Ptr) (b : Call) : Prop where
  hdr : HeaderRoom c p b
  list : ListRoom c p old b.mem
  footer : Footer c b.mem
  keepGlobal : ∀ x∈[(ListAdd.head,8),(ListAdd.need,1),(ListAdd.lock,4)], ∀ w,
    Allowed b p w → Apart b.mem x.1 x.2 w.1 w.2
  keepFooter : ∀ i : Slot, i.val≤3 → ∀ w, Allowed b p w → Apart b.mem (slot c i) 8 w.1 w.2
  separateFile : ∀ i : ListAdd.Cell, i.Valid old → i≠.next → Apart b.mem p 232 (cellAddr c p old i) 8

theorem SuccessRoom.advance {c p old b d xs} (g : SuccessRoom c p old b) (fr : KeptBytes b.mem d.mem xs) (sp : d.rsp=b.rsp)
    (writes : ∀ x∈xs, Allowed b p x) : SuccessRoom c p old d := by
  have tr (x : Range) (ax : Allowed d p x) : Allowed b p x := by
    rcases ax with rfl|⟨i,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i,by simp only [slot,sp]⟩
  have gl (x : Range) (hx : x∈[(ListAdd.head,8),(ListAdd.need,1),(ListAdd.lock,4)]) (n : Nat) (len : n/8=x.2)
      (rd : Readable b.mem x.1 x.2) : memLoad d.mem x.1 n=memLoad b.mem x.1 n :=
    fr.load (len ▸ rd.1) (fun w hw => len ▸ g.keepGlobal x hx w (writes w hw))
  have lr := g.list
  refine ⟨g.hdr.advance fr sp writes,⟨fun i vi => fr.readable (lr.read i vi),fun i vi => fr.writable (lr.write i vi),
    fun i j vi vj ne => Apart.of_space' fr.space (lr.apart i j vi vj ne),
    (gl (ListAdd.head,8) (by simp) 64 rfl (lr.read .head (by simp [ListAdd.Cell.Valid]))).trans lr.head,
    ⟨fr.readable lr.need.1,(gl (ListAdd.need,1) (by simp) 8 rfl lr.need.1).trans lr.need.2⟩,
    ⟨fr.readable lr.lock.1,(gl (ListAdd.lock,4) (by simp) 32 rfl lr.lock.1).trans lr.lock.2⟩,
    fun i vi => Apart.of_space' fr.space (lr.needApart i vi),fun i vi => Apart.of_space' fr.space (lr.lockApart i vi),
    fun i hi j vj => Apart.of_space' fr.space (lr.footerApart i hi j vj)⟩,
    g.footer.kept fr (fun i hi w hw => g.keepFooter i hi w (writes w hw)),
    fun x hx w aw => Apart.of_space' fr.space (g.keepGlobal x hx w (tr w aw)),
    fun i hi w aw => Apart.of_space' fr.space (g.keepFooter i hi w (tr w aw)),
    fun i vi ne => Apart.of_space' fr.space (g.separateFile i vi ne)⟩

theorem success {c m p old v kind} (g : SuccessRoom c p old ⟨v,m⟩) (r : Registers c v)
    (ax : word v 0=p) (df : v[22].get 1=0) (ret : c.Returnable)
    (isFile : kind=FileKind.checkpoint ∨ kind=.tokenizer) (descriptor : fd c=BitVec.ofNat 32 kind.fd) :
    ∃ o, ExecWithin image 263 (block 3 Fn.__fdopen.b3 v m) o ∧ c.Returns o ∧ word o.values 0=p ∧
      ∃ u k, Fresh k p kind ∧ SuccessRoom c p old ⟨u,k⟩ ∧ Inserted c p old k o.store ∧
        ∃ xs, KeptBytes m k xs ∧ ∀ x∈xs, Allowed ⟨v,m⟩ p x := by
  let b : Call := ⟨v,m⟩
  have link : slot b (1 : StackSlot)=childSlot c := by
    change word v 4-8=childSlot c; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have clear : ClearRoom c m p := ⟨g.hdr.file,link ▸ g.hdr.layout.room.read 1,
    link ▸ g.hdr.layout.room.write 1 (by decide),link ▸ (g.hdr.fileStack 1).symm⟩
  obtain ⟨w,m',first,r',bx',_,zero,fr⟩ := cleared clear r ax df []
  have sp : (⟨w,m'⟩ : Call).rsp=b.rsp := r'.sp.trans r.sp.symm
  have away : ∀ x∈[(childSlot c,8),(p,232)], Allowed b p x := by
    intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact .inr ⟨1,by rw [link]⟩
    · exact .inl rfl
  have g' := g.advance fr sp away
  obtain ⟨u,k,mid,r'',_,fresh,xs,fr',cells⟩ := initializeFile g'.hdr ⟨r',bx'⟩ zero isFile descriptor []
  have sp' : (⟨u,k⟩ : Call).rsp=(⟨w,m'⟩ : Call).rsp := r''.sp.trans r'.sp.symm
  have g'' := g'.advance fr' sp' cells
  obtain ⟨o,last,abi,vp,inserted⟩ := insertReturn g''.list g''.footer ret r''
  refine ⟨o,first.exec (mid.exec last),abi,vp,u,k,fresh,g'',inserted,_,fr.trans fr',?_⟩
  intro x hx; rcases List.mem_append.mp hx with h1|h2
  · exact away x h1
  · rcases cells x h2 with h|⟨i,eq⟩
    · exact .inl h
    · exact .inr ⟨i,by rw [eq]; unfold slot; rw [sp]⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
