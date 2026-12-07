import ProvableZdr.Llama2c.Main.Startup.Run

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open LinuxUserPrelude (LoadedWith)
open Span

private theorem between {s c} (h : Input s c) {x : Span}
    (hx : x∈libcWrites ∨ x∈tlsWrites) :
    0x417314≤(atRsp (Boot.initialRsp s) x).1.toNat ∧
      (atRsp (Boot.initialRsp s) x).1.toNat+(atRsp (Boot.initialRsp s) x).2≤(Boot.initialRsp s).toNat := by
  have member := List.mem_append.mpr hx
  have allGood : (libcWrites++tlsWrites).all (fun z => match z with
    | .fixed a n => decide (0x417314≤a ∧ a+n≤0x419000)
    | .stack d _ => decide (d≤4096))=true := by decide
  have check := List.all_eq_true.mp allGood _ member
  have lo := h.high
  refine ⟨?_,Span.below h (List.all_eq_true.mp (by decide : (libcWrites++tlsWrites).all valid=true) _ member)⟩
  cases x with
  | fixed a n =>
    simp only [decide_eq_true_eq] at check
    change _≤a%2^64
    rw [Nat.mod_eq_of_lt (by omega)]; exact check.1
  | stack d n =>
    simp only [decide_eq_true_eq] at check
    change _≤(Boot.initialRsp s-BitVec.ofNat 64 d).toNat
    rw [stackNat (by omega)]; omega

/-- A complete word below the first modified global, or anywhere at and
    above process-entry RSP, survives libc initialization and timer expiries. -/
theorem outsideWord {s c o rs m} (h : Input s c) (done_ : Initialized s c o rs)
    (tm : TimersExpired o.store m) (a : BitVec 64) (lo : a.toNat+8≤Memory.userLimit)
    (outside : a.toNat+8≤0x417314 ∨ (Boot.initialRsp s).toNat≤a.toNat) : memLoad m a 64=memLoad c.mem a 64 := by
  have apart {xs : List Span} (subset : ∀ x∈xs, x∈libcWrites ∨ x∈tlsWrites) :
      ApartAll c.mem [a] (xs.map (atRsp (Boot.initialRsp s))) := by
    rintro b hb w hw
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨left,right⟩ := between h (subset _ hx)
    have top := h.tables.range
    exact h.injective.apart lo (by omega) (outside.elim (fun l => .inl (Nat.le_trans l left))
      (fun u => .inr (Nat.le_trans right u)))
  have frame : c.CallerFrame syms [a] := by
    refine ⟨?_,?_,fun sec => (h.tables.plain sec).elim⟩
    · rw [writeSpans h]; exact apart fun _ hx => .inl hx
    · intro args k atTls
      rw [tlsWriteSpans h atTls]
      exact fun _ ha _ hw => Apart.of_space' atTls.kept.bytes.1 (apart (fun _ hx => Or.inr hx) _ ha _ hw)
  exact (memLoad_of_memory tm.memory.1 tm.memory.2.1 a 64).trans ((frame.preserved done_.post).2 a (.head _) lo)

private theorem narrow {m k : KernelData} {a : BitVec 64} (bits : Nat)
    (small : bits≤64) (byteWidth : bits%8=0) (word : memLoad m a 64=memLoad k a 64) :
    memLoad m a bits=memLoad k a bits := by
  have get (z : KernelData) := LinuxUserProofs.VM.extractLsb'_memLoad z a 0 bits
    (by decide) byteWidth (by omega) (n:=64)
  have eq := get m
  rw [word] at eq
  simpa using eq.symm.trans (get k)

/-- Every raw argv pointer, all bytes through the terminators and the
    strlen lookahead survive the two TLS syscalls. -/
theorem argvAfterInit {s c o rs m ptr} (h : Input s c) (done_ : Initialized s c o rs)
    (tm : TimersExpired o.store m) (v : Argv.LaunchArgs c.mem (Boot.initialRsp s) ptr) :
    Argv.LaunchArgs m (Boot.initialRsp s) ptr := by
  let raw := Boot.initialRsp s
  have space : Memory.space m=Memory.space c.mem :=
    (congrArg (fun x => x.getD {}) tm.memory.1).trans done_.frame.1
  have rd {a n} (r : Readable c.mem a n) : Readable m a n := ⟨r.1,Accessible.of_space' space r.2⟩
  have keep {a : BitVec 64} (r : Readable c.mem a 8) (above : raw.toNat≤a.toNat) :=
    outsideWord h done_ tm a r.1 (.inr above)
  refine ⟨⟨rd v.argc.1,(keep v.argc.1 (Nat.le_refl _)).trans v.argc.2⟩,v.range,?_,?_,?_,v.pathLimit⟩
  · intro i
    obtain ⟨r,word⟩ := v.slot i
    have add : raw+8+BitVec.ofNat 64 (8*i.val)=raw+BitVec.ofNat 64 (8+8*i.val) := by rw [BitVec.ofNat_add]; bv_omega
    refine ⟨rd r,(keep r ?_).trans word⟩
    change raw.toNat≤(raw+8+BitVec.ofNat 64 (8*i.val)).toNat
    rw [add,toNat_add_ofNat v.range (by omega)]; dsimp [raw]; omega
  · exact ⟨rd v.last.1,(keep v.last.1 (by
      have ad := toNat_add_ofNat v.range (by decide : 104<112)
      change raw.toNat≤(raw+BitVec.ofNat 64 104).toNat
      rw [ad]; dsimp [raw]; omega)).trans v.last.2⟩
  · intro i
    obtain ⟨above,text,wide⟩ := v.strings i
    refine ⟨above,⟨text.1,rd text.2.1,?_⟩,rd wide⟩
    intro j hj
    simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have atByte := toNat_add_ofNat wide.1 (show j<_ by omega)
    have room := wide.1
    have unchanged := outsideWord h done_ tm (ptr i+BitVec.ofNat 64 j) (by omega) (.inr (by omega))
    exact (narrow 8 (by decide) (by decide) unchanged).trans (text.2.2 j (by simpa using hj))

/-- The parser constants and the two CRT callback pointers are still the
    ELF bytes after initialization, even when timers have since expired. -/
theorem imageAfterInit {s c o rs m tid launch input} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (done_ : Initialized s c o rs) (tm : TimersExpired o.store m) :
    Argv.Literals m ∧ memLoad m 0x416fa0 64=Img.link "frame_dummy" ∧
      memLoad m 0x416fa8 64=Img.link "__do_global_dtors_aux" := by
  have space : Memory.space m=Memory.space s.external :=
    ((congrArg (fun x => x.getD {}) tm.memory.1).trans done_.frame.1).trans h.memory.space
  have rd {a n} (r : Readable s.external a n) : Readable m a n := ⟨r.1,Accessible.of_space' space r.2⟩
  have inj := (Mallocng.rodataAtLaunch load).inj
  have high := h.high
  have top := h.tables.range
  have keep (a : BitVec 64) (edge : a.toNat+8≤0x417314) : memLoad m a 64=memLoad s.external a 64 := by
    have low : a.toNat+8≤Memory.userLimit := by unfold Memory.userLimit; omega
    refine (outsideWord h done_ tm a low (.inl edge)).trans (h.memory.load_disj inj low ?_)
    intro r hr
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,Or.inl ?_⟩ <;> change _≤_ <;> bv_omega
  have lit := Argv.literalsAtLaunch load
  have data := Musl.Stdio.LaunchImage.dataAtLaunch load
  refine ⟨⟨fun f => ⟨rd (lit.jump f).1,(keep f.address (by cases f <;> decide)).trans (lit.jump f).2⟩,
    ⟨rd lit.unit.1,(narrow 32 (by decide) (by decide) (keep 0x4137a0 (by decide))).trans lit.unit.2⟩,
    rd lit.bits,rd lit.emin⟩,?_,?_⟩
  · rw [keep _ (by decide),data.load _ _ (by decide) (by decide)]; decide +kernel
  · rw [keep _ (by decide),data.load _ _ (by decide) (by decide)]; decide +kernel

/-- Stage two inherits the parser memory, MXCSR, x87 tag and control words,
    clear DF and the initialized FS base at its actual machine entry. -/
theorem stageInputs {s c tid launch input α obs base acc u}
    (load : LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (e : StageEntry (α:=α) s c obs base acc u) :
    ∃ v m ptr, u=stageThread v m ∧ Argv.LaunchArgs m (Boot.initialRsp s) ptr ∧ Argv.Literals m ∧
      Musl.Fmt.Region m (Boot.initialRsp s-65536) 65536 ∧ AllInjective m ∧
      memLoad m 0x416fa0 64=Img.link "frame_dummy" ∧ memLoad m 0x416fa8 64=Img.link "__do_global_dtors_aux" ∧
      v[39]=(regsOf s)[39] ∧ v[50]=(regsOf s)[50] ∧ v[51]=(regsOf s)[51] ∧ v[22].get 1=0 ∧ v[53]=⟨64,0x418078⟩ := by
  obtain ⟨o,rs,v,m,done_,args,tm,_,rfl⟩ := e
  obtain ⟨ptr,argv,_⟩ := h.argv
  obtain ⟨lit,ctor,dtor⟩ := imageAfterInit load h done_ tm
  have space : Memory.space m=Memory.space c.mem := (congrArg (fun x => x.getD {}) tm.memory.1).trans done_.frame.1
  refine ⟨v,m,ptr,rfl,argvAfterInit h done_ tm argv,lit,h.stack.ofSpace space,h.injective.of_space space,ctor,dtor,
    ?_,?_,?_,?_,(args.controls 53 (by decide)).trans done_.fs⟩
  · exact (args.controls 39 (by decide)).trans ((done_.saved 39 (by decide)).trans h.fp.mx)
  · exact (args.controls 50 (by decide)).trans ((done_.saved 50 (by decide)).trans h.fp.tw)
  · exact (args.controls 51 (by decide)).trans ((done_.saved 51 (by decide)).trans h.fp.cw)
  · exact (congrArg (fun x : Value => x.get 1) ((args.controls 22 (by decide)).trans (done_.saved 22 (by decide)))).trans h.df

/-- At this stage-two activation the clear x87 exception-summary bit alone
    suffices for the remaining atof control condition. All eight tag entries
    are empty, for every value of TOP. -/
theorem stageAtofControls {s c tid launch input o rs v} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (done_ : Initialized s c o rs) (stage : StageArgs s o v)
    (es : fswES (v[48].get 16)=0) : Temperature.Controls v := by
  have ready := Temperature.atLaunch load
  have mx : v[39]=(regsOf s)[39] := (stage.controls 39 (by decide)).trans ((done_.saved 39 (by decide)).trans h.fp.mx)
  have cw : v[51]=(regsOf s)[51] := (stage.controls 51 (by decide)).trans ((done_.saved 51 (by decide)).trans h.fp.cw)
  have tw : v[50]=(regsOf s)[50] := (stage.controls 50 (by decide)).trans ((done_.saved 50 (by decide)).trans h.fp.tw)
  have tag := (loadedWith_x87Reset load).2.2.2.2
  have empty : ∀ i : BitVec 3, ftwTag 0xffff i=3 := by decide
  refine ⟨?_,?_,es,?_⟩
  · rw [mx]; exact ready.mx
  · rw [cw]; exact ready.cw
  · rw [tw,regsOf_get]
    change ftwTag s.FP87_Tag_Word _=3
    rw [tag]; exact empty _

end ProvableZdr.Llama2c.Main.Startup
