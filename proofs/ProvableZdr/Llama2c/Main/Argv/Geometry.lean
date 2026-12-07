import ProvableZdr.Llama2c.Main.Argv.Preserve
import ProvableZdr.Llama2c.Main.Argv.Literals

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Fmt Spec.Llama2c

/-- At the callback, the argv vector is still at the initial process RSP+8.
    Main's frame and atof scratch lie between the ELF and that RSP. -/
structure Geometry (c : Call) (raw : BitVec 64) (ptr : Fin 12 → BitVec 64) : Prop where
  args : LaunchArgs c.mem raw ptr
  vector : base c=raw+8
  upper : c.rsp.toNat≤raw.toNat
  lower : 0x415de8+9640≤c.rsp.toNat
  injective : AllInjective c.mem
  literals : Literals c.mem
  frame : Musl.Fmt.Region c.mem (sp c-8) 984
  scratch : Musl.Fmt.Region c.mem (sp c-8672) 8672

private def StackWrites (c : Call) (W : List Range) := ∀ r∈W,
  c.rsp.toNat-9640≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat

private theorem pushBounds {c W} (window : StackWrites c W) (low : 9640≤c.rsp.toNat) :
    StackWrites c (W++[(sp c-8,8)]) := by
  intro r hr; rcases List.mem_append.mp hr with old|push
  · exact window r old
  · obtain rfl := List.mem_singleton.mp push
    change _≤(c.rsp-968-8).toNat ∧ (c.rsp-968-8).toNat+8≤_
    bv_omega

private theorem Geometry.atStore {c raw ptr m W} (h : Geometry c raw ptr)
    (fr : KeptBytes c.mem m W) (win : StackWrites c W) : LaunchArgs m raw ptr ∧ Literals m := by
  have range := h.args.range
  exact ⟨h.args.afterWrites h.injective fr (fun r hr => Nat.le_trans (win r hr).2 h.upper),
    h.literals.afterWrites h.injective fr (fun r hr =>
      ⟨by have := (win r hr).1; have := h.lower; omega,
        Nat.le_trans (win r hr).2 (Nat.le_trans h.upper (by omega))⟩)⟩

private def fi (i : Fin 5) : Fin 12 := ⟨2*i.val+2,by omega⟩
private def vi (i : Fin 5) : Fin 12 := ⟨2*i.val+3,by omega⟩

private theorem positions {c raw ptr i v} (h : Geometry c raw ptr) (cur : Cursor (base c) (sp c) i.val v) :
    word v 15+16=raw+8+BitVec.ofNat 64 (8*(fi i).val) ∧
    word v 15+24=raw+8+BitVec.ofNat 64 (8*(vi i).val) := by
  rw [cur.cursor,h.vector]
  constructor <;> simp only [fi,vi,Nat.mul_add,BitVec.ofNat_add] <;> bv_omega

private theorem flagAt (i : Fin 5) : releaseArgv.getD (fi i).val []=(flag i).argument :=
  (show ∀ j : Fin 5, releaseArgv.getD (fi j).val []=(flag j).argument by decide +kernel) i

private theorem Geometry.flagInput {c raw ptr} (h : Geometry c raw ptr) (i : Fin 5) {v m}
    (a : At c i.val v m) : FlagInput (flag i) v m := by
  have low := h.lower
  have win := rangeBounds c (by omega) (n:=i.val) (by omega)
  have fr := a.writes.frame
  obtain ⟨args,lits⟩ := h.atStore fr win
  have slot := args.slot (fi i)
  rw [←(positions h a.cursor).1] at slot
  have ptrEq : flagPtr v m=ptr (fi i) := slot.2
  obtain ⟨above,text,wide⟩ := args.strings (fi i)
  rw [flagAt] at text wide
  have frame := h.frame.ofSpace fr.space
  have back : (sp c-8+BitVec.ofNat 64 0)=sp c-8 := by bv_omega
  have retLow : (sp c-8).toNat+8≤c.rsp.toNat := by unfold sp; bv_omega
  have bottom : 0x415de8≤(sp c-8).toNat := by unfold sp; bv_omega
  refine ⟨?_,slot.1,ptrEq ▸ text,?_,a.cursor.stack ▸ back ▸ frame.readAt 0 8 (by decide) (by decide),
    a.cursor.stack ▸ back ▸ frame.writeAt 0 8 (by decide) (by decide),h.injective.of_space fr.space,
    ?_,(lits.jump _).1,(lits.jump _).2,?_⟩
  · rw [a.cursor.cursor,a.cursor.bx]
    intro same
    have impossible : BitVec.ofNat 64 (16*i.val)≠80 :=
      (show ∀ j : Fin 5, BitVec.ofNat 64 (16*j.val)≠80 by decide +kernel) i
    rw [BitVec.add_right_inj] at same
    exact impossible same
  · intro j le _
    rw [ptrEq]
    have wid : Readable m (ptr (fi i)) 10 := wide
    have addr := toNat_add_ofNat wid.1 (show j<10 by omega)
    exact wid.sub (by omega) (by omega)
  · rw [ptrEq,a.cursor.stack]; exact Or.inr (Nat.le_trans retLow (Nat.le_trans h.upper above))
  · rw [a.cursor.stack]
    exact Or.inl (Nat.le_trans (show (flag i).address.toNat+8≤0x415de8 by cases flag i <;> decide) bottom)

private theorem digitsOfString {m p} (ds : List (Fin 10))
    (text : CString m p (ds.map fun d => UInt8.ofNat (48+d.val))) : Atoi.Digits m p ds := by
  induction ds generalizing p with
  | nil => exact .endAt text.head.1 text.head.2
  | cons d ds ih => exact .digitAt text.head.1 text.head.2 (ih text.tail)

private theorem Geometry.valueInput {c raw ptr} (h : Geometry c raw ptr) (i : Fin 5) {v m w}
    (a : At c i.val v m) (saved : Saved v w) : ValueInput (flag i) w (pushed (sp c) m) := by
  have low := h.lower
  have cur := a.cursor.kept saved
  let k := pushed (sp c) m
  have fr := a.writes.frame.trans (KeptBytes.store m (sp c-8) lenPC)
  have win := pushBounds (rangeBounds c (by omega) (n:=i.val) (by omega)) (by omega)
  obtain ⟨args,lits⟩ := h.atStore fr win
  have slot := args.slot (vi i)
  rw [←(positions h cur).2] at slot
  have ptrEq : argPtr w k=ptr (vi i) := slot.2
  have frame := h.frame.ofSpace fr.space
  have localSlot (off n : Nat) (fit : 8+off+n≤984) (pos : 0<n) :
      Writable Img.code k (word w 4+BitVec.ofNat 64 off) n := by
    have eq : sp c-8+BitVec.ofNat 64 (8+off)=sp c+BitVec.ofNat 64 off := by rw [BitVec.ofNat_add]; bv_omega
    rw [cur.stack,←eq]; exact frame.writeAt (8+off) n fit pos
  have back : sp c-8+BitVec.ofNat 64 0=sp c-8 := by bv_omega
  have retR : Readable k (word w 4-8) 8 := cur.stack ▸ back ▸ frame.readAt 0 8 (by decide) (by decide)
  have retW : Writable Img.code k (word w 4-8) 8 := cur.stack ▸ back ▸ frame.writeAt 0 8 (by decide) (by decide)
  have number (f : IntFlag)
      (value : releaseArgv.getD (vi i).val []=(f.first::f.rest).map (fun d => UInt8.ofNat (48+d.val))) : IntInput f w k := by
    have write := fr.trans (KeptBytes.store k (sp c-8) f.pc)
    have protected_ := (h.atStore write (pushBounds win (by omega))).1
    have text := (protected_.strings (vi i)).2.1
    rw [value] at text
    exact ⟨slot.1,retR,retW,by rw [ptrEq,cur.stack]; exact digitsOfString _ text⟩
  cases tag : flag i with
  | tokenizer => exact ⟨slot.1,localSlot 16 8 (by decide) (by decide)⟩
  | mode => exact ⟨slot.1,localSlot 8 8 (by decide) (by decide)⟩
  | seed => exact number .seed ((show ∀ j : Fin 5, flag j=.seed → releaseArgv.getD (vi j).val []=[49] by decide +kernel) i tag)
  | steps => exact number .steps ((show ∀ j : Fin 5, flag j=.steps → releaseArgv.getD (vi j).val []=[53,49,50] by decide +kernel) i tag)
  | temperature =>
    obtain ⟨above,text,_⟩ := args.strings (vi i)
    rw [(show ∀ j : Fin 5, flag j=.temperature → releaseArgv.getD (vi j).val []=[48] by decide +kernel) i tag] at text
    have deep : Musl.Fmt.Region k (word w 4-8672) 8672 := cur.stack ▸ h.scratch.ofSpace fr.space
    have apart : Apart k (ptr (vi i)) 2 (word w 4-8672) 8672 := by
      apply (h.injective.of_space fr.space).apart text.2.1.1 deep.low
      apply Or.inr
      rw [cur.stack]
      have hi := h.upper; unfold sp; bv_omega
    refine ⟨⟨slot.1,deep,?_,?_,lits.bits,lits.emin⟩,localSlot 4 4 (by decide) (by decide)⟩
    · change CString k (argPtr w k) [48]; rwa [ptrEq]
    · change Apart k (argPtr w k) 2 (word w 4-8672) 8672; rwa [ptrEq]

/-- Both universal parser admissions follow from the original stack, argv
    and ELF data. The caller supplies its actual argc and floating-point state. -/
theorem Geometry.ready {c raw ptr} (h : Geometry c raw ptr) (argc : (word c.args 7).setWidth 32=12)
    (control : Temperature.Controls c.args) : Ready c := by
  have file := (h.args.slot 1).1
  have entry : Entry c := ⟨argc,h.vector ▸ file,h.frame⟩
  exact ⟨entry,control,h.flagInput,fun i _ _ _ a saved _ => h.valueInput i a saved⟩

end ProvableZdr.Llama2c.Main.Argv
