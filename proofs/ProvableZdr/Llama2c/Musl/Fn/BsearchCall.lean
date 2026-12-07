import ProvableZdr.Llama2c.Img.Evals338
import ProvableZdr.Llama2c.Img.Evals339
import ProvableZdr.Llama2c.Musl.Fn.BsearchLoop
import ProvableZdr.Llama2c.Musl.Fn.StackWords
namespace ProvableZdr.Llama2c.Bsearch
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

open StackWords

set_option maxRecDepth 8192 in
private theorem lookup : image.func "bsearch" = some (Fn.bsearch.ir place_bsearch) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.bsearch.fn, place_bsearch⟩)
    (i := entries.findIdx (fun e => e.fn.name == "bsearch")) rfl

structure SearchCall extends Call where
  key : List UInt8
  entries : Nat → List UInt8
  depth : Nat

def SearchCall.view (c : SearchCall) : TableView :=
  ⟨word c.args 6, c.entries, (word c.args 2).toNat, c.key, word c.args 7, c.rsp-72⟩

abbrev Slot := Fin 11
abbrev slot (c : Call) (i : Slot) := StackWords.slot c i
def SearchCall.spills (c : SearchCall) : List (Slot × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),
   (5,word c.args 5),(6,word c.args 3),(8,word c.args 7)]

def SearchCall.footprint (c : SearchCall) := ranges c.toCall c.spills ++ [c.view.pcRange]

abbrev StackRoom := StackWords.Room 10

structure SearchData (c : SearchCall) : Prop where
  key : Operand c.mem c.view.keyPtr c.key
  element : ∀ i < c.view.size, Operand c.mem (c.view.cell i) (c.entries i)
  keyApart : ∀ r ∈ c.footprint, separated c.mem c.view.keyPtr c.key r
  elementApart : ∀ i < c.view.size, ∀ r ∈ c.footprint, separated c.mem (c.view.cell i) (c.entries i) r
  sorted : ∀ i j, i ≤ j → j < c.view.size → c.entries i ≤ c.entries j

def searchSpec : FnSpec KernelData where
  Ctx := SearchCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ word v 1 = 16 ∧ word v 8 = 0x401560 ∧
    c.view.size < 2^c.depth ∧ StackRoom c.toCall ∧ SearchData c
  post c o := c.Returns o ∧ Result c.view 0 c.view.size (word o.values 0) ∧
    KeptBytes c.mem o.store c.footprint

private theorem spills_ok (c : SearchCall) : ∀ x ∈ c.spills, x.1 ≠ 0 := by
  intro x hx
  simp only [SearchCall.spills, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide

private theorem entry_block (c : SearchCall) (room : StackRoom c.toCall)
    (width : word c.args 1 = 16) (cmp : word c.args 8 = 0x401560) :
    ∃ u, (block 0 Fn.bsearch.b0 c.args c.mem []).blockStep image =
      .next (block 2 Fn.bsearch.b2 u (save c.toCall c.spills c.mem) []) ∧
      LoopRegs c.view u 0 c.view.size ∧ savedControls u = savedControls c.args := by
  have w (i : Slot) (h : i ≠ 0) := room.write i h
  rw [Thread.blockStep_enter lookup, Fn.bsearch.b0_eval]
  dsimp only
  simp only [image_code, writable_memStore_iff]
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  have w3 := w 3 (by decide)
  have w4 := w 4 (by decide)
  have w5 := w 5 (by decide)
  have w6 := w 6 (by decide)
  have w8 := w 8 (by decide)
  erw [ite_eq_left w1, ite_eq_left w2, ite_eq_left w3, ite_eq_left w4, ite_eq_left w5, ite_eq_left w6, ite_eq_left w8]
  simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.bsearch.ir,
    Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
  exact ⟨_,rfl, ⟨by change word c.args 6 = 0*16+word c.args 6; simp, rfl, rfl, width, cmp⟩, rfl⟩

private theorem pc_slot (c : SearchCall) : c.view.pcRange = (slot c.toCall 10, 8) := by
  refine Prod.ext ?_ rfl
  change c.rsp-72-8 = c.rsp-80
  bv_omega

private theorem key_slot (c : SearchCall) : c.view.sp+8 = slot c.toCall 8 := by
  change c.rsp-72+8 = c.rsp-64
  bv_omega

private theorem initial_layout (c : SearchCall) (room : StackRoom c.toCall) (data : SearchData c) :
    Layout c.view (save c.toCall c.spills c.mem) := by
  let m := save c.toCall c.spills c.mem
  have k := save_kept c.toCall c.spills c.mem
  have pc : c.view.sp - 8 = slot c.toCall 10 := congrArg Prod.fst (pc_slot c)
  have oldPC : c.view.pcRange ∈ c.footprint := List.mem_append_right _ List.mem_cons_self
  have before {r} (h : r ∈ ranges c.toCall c.spills) : r ∈ c.footprint := List.mem_append_left _ h
  have adapt {p bs} (arg : Operand c.mem p bs) (all : ∀ r ∈ c.footprint, separated c.mem p bs r) :
      Operand m p bs ∧ separated m p bs c.view.pcRange := by
    have eq := k.load (n := 64) arg.ptr.1 (fun r hr => (all r (before hr)).1)
    exact ⟨arg.kept k (fun r hr => all r (before hr)), Apart.of_space' k.space (all _ oldPC).1,
      by rw [eq]; exact Apart.of_space' k.space (all _ oldPC).2⟩
  obtain ⟨key,sep⟩ := adapt data.key data.keyApart
  refine ⟨?_, ?_, ?_, ?_, ?_, key, sep, fun i hi => (adapt (data.element i hi) (data.elementApart i hi)).1,
    fun i hi => (adapt (data.element i hi) (data.elementApart i hi)).2, data.sorted⟩
  · rw [key_slot]; exact k.readable (room.read 8)
  · rw [key_slot, save_load c.toCall room _ _ _ rfl (spills_ok c)]; rfl
  · rw [key_slot, pc]; exact Apart.of_space' k.space (room.apart 8 10 (by decide))
  · rw [pc]; exact k.readable (room.read 10)
  · rw [pc]; exact k.writable (room.write 10 (by decide))

private theorem epilogue (c : SearchCall) (v : Regs) (m : KernelData) (room : StackRoom c.toCall)
    (ret : c.Returnable) (sp : word v 4 = c.view.sp) (controls : savedControls v = savedControls c.args)
    (kept : KeptBytes (save c.toCall c.spills c.mem) m [c.view.pcRange]) :
    ∃ o, ExecWithin image 9 (block 8 Fn.bsearch.b8 v m []) o ∧
      c.Returns o ∧ word o.values 0 = word v 5 ∧ o.store = m := by
  have pro := save_kept c.toCall c.spills c.mem
  have rd (i : Slot) : Readable m (slot c.toCall i) 8 := kept.readable (pro.readable (room.read i))
  have val (i : Slot) (h : i ≠ 10) :
      memLoad m (slot c.toCall i) 64 = readSaved i c.spills (memLoad c.mem (slot c.toCall i) 64) := by
    rw [kept.load (pro.readable (room.read i)).1 (by simpa only [List.mem_singleton, forall_eq, pc_slot] using Apart.of_space' pro.space (room.apart i 10 h))]
    exact save_load c.toCall room _ _ _ rfl (spills_ok c)
  have registers (k : Nat) (i : Slot) (eq : 72 = k+8*i.val) : word v 4 + BitVec.ofNat 64 k = slot c.toCall i := by
    rw [sp]; change c.rsp-72+BitVec.ofNat 64 k = c.rsp-BitVec.ofNat 64 (8*i.val)
    have e : (72 : BitVec 64) = BitVec.ofNat 64 k + BitVec.ofNat 64 (8*i.val) := by
      rw [←BitVec.ofNat_add,←eq]; rfl
    bv_omega
  have low : c.ret.toNat < Memory.userLimit := ret.2
  have target : memLoad m (slot c.toCall 0) 64 = c.ret := (val 0 (by decide)).trans (by simp [SearchCall.spills, readSaved, slot, StackWords.slot, Call.ret])
  have endSP : word v 4 + 80 = c.rsp+8 := by rw [sp]; change c.rsp-72+80 = c.rsp+8; bv_omega
  have finish : ∃ o, (block 8 Fn.bsearch.b8 v m []).blockStep image = .done o ∧
      c.Returns o ∧ word o.values 0 = word v 5 ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup, Fn.bsearch.b8_eval]
    have addrs := registers
    unfold word at addrs endSP
    erw [addrs 24 6 (by decide), addrs 32 5 (by decide), addrs 40 4 (by decide),
      addrs 48 3 (by decide), addrs 56 2 (by decide), addrs 64 1 (by decide), addrs 72 0 (by decide)]
    simp only [rd,target,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl, ⟨rfl, endSP, ⟨val 6 (by decide), val 5 (by decide), val 4 (by decide),
      val 3 (by decide), val 2 (by decide), val 1 (by decide), controls⟩⟩, rfl,rfl⟩
  obtain ⟨o, step, post⟩ := finish
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (Fn.bsearch.counts 8).length ≤ 9),post⟩

/-- Complete binary search for the engine's comparator and sixteen-byte
TokenIndex records. Includes every push, load, real comparison and return. -/
theorem within : SatisfiesWithin image "bsearch" searchSpec (fun c => 25 + c.depth*(7*c.key.length+36)) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩, ret, width, cmp, small, room, data⟩
  obtain ⟨u, entryStep, state, ctrl⟩ := entry_block c room width cmp
  obtain ⟨w,m,loop,result,sp,control,kept⟩ := search_loop c.view u _ [] 0 c.view.size c.depth
    (initial_layout c room data) state (by omega) small
  obtain ⟨o, done_, returns, value, mem⟩ := epilogue c w m room ret sp (control.trans ctrl) kept
  have entry : Thread.enterFn image "bsearch" c.args c.mem [] = some (block 0 Fn.bsearch.b0 c.args c.mem []) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  refine ⟨_,o,entry, (((StepsLe.blockAt lookup entryStep (by decide : max 1 (Fn.bsearch.counts 0).length ≤ 13)).trans loop).exec done_).mono ?_, returns, ?_, ?_⟩
  · change 13 + (3+c.depth*(7*c.key.length+36)) + 9 ≤ 25+c.depth*(7*c.key.length+36)
    omega
  · rw [value]; exact result
  · rw [mem]; exact (save_kept c.toCall c.spills c.mem).trans kept

theorem Result.null_iff {t : TableView} {value} (r : Result t 0 t.size value)
    (nonzero : ∀ i < t.size, t.cell i ≠ 0) :
    value = 0 ↔ ∀ i < t.size, t.key ≠ t.words i := by
  rcases r with ⟨z, absent⟩ | ⟨i, _, hi, ptr, eq⟩
  · exact ⟨fun _ j hj => absent j (Nat.zero_le _) (by omega), fun _ => z⟩
  · exact ⟨fun z => False.elim (nonzero i (by omega) (ptr.symm.trans z)),
      fun absent => False.elim (absent i (by omega) eq)⟩

/-- Costs for one vocabulary piece and for a pair of pieces joined by encode. -/
theorem release_costs (n : Nat) :
    (n ≤ 27 → 25+15*(7*n+36) ≤ 3400) ∧ (n ≤ 54 → 25+15*(7*n+36) ≤ 6235) := by omega

end ProvableZdr.Llama2c.Bsearch
