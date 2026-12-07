import ProvableZdr.Llama2c.Deploy.Pages
import ProvableZdr.Spec.Llama2c.Statements
import LinuxUserProofs.VM.Launch

namespace ProvableZdr.Llama2c.Deploy.Admitted
open LinuxUser LinuxUser.Loader LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c
open ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Deploy

set_option maxRecDepth 8192

variable (gate : Prelude.Bytes.Chunked) (minor : Nat) (body : List UInt8)

abbrev root := Gate.withWeights (Gate.bootRoot gate minor) body

private def pageIds (first : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => (pageMap first n).toList.map Prod.snd ++ pageIds (first + n) ns

private theorem pageIds_range {first page : Nat} {ns : List Nat} (h : page ∈ pageIds first ns) :
    first ≤ page ∧ page < first + ns.sum := by
  induction ns generalizing first with
  | nil => simp [pageIds] at h
  | cons n ns ih =>
    rcases List.mem_append.mp h with h | h
    · have := pageMap_range h
      simp only [List.sum_cons]
      omega
    · have := ih h
      simp only [List.sum_cons]
      omega

private theorem pageIds_unique (ns : List Nat) (first : Nat) : (pageIds first ns).Nodup := by
  induction ns generalizing first with
  | nil => simp [pageIds]
  | cons n ns ih =>
    refine List.nodup_append.mpr ⟨pageMap_unique .., ih _, ?_⟩
    intro a ha b hb
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (pageMap_range ha).2 (pageIds_range hb).1)

private abbrev counts :=
  [BackingStore.pageCount gate.size, BackingStore.pageCount Gate.engineElf.size, tokPages,
   BackingStore.pageCount Gate.marker.size, ckptPages body]

private theorem pages_eq :
    (root gate minor body).tree.pages = pageIds 0 (counts gate body) := by rfl

theorem pages_allocated : (root gate minor body).tree.pages.all
    (root gate minor body).backing.allocated = true := by
  rw [List.all_eq_true, pages_eq]
  intro page hp
  have bound := (pageIds_range hp).2
  apply decide_eq_true
  change page < 0 + BackingStore.pageCount gate.size + BackingStore.pageCount Gate.engineElf.size +
    tokPages + BackingStore.pageCount Gate.marker.size + ckptPages body
  simpa only [counts, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.add_assoc] using bound

theorem pages_unique : (root gate minor body).tree.pages.Nodup := by
  rw [pages_eq]
  exact pageIds_unique ..

private abbrev tokFirst := 0 + BackingStore.pageCount gate.size + BackingStore.pageCount Gate.engineElf.size
private abbrev ckptFirst := tokFirst gate + tokPages + BackingStore.pageCount Gate.marker.size

private def putPages (old : Std.TreeMap Nat BackingStore.PageBytes) (first count : Nat)
    (byte : Nat → UInt8) :=
  (List.range count).foldl (fun ps i => ps.insert (first + i) (filePage byte i)) old

private theorem putPages_before (old : Std.TreeMap Nat BackingStore.PageBytes) (first count k : Nat)
    (byte : Nat → UInt8) (h : k < first) : (putPages old first count byte)[k]? = old[k]? := by
  unfold putPages
  rw [insertPages]
  simp [Nat.not_le.mpr h]

private theorem putPages_at (old : Std.TreeMap Nat BackingStore.PageBytes) (first count i : Nat)
    (byte : Nat → UInt8) (h : i < count) :
    (putPages old first count byte)[first + i]? = some (filePage byte i) := by
  unfold putPages
  rw [insertPages]
  simp [h]

private def bootPages :=
  let init := putPages {} 0 (BackingStore.pageCount gate.size) gate.getD
  let engine := putPages init (0 + BackingStore.pageCount gate.size)
    (BackingStore.pageCount Gate.engineElf.size) Gate.engineElf.getD
  let tok := putPages engine (tokFirst gate) tokPages tokBytes.getD
  putPages tok (tokFirst gate + tokPages) (BackingStore.pageCount Gate.marker.size)
    (fun k => Gate.marker.data[k]?.getD 0)

private theorem backing_pages : (root gate minor body).backing.pages =
    putPages (bootPages gate) (ckptFirst gate) (ckptPages body) (fun k => (ckptBytes body).getD k 0) := rfl

private theorem checkpoint_page {i : Nat} (hi : i < ckptPages body) :
    (root gate minor body).backing.pages[ckptFirst gate + i]? =
      some (filePage (fun k => (ckptBytes body).getD k 0) i) := by
  rw [backing_pages, putPages_at _ _ _ _ _ hi]

private theorem tokenizer_page {i : Nat} (hi : i < tokPages) :
    (root gate minor body).backing.pages[tokFirst gate + i]? = some (filePage tokBytes.getD i) := by
  have marker := Nat.add_lt_add_left hi (tokFirst gate)
  have model : tokFirst gate + i < ckptFirst gate := by unfold ckptFirst; omega
  rw [backing_pages, putPages_before _ _ _ _ _ model, bootPages,
    putPages_before _ _ _ _ _ marker, putPages_at _ _ _ _ _ hi]

/-- The engine's pages follow the gate's (`Gate.bootRoot`). -/
theorem engine_page {i : Nat} (hi : i < BackingStore.pageCount Gate.engineElf.size) :
    (root gate minor body).backing.pages[0 + BackingStore.pageCount gate.size + i]? =
      some (filePage Gate.engineElf.getD i) := by
  have tok : 0 + BackingStore.pageCount gate.size + i < tokFirst gate := by unfold tokFirst; omega
  have marker : 0 + BackingStore.pageCount gate.size + i < tokFirst gate + tokPages := by omega
  have model : 0 + BackingStore.pageCount gate.size + i < ckptFirst gate := by unfold ckptFirst; omega
  rw [backing_pages, putPages_before _ _ _ _ _ model, bootPages,
    putPages_before _ _ _ _ _ marker, putPages_before _ _ _ _ _ tok, putPages_at _ _ _ _ _ hi]

theorem files (lim : ResourceLimits) (sys user : List UInt8) (prog : Executable)
    (ch : Choice) (tid : Tid) :
    Files (build P prog input (deployment lim (root gate minor body) sys user) ch tid none)
      tid body 7 5 := by
  let l := deployment lim (root gate minor body) sys user
  let s := build P prog input l ch tid none
  have keep (p off : Nat) (hp : p < ckptFirst gate + ckptPages body)
      (ho : off < BackingStore.pageSize) :
      s.external.backing.read p off = (root gate minor body).backing.read p off :=
    built_read prog input l ch tid hp ho
  constructor
  · obtain ⟨task, ht, _⟩ := build_task prog input l ch tid none
    refine ⟨0, _, _, task, l.inherited.fsContext, rfl, rfl, rfl, ?_, ?_, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, ht, ?_, rfl⟩
    · rfl'
    · rfl'
    · change ((∅ : Std.TreeMap Tid Task).insert tid _).get? tid = some task at ht
      simp [Std.TreeMap.get?_eq_getElem?] at ht
      subst task
      rfl
  · rintro id bytes (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨Gate.metadata .regular 0o444, pageMap (ckptFirst gate) (ckptPages body),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i hi
        simp [Std.TreeMap.get?_eq_getElem?, pageMap_get, ckptPages, hi]
      · apply dense_read
        intro i hi
        have hp : i / BackingStore.pageSize < ckptPages body := page_inside hi
        have ho := Nat.mod_lt i (by decide : 0 < BackingStore.pageSize)
        rw [keep _ _ (Nat.add_lt_add_left hp _) ho, backing_read _ (checkpoint_page gate minor body hp) _ ho,
          filePage_byte, Nat.div_add_mod']
    · have len := chunkLength tokBytes
      refine ⟨Gate.metadata .regular 0o444, pageMap (tokFirst gate) tokPages,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · rw [len]
        rfl
      · intro i hi
        rw [len] at hi
        simp [Std.TreeMap.get?_eq_getElem?, pageMap_get, tokPages, hi]
      · rw [show tokPages = BackingStore.pageCount tokBytes.toList.length from congrArg _ len.symm]
        apply dense_read
        intro i hi
        rw [len] at hi
        have hp : i / BackingStore.pageSize < tokPages := page_inside hi
        have ho := Nat.mod_lt i (by decide : 0 < BackingStore.pageSize)
        have bound : tokFirst gate + i / BackingStore.pageSize < ckptFirst gate + ckptPages body := by
          unfold ckptFirst
          omega
        rw [keep _ _ bound ho, backing_read _ (tokenizer_page gate minor body hp) _ ho,
          filePage_byte, Nat.div_add_mod', chunkAt _ hi]

end ProvableZdr.Llama2c.Deploy.Admitted
