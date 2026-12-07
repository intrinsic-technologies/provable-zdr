import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.MapWeights

open X86Proofs LinuxUser LinuxUserProofs Composition Concrete Mallocng

/-- All histories at a mapper prefix, including alternative heap witnesses. -/
def PageAllowance (l : Launch) (ds : List Decision) (pages : Nat) : Prop :=
  ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ pages

theorem PageAllowance.travel {l ds turns pages} (h : PageAllowance l ds pages)
    (gap : NoReturn l ds turns) : PageAllowance l (ds ++ turns) pages := fun J ns k history =>
  h J ns k (Llama2c.Main.BuildTokenizerSampler.receiptsBeforeGap history gap)

/-- An actual malloc return prevents any nonempty travel node from ending at
    this prefix. Classifying the public call at that pop bounds every history. -/
theorem PageAllowance.malloc {l entry finish pages n} (h : PageAllowance l entry pages)
    (actual : ReturnedCall l entry finish (some n))
    (which : ∀ a req, ReturnedCall l a finish req → ∃ turns, a = entry ++ turns ∧ NoReturn l entry turns ∧ req = some n) :
    PageAllowance l finish (pages + Budget.need n) := by
  intro J ns k history
  generalize ending : finish = stop at history
  induction history with
  | start => exact Nat.zero_le _
  | @travel a H ns k prior turns gap ih =>
    cases turns with
    | nil => exact ih (by simpa using ending)
    | cons d rest =>
      exact (gap entry finish [] (by simpa using ending.symm)
        (by rw [ending]; simp) _ actual).elim
  | fixed prior returned _ _ charge _ =>
    subst_vars
    obtain ⟨turns,rfl,gap,eq⟩ := which _ _ returned
    cases eq
    exact Nat.le_trans charge.1 (Nat.add_le_add_right (h.travel gap _ _ _ prior) _)
  | encode prior returned _ _ charge _ =>
    subst_vars
    obtain ⟨turns,rfl,gap,eq⟩ := which _ _ returned
    cases eq
    exact Nat.le_trans charge.1 (Nat.add_le_add_right (h.travel gap _ _ _ prior) _)
  | free _ returned _ _ _ _ =>
    subst_vars
    obtain ⟨_,_,_,eq⟩ := which _ _ returned
    cases eq

/-- Chronological allocator pops and the ordinary decisions between them. -/
inductive MapperPops (l : Launch) : List Decision → List Decision → List Nat → Prop where
  | start (ds) : MapperPops l ds ds []
  | travel {ds a ns} (prior : MapperPops l ds a ns) (turns)
      (gap : NoReturn l a turns) : MapperPops l ds (a ++ turns) ns
  | malloc {ds a b ns n} (prior : MapperPops l ds a ns)
      (actual : ReturnedCall l a b (some n))
      (which : ∀ e req, ReturnedCall l e b req → ∃ turns, e = a ++ turns ∧ NoReturn l a turns ∧ req = some n) :
      MapperPops l ds b (ns ++ [n])

/-- Join independently checked allocator spans at their exact decision prefix. -/
theorem MapperPops.append {l ds mid finish left right}
    (before : MapperPops l ds mid left) (after_ : MapperPops l mid finish right) :
    MapperPops l ds finish (left ++ right) := by
  induction after_ with
  | start => simpa using before
  | travel _ turns gap ih => exact ih.travel turns gap
  | malloc _ actual which ih => simpa only [List.append_assoc] using ih.malloc actual which

/-- Scheduling can produce several public wrapper prefixes for one allocation.
    The stack bound excludes every interior pop, so each alias has the same allowance. -/
theorem MapperPops.atFirstRet {l ds entry now ns n d}
    (prior : MapperPops l ds entry ns) (actual : ReturnedCall l entry (now ++ [d]) (some n))
    (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l entry) (anchor : entry <+: now)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (bound : ∀ p, entry <+: p → p <+: now →
      (reg (atPrefix l p) .rsp).toNat ≤ (reg (atPrefix l entry) .rsp).toNat)
    (wrapper : ∀ p, entry <+: p → p <+: now → ∀ pc req, AtPC l (atPrefix l p) pc →
      publicRequest (atPrefix l p) pc = some req →
      reg (atPrefix l p) .rsp = reg (atPrefix l entry) .rsp ∧ req = some n) :
    MapperPops l ds (now ++ [d]) (ns ++ [n]) := by
  apply prior.malloc actual
  intro a req ret
  obtain ⟨ts,ne,ending⟩ := ret.interval
  have sub : a <+: now ++ [d] := ⟨ts,ending.symm⟩
  have short : a.length < (now ++ [d]).length := by
    have := List.length_pos_iff.mpr ne
    rw [ending,List.length_append]; omega
  have before := List.prefix_of_prefix_length_le sub (List.prefix_append now [d]) (by simp at short; omega)
  obtain ⟨pc,at_,size⟩ := ret.entry
  by_cases early : a.length < entry.length
  · obtain ⟨seen,lower,upper,pop⟩ := closed a
      (List.prefix_of_prefix_length_le before anchor (Nat.le_of_lt early)) early ⟨pc,req,at_,size⟩
    obtain ⟨mid,hm⟩ := lower
    obtain ⟨rest,hr⟩ := (upper.trans anchor).trans (List.prefix_append now [d])
    have strict := (upper.trans anchor).length_le
    have nonempty : rest ≠ [] := by
      intro empty
      rw [empty,List.append_nil] at hr
      have := congrArg List.length hr
      simp at this
      omega
    rw [←hm] at hr pop
    exact (ret.first mid rest hr.symm nonempty pop).elim
  · have lower := List.prefix_of_prefix_length_le anchor before (Nat.le_of_not_gt early)
    have sizeEq := (wrapper a lower before pc req at_ size).2
    obtain ⟨turns,rfl⟩ := lower
    refine ⟨turns,rfl,Llama2c.Main.BuildTokenizerSampler.noReturnOfMain closed ?_,sizeEq⟩
    intro e b lo eb end_ _ pub popped
    obtain ⟨addr,q,atE,request⟩ := pub
    have rsp := (wrapper e lo (eb.trans (end_.trans before)) addr q atE request).1
    have top := bound b (lo.trans eb) (end_.trans before)
    rw [popped,rsp,BitVec.toNat_add,Nat.mod_eq_of_lt (by simpa using room)] at top
    simp at top
    omega

/-- The next mapper malloc starts with the preceding calls closed. Scheduler
    aliases of the current wrapper share its stack pointer and saved word. -/
theorem closedAtMapperPop {l entry now d}
    (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l entry) (anchor : entry <+: now)
    (actual : Llama2c.Main.BuildTokenizerSampler.poppedAt l entry (now ++ [d]))
    (alias : ∀ a, entry <+: a → a <+: now → Llama2c.Main.BuildTokenizerSampler.publicAt l a →
      reg (atPrefix l a) .rsp = reg (atPrefix l entry) .rsp ∧
      memLoad (atPrefix l a).external (reg (atPrefix l a) .rsp) 64 =
        memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64) :
    Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l (now ++ [d]) := by
  intro a sub shorter pub
  have prior := List.prefix_of_prefix_length_le sub (List.prefix_append now [d]) (by
    simp only [List.length_append,List.length_singleton] at shorter
    omega)
  by_cases early : a.length < entry.length
  · obtain ⟨seen,lower,upper,pop⟩ := closed a
      (List.prefix_of_prefix_length_le prior anchor (Nat.le_of_lt early)) early pub
    exact ⟨seen,lower,(upper.trans anchor).trans (List.prefix_append now [d]),pop⟩
  · obtain ⟨rsp,word⟩ := alias a
      (List.prefix_of_prefix_length_le anchor prior (Nat.le_of_not_gt early)) prior pub
    exact ⟨_,sub,List.prefix_refl _,actual.1.trans (congrArg (· + 8) rsp.symm),
      actual.2.trans word.symm⟩

theorem MapperPops.allowance {l ds finish ns pages} (walk : MapperPops l ds finish ns)
    (initial : PageAllowance l ds pages) :
    PageAllowance l finish (pages + (ns.map Budget.need).sum) := by
  induction walk with
  | start => simpa using initial
  | travel _ turns gap ih => exact ih.travel gap
  | malloc _ actual which ih =>
    simpa [Nat.add_assoc] using ih.malloc actual which

theorem mapperReceiptBound {l ds finish} (walk : MapperPops l ds finish Concrete.weights)
    (initial : PageAllowance l ds (Budget.need 1264)) :
    ∀ J ns k, Receipts l finish J ns k →
      J.dataPages ≤ (([1264] ++ Concrete.weights).map Budget.need).sum := by
  simpa [PageAllowance] using walk.allowance initial

end ProvableZdr.Llama2c.MapWeights
