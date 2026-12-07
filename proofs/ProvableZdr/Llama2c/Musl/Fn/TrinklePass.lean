import ProvableZdr.Llama2c.Musl.Fn.TrinkleStep

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

private theorem beats_iff {t u mask n i j site v m s w} (p : Probe t u mask n i j site v m s w) :
    t.beats i j ↔ 0 < ((word w 0).setWidth 32).toInt := by
  let x := (word w 0).setWidth 32
  have z : x=0 ↔ x.toInt=0 := ⟨fun eq => eq ▸ rfl,fun eq => BitVec.toInt_inj.mp (show x.toInt = (0 : BitVec 32).toInt from eq)⟩
  change (¬ List.Lex (· < ·) (t.words i) (t.words j) ∧ t.words i≠t.words j) ↔ _
  simp only [←p.lt,ne_eq,←p.eq]
  change (¬ x.toInt < 0 ∧ x≠0) ↔ _
  change (¬ x.toInt < 0 ∧ ¬ x=0) ↔ 0 < x.toInt
  rw [z]; omega

private theorem childTests {src t u prev rest nextMask path v m k}
    (ready : Reach src t path k v m (block 9 Fn.trinkle.b9 v m src.s)) (start : Layout t src.m)
    (forest : Forest 21 prev rest nextMask) (adjacent : prev.endIdx=u.start) (rankLT : u.rank<prev.rank)
    (live : AtTree t u (2^(prev.rank-u.rank)*nextMask+1) path.length v)
    (step : word v 3=cell t.base prev.root) (count : Counted t m path.length)
    (offset : memLoad m (t.sp+40) 64=BitVec.ofNat 64 (8*u.rank)) (branch : 2 ≤ u.rank)
    (within : u.endIdx ≤ t.root.endIdx) (length : path.length < 22)
    (positive : t.beats prev.root t.root.root) (room : k + 2*t.compareBound+29 ≤ t.passBound) :
    Pass src t u (prev::rest) (2^(prev.rank-u.rank)*nextMask+1) false path := by
  have pr := prev.root_inside; have ur := u.root_inside; have lim := forest.bits.1
  have prevIn : prev.root < t.root.endIdx := by omega
  obtain ⟨a,p,stepA,leftA⟩ := probeRight src.s ready.state.layout live step offset branch (by omega) prevIn within
  obtain ⟨afterR,countR⟩ := ready.probe p start live.sp (by omega) count
  obtain ⟨b,testR,keepR,dfR⟩ := childResult true a _ src.s
  simp only [↓reduceIte] at testR
  by_cases right : ((word a 0).setWidth 32).toInt < 0
  · rw [ite_eq_left right] at testR
    have next := afterR.same (StepsLe.blockAt lookup testR (by decide : max 1 (Fn.trinkle.counts 10).length ≤ 2)) dfR (keepCtrl keepR)
    have regs := p.reg.keep keepR
    have bs : word b 3=cell t.base prev.root := (congrArg (Value.get 64) keepR.1).trans stepA
    have bl : word b 14=cell t.base u.left.root := (congrArg (Value.get 64) keepR.2.2.2.2.2.1).trans leftA
    obtain ⟨a',q,stepQ⟩ := probeLeft src.s next.state.layout regs bs bl branch prevIn within
    obtain ⟨afterL,countL⟩ := next.probe q start regs.sp (by omega) countR
    obtain ⟨b',testL,keepL,dfL⟩ := childResult false a' _ src.s
    simp only [Bool.false_eq_true,↓reduceIte] at testL
    by_cases left : ((word a' 0).setWidth 32).toInt < 0
    · rw [ite_eq_left left] at testL
      have go := afterL.same (StepsLe.blockAt lookup testL (by decide : max 1 (Fn.trinkle.counts 12).length ≤ 2)) dfL (keepCtrl keepL)
      exact move go start forest adjacent rankLT (q.reg.keep keepL)
        ((congrArg (Value.get 64) keepL.1).trans stepQ) length
        ⟨positive,Or.inr (Or.inr ⟨p.lt.mp right,q.lt.mp left⟩)⟩ (by omega)
    · rw [ite_eq_right left] at testL
      have done_ := afterL.same (StepsLe.blockAt lookup testL (by decide : max 1 (Fn.trinkle.counts 12).length ≤ 2)) dfL (keepCtrl keepL)
      exact .stop (repair := true) (done_.weaken (by omega)) (q.reg.keep keepL) countL
        (.left rfl branch (fun lex => left (q.lt.mpr lex))) (by decide)
  · rw [ite_eq_right right] at testR
    have done_ := afterR.same (StepsLe.blockAt lookup testR (by decide : max 1 (Fn.trinkle.counts 10).length ≤ 2)) dfR (keepCtrl keepR)
    exact .stop (repair := true) (done_.weaken (by omega)) (p.reg.keep keepR) countR
      (.right rfl branch (fun lex => right (p.lt.mpr lex))) (by decide)

private theorem rankInt {x : BitVec 32} {r : Nat} (eq : x=BitVec.ofNat 32 r) (bound : r ≤ 21) :
    x.toInt=r := by
  subst x
  have val : (BitVec.ofNat 32 r).toNat=r := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [val]; omega),val]

private theorem withPrevious {src t u prev rest nextMask trust path v m}
    (ready : Reach src t path 3 v m (block 5 Fn.trinkle.b5 v m src.s)) (start : Layout t src.m)
    (forest : Forest 21 prev rest nextMask) (adjacent : prev.endIdx=u.start) (rankLT : u.rank<prev.rank)
    (live : AtHead t u (2^(prev.rank-u.rank)*nextMask+1) path.length trust v)
    (count : Counted t m path.length) (within : u.endIdx ≤ t.root.endIdx) (length : path.length < 22) :
    Pass src t u (prev::rest) (2^(prev.rank-u.rank)*nextMask+1) trust path := by
  have small := forest.bits.1
  obtain ⟨a,p,atA,bs,offset⟩ := probeStepson src.s ready.state.layout live (by omega) adjacent within
  obtain ⟨afterP,countP⟩ := ready.probe p start live.sp (by omega) count
  obtain ⟨b,test,keep,df⟩ := stepsonResult a _ src.s
  have atB := atA.keep keep
  by_cases end_ : ((word a 0).setWidth 32).toInt ≤ 0
  · rw [ite_eq_left end_] at test
    have done_ := afterP.same (StepsLe.blockAt lookup test (by decide : max 1 (Fn.trinkle.counts 6).length ≤ 2)) df (keepCtrl keep)
    exact stopTest done_ atB countP (.key (fun beats => by have := (beats_iff p).mp beats; omega))
      (by unfold Table.passBound; omega)
  · rw [ite_eq_right end_] at test
    have good : t.beats prev.root t.root.root := (beats_iff p).mpr (by omega)
    have bsB := (congrArg (Value.get 64) keep.1).trans bs
    have next := afterP.same (StepsLe.blockAt lookup test (by decide : max 1 (Fn.trinkle.counts 6).length ≤ 2)) df (keepCtrl keep)
    obtain ⟨c,tr,kc,dc⟩ := trustStep b _ src.s
    rw [atB.trusty] at tr
    have atC := atB.keep kc
    have bsC := (congrArg (Value.get 64) kc.1).trans bsB
    cases trust
    · simp only [Bool.false_eq_true,↓reduceIte,show (0 : BitVec 32) &&& 1=0 by decide] at tr
      have beforeRank := next.same (StepsLe.blockAt lookup tr (by decide : max 1 (Fn.trinkle.counts 7).length ≤ 2)) dc (keepCtrl kc)
      obtain ⟨d,testRank,kd,dd⟩ := rankTest c _ src.s
      rw [rankInt atC.rank (by omega)] at testRank
      have bsD := (congrArg (Value.get 64) kd.1).trans bsC
      by_cases leaf : u.rank ≤ 1
      · rw [ite_eq_left (by omega)] at testRank
        have go := beforeRank.same (StepsLe.blockAt lookup testRank (by decide : max 1 (Fn.trinkle.counts 8).length ≤ 2)) dd (keepCtrl kd)
        exact move go start forest adjacent rankLT (atC.toAtTree.keep kd) bsD length ⟨good,Or.inr (Or.inl leaf)⟩
          (by unfold Table.passBound; omega)
      · rw [ite_eq_right (by omega)] at testRank
        have go := beforeRank.same (StepsLe.blockAt lookup testRank (by decide : max 1 (Fn.trinkle.counts 8).length ≤ 2)) dd (keepCtrl kd)
        exact childTests go start forest adjacent rankLT (atC.toAtTree.keep kd) bsD countP offset (by omega)
          within length good (by unfold Table.passBound; omega)
    · simp only [↓reduceIte,show (1 : BitVec 32) &&& 1 ≠ 0 by decide] at tr
      have go := next.same (StepsLe.blockAt lookup tr (by decide : max 1 (Fn.trinkle.counts 7).length ≤ 2)) dc (keepCtrl kc)
      exact move go start forest adjacent rankLT atC.toAtTree bsC length ⟨good,Or.inl rfl⟩ (by unfold Table.passBound; omega)

/-- One complete guard-to-guard or guard-to-exit pass, including all short-circuit comparisons. -/
theorem pass (src : From) {t u earlier mask trust path} (state : State t src.m path)
    (forest : Forest 21 u earlier mask) (reg : AtHead t u mask path.length trust src.v)
    (within : u.endIdx ≤ t.root.endIdx) (capacity : path.length+earlier.length ≤ 22) :
    Pass src t u earlier mask trust path := by
  have small : path.length ≤ 22 := by omega
  obtain ⟨a,step,keep,df⟩ := guard src.v src.m src.s (reg.sp ▸ state.layout.write .count)
  have store : countMem src.v src.m = t.counted src.m path.length := by
    rw [countMem,Table.counted,reg.sp,reg.count,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  rw [reg.low,store] at step
  have ⟨new,count⟩ := afterGuard state small
  have frame := Table.retain src.m src.m _ state.layout (KeptBytes.refl ..)
    (spots := [.count]) (show KeptBytes src.m (t.counted src.m path.length) (t.ranges [.count]) from KeptBytes.store ..)
  have atA := reg.keep keep
  cases forest with
  | one u limited =>
    rw [ite_eq_left (show BitVec.ofNat 64 1 = 1 by decide)] at step
    have open_ : Reach src t path 3 a _ (block 18 Fn.trinkle.b18 a _ src.s) :=
      ⟨StepsLe.blockAt lookup step (by decide),new,frame,df,keepCtrl keep⟩
    obtain ⟨b,test,h,dfB⟩ := highZero a _ src.s (atA.sp ▸ new.layout.read .high) (atA.sp ▸ new.high)
    have ready := open_.same (StepsLe.blockAt lookup test (by decide : max 1 (Fn.trinkle.counts 18).length ≤ 2)) dfB (keepCtrl h)
    exact stopTest ready (atA.keep h) count .empty (by unfold Table.passBound; omega)
  | @cons t' prev rest nextMask prevForest adjacent rankLT =>
    have maskNe := (uncons_bits prevForest rankLT).1
    rw [ite_eq_right maskNe] at step
    have ready : Reach src t path 3 a _ (block 5 Fn.trinkle.b5 a _ src.s) :=
      ⟨StepsLe.blockAt lookup step (by decide),new,frame,df,keepCtrl keep⟩
    exact withPrevious ready state.layout prevForest adjacent rankLT atA count within
      (by simp only [List.length_cons] at capacity; omega)

end ProvableZdr.Llama2c.Trinkle
