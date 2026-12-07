import ProvableZdr.Llama2c.Img.Evals335
import ProvableZdr.Llama2c.Img.Evals336
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Memcpy1
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File
import ProvableZdr.Llama2c.Musl.Fn.MemchrSearch

/-! # `string_read(f, buf, 1)` on vsscanf's FILE

From the cookie `src + pos`, `memchr(src + pos, 0, 257)` finds the NUL `k`
bytes on (`k = min (|s| - pos) 257`), `memcpy` copies `min k 1` bytes to `buf`,
and the FILE's `rpos`, `rend` and cookie move to `src + pos + min k 1`,
`src + pos + k` and `src + pos + k`. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-! ## memchr with DF -/

def memchrSpec : FnSpec KernelData :=
  { Memchr.searchSpec with post := fun c o => Memchr.searchSpec.post c o ∧ o.values[22] = c.args[22] }

theorem memchr_within : SatisfiesWithin image "memchr" memchrSpec (fun c => 9 * c.stop + 53) :=
  Memchr.search_within.post_and (fun c args m t o pre ent run _ => by
    obtain ⟨⟨rfl, rfl⟩, -⟩ := pre
    exact memchr_keeps_df ent run)

/-- memchr's stack: its return slot at `B + 8` and the word below it, in an
80-byte frame at `B`, apart from the bytes searched. -/
theorem room_of_frame {m : KernelData} {B : BitVec 64} (fr : Region m B 80) {args : Regs}
    (h4 : word args 4 = B + 8#64) (ret : (memLoad m (B + 8#64) 64).toNat < Memory.userLimit)
    {p : BitVec 64} {n d : Nat} (apart : ∀ i ≤ d, i < n → Apart m (p + BitVec.ofNat 64 i) 1 B 8) :
    Memchr.SearchRoom ⟨args, m⟩ p n d := by
  have e : B + 8#64 - 8 = B := by bv_omega
  have rsp : Call.rsp ⟨args, m⟩ = B + 8#64 := h4
  have rr : Call.Returnable ⟨args, m⟩ := by
    refine ⟨?_, ?_⟩
    · rw [rsp]; exact fr.rdL rfl (by decide)
    · change (memLoad m (Call.rsp ⟨args, m⟩) 64).toNat < _; rw [rsp]; exact ret
  refine ⟨rr, fun j _ _ => ⟨⟨rr, ?_, ?_, ?_⟩, fun i _ hi hn => ?_⟩⟩
  · change Readable m (Call.rsp ⟨args, m⟩ - 8) 8; rw [rsp, e]; exact fr.rd0L rfl (by decide)
  · change Writable code m (Call.rsp ⟨args, m⟩ - 8) 8; rw [rsp, e]; exact fr.wr0L rfl (by decide)
  · change Apart m (Call.rsp ⟨args, m⟩) 8 (Call.rsp ⟨args, m⟩ - 8) 8; rw [rsp, e]
    have := fr.apartAt 8 8 0 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa using this
  · change Apart m _ 1 (Call.rsp ⟨args, m⟩ - 8) 8; rw [rsp, e]; exact apart i hi hn

/-- Bytes of a range apart from a range are apart from its parts. -/
theorem Apart.within {m : KernelData} {x y : BitVec 64} {n l : Nat} (h : Apart m x n y l)
    (hx : x.toNat + n ≤ Memory.userLimit) (hy : y.toNat + l ≤ Memory.userLimit)
    {x' y' : BitVec 64} {n' l' : Nat} (h1 : x.toNat ≤ x'.toNat) (h2 : x'.toNat + n' ≤ x.toNat + n)
    (h3 : y.toNat ≤ y'.toNat) (h4 : y'.toNat + l' ≤ y.toNat + l) : Apart m x' n' y' l' :=
  ((h.sub hy h3 h4).symm.sub hx h1 h2).symm

theorem Apart.shorter {m : KernelData} {x y : BitVec 64} {n l n' : Nat} (h : Apart m x n y l)
    (hn : n' ≤ n) : Apart m x n' y l := fun i hi => h i (by omega)

/-! ## string_read -/

set_option maxRecDepth 8192 in
theorem lookupStringRead : image.func "string_read" = some (Fn.string_read.ir place_string_read) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.string_read.fn, place_string_read⟩)
    (i := entries.findIdx (fun e => e.fn.name == "string_read")) rfl

structure ReadCall extends Call where
  src : BitVec 64
  bs : List UInt8
  s : SF
  pos : Nat

/-- Bytes from the cookie to the NUL, capped at 257. -/
def ReadCall.k (c : ReadCall) : Nat := min (c.bs.length - c.pos) 257
/-- Bytes copied. -/
def ReadCall.n (c : ReadCall) : Nat := min c.k 1

def ReadCall.after (c : ReadCall) : SF :=
  { c.s with rpos := c.src + BitVec.ofNat 64 (c.pos + c.n), rend := c.src + BitVec.ofNat 64 (c.pos + c.k),
             cookie := c.src + BitVec.ofNat 64 (c.pos + c.k) }

def readSpec : FnSpec KernelData where
  Ctx := ReadCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ v[22].get 1 = 0 ∧
    Sep m (word v 7) 232 (c.rsp - 72) 80 ∧ Live m (word v 7) c.src c.s ∧
    c.s.cookie = c.src + BitVec.ofNat 64 c.pos ∧ c.pos ≤ c.bs.length ∧
    Piece m c.src c.bs ∧ Apart m c.src (c.bs.length + 1) (c.rsp - 72) 80 ∧
    word v 2 = 1 ∧ Writable code m (word v 6) 1 ∧ Apart m (word v 6) 1 (c.rsp - 72) 80 ∧
    Apart m (word v 6) 1 (word v 7) 232
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    word o.values 0 = BitVec.ofNat 64 c.n ∧ Live o.store (word c.args 7) c.src c.after ∧
    (c.n = 1 → memLoad o.store (word c.args 6) 8 = memLoad c.mem (c.src + BitVec.ofNat 64 c.pos) 8) ∧
    KeptBytes c.mem o.store [(c.rsp - 72, 72), (word c.args 7, 232), (word c.args 6, c.n)]

attribute [local irreducible] X86Proofs.memStore

theorem pcMemchrRet : place_string_read.pc Fn.string_read.code 17 = 4243195#64 := by decide +kernel
theorem pcMemcpyRet : place_string_read.pc Fn.string_read.code 29 = 4243233#64 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem read_within : SatisfiesWithin image "string_read" readSpec (fun c => 9 * c.k + 120) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, df, sep, live, cookie, posLe, piece, srcApart, len, wdst, dstApart, dstFile⟩
  change ReadCall at c
  have fr := sep.right
  obtain ⟨-, -⟩ := (fr.base_toNat (by decide) : 72 ≤ c.rsp.toNat ∧ _)
  have rsp : c.rsp = (c.rsp - 72) + 72#64 := by bv_omega
  generalize hB : c.rsp - 72 = B at fr sep srcApart dstApart rsp
  have entry : Thread.enterFn image "string_read" c.args c.mem [] =
      some ⟨"string_read", 0, 0, ⟨c.args, Fn.string_read.b0 place_string_read, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupStringRead]; rfl
  have g4 : Value.get 64 c.args[4] = B + 72#64 := rsp
  have g2 : Value.get 64 c.args[2] = 1#64 := len
  generalize hp : word c.args 7 = p at sep live dstFile
  have g7 : Value.get 64 c.args[7] = p := hp
  have kpos := piece.nonnull
  have plow := piece.low
  rcases (show c.k < 257 ∨ c.k = 257 by unfold ReadCall.k; omega) with hk | hk
  · refine within_of_runs entry ?_
    apply Runs.mono
    apply Runs.stepK lookupStringRead 9
    · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b0_eval]
      scan_simp [g2, g4, g7, fr.wrL, Thread.enter_of_func lookupStringRead, Fn.string_read.ir]
      rfl
    apply Runs.callK memchr_within (c := ⟨⟨_, _⟩, c.k⟩) lookupStringRead 8
    · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b1_eval]
      scan_simp [g2, g4, g7, fr.wrL, sep.out, sep.left.rdL, live.cookie, cookie, pcMemchrRet]
      rfl
    · refine ⟨⟨rfl, rfl⟩, Piece.span (piece.kept (W := [(B, 80)]) ?kp ?ap) posLe,
        room_of_frame (p := c.src + BitVec.ofNat 64 c.pos) (n := 257) (d := c.k)
          (fr.ofSpace (by simp only [space_memStore])) rfl ?ret ?apart⟩
      case kp => kept_chain fr
      case ap => simpa using srcApart
      case ret => scan_simp [fr.hitL]; decide
      case apart =>
        intro i hi hn
        have kle : c.k ≤ c.bs.length - c.pos := by unfold ReadCall.k; omega
        have e := toNat_add_ofNat plow (show c.pos + i < c.bs.length + 1 by omega)
        rw [← Memchr.addOffset] at e
        refine Apart.of_space' (by simp only [space_memStore]) (Apart.within srcApart plow fr.low ?_ ?_ ?_ ?_)
        all_goals first | (rw [e]; omega) | omega
    · rintro o' ⟨⟨⟨tag, orsp, keep⟩, mem, ans⟩, odf⟩
      simp only [CalleeSavedKept, Call.ret, Call.rsp, word, Memchr.answer, Memchr.SearchCall.count,
        Memchr.SearchCall.stop, Memchr.spilled] at tag orsp keep ans odf mem
      dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        value_get_mk] at tag orsp keep ans odf mem
      simp only [value_get_mk, add_add_lit, BitVec.reduceAdd, BitVec.reduceToNat, hk, ↓reduceIte]
        at tag orsp keep ans odf mem
      obtain ⟨v3, v5, v12, v13, v14, v15, vctl⟩ := keep
      have kle : c.k ≤ c.bs.length - c.pos := by unfold ReadCall.k; omega
      have ne0 : c.src + (BitVec.ofNat 64 c.pos + BitVec.ofNat 64 c.k) ≠ 0#64 := by
        intro h
        rw [← BitVec.ofNat_add] at h
        have e := toNat_add_ofNat plow (show c.pos + c.k < c.bs.length + 1 by omega)
        rw [h] at e
        simp at e; omega
      have hsub : c.src + (BitVec.ofNat 64 c.pos + BitVec.ofNat 64 c.k) - (c.src + BitVec.ofNat 64 c.pos) =
          BitVec.ofNat 64 c.k := by bv_omega
      have hkn : (BitVec.ofNat 64 c.k).toNat = c.k := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have cmov : (if (!(decide (c.k < 1) || BitVec.ofNat 64 c.k == 1#64)) = true then 1#64
          else BitVec.ofNat 64 c.k) = BitVec.ofNat 64 c.n := by
        unfold ReadCall.n
        by_cases h0 : c.k = 0
        · rw [h0]; decide
        by_cases h1 : c.k = 1
        · rw [h1]; decide
        · have : (BitVec.ofNat 64 c.k == 1#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h; apply h1
            have := congrArg BitVec.toNat h; rw [hkn] at this; simpa using this
          simp [this, show ¬ c.k < 1 by omega, show min c.k 1 = 1 by omega]
      have hn1 : c.n ≤ 1 := by unfold ReadCall.n; omega
      have hnn : (BitVec.ofNat 64 c.n).toNat = c.n := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hn01 : BitVec.ofNat 64 c.n = 0#64 ∨ BitVec.ofNat 64 c.n = 1#64 := by
        rcases (show c.n = 0 ∨ c.n = 1 by omega) with h | h <;> rw [h] <;> simp
      refine ⟨?acc, _, by simp only [Thread.enter_of_func lookupStringRead, Fn.string_read.ir,
        Table.reduceGet?, Option.map_some]; rfl, ?run2⟩
      case acc =>
        rw [tag]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq]
      case run2 =>
        rcases mem with hm | hm <;> rw [hm]
        all_goals
          apply Runs.stepK lookupStringRead 2
          · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b2_eval]
            scan_simp [ans, ne0, Thread.enter_of_func lookupStringRead, Fn.string_read.ir]
            rfl
          apply Runs.stepK lookupStringRead 3
          · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b3_eval]
            scan_simp [ans, v14, hsub, Thread.enter_of_func lookupStringRead, Fn.string_read.ir]
            rfl
          apply Runs.callK memcpy1_within (c := ⟨_, _⟩) lookupStringRead 7
          · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b4_eval]
            scan_simp [ans, v13, v14, v15, hkn, orsp, fr.wrL, pcMemcpyRet, cmov]
            rfl
          · refine ⟨⟨rfl, rfl⟩, ?r, ?l, ?d, ?b⟩
            all_goals call_norm
            case r => exact ⟨fr.rdL (by simp only [space_memStore]) (by decide), by scan_simp [fr.hitL]; decide⟩
            case l => exact hn01
            case d => rw [odf]; exact df
            case b =>
              intro _
              refine ⟨readOfSpace (by simp only [space_memStore]) (piece.readByte c.pos (by omega)), writeOfSpace (by simp only [space_memStore]) wdst, ?_⟩
              have e8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_ofNat fr.read.1 (show 8 < 80 by decide)
              refine Apart.of_space' (by simp only [space_memStore]) (Apart.within dstApart.symm fr.low wdst.1 ?_ ?_ ?_ ?_)
              all_goals first | omega | (rw [e8]; omega) | exact Nat.le_refl _
          · intro o2 post2
            obtain ⟨⟨tag2, rsp2, keep2⟩, df2, kept2, byte2⟩ := post2
            call_norm at tag2 rsp2 keep2 df2 kept2 byte2
            rw [hnn] at kept2
            obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep2
            have dA' : Apart c.mem (Value.get 64 c.args[6]) c.n B 80 := Apart.shorter dstApart hn1
            have dF' : Apart c.mem (Value.get 64 c.args[6]) c.n p 232 := Apart.shorter dstFile hn1
            have hs2 : Memory.space o2.store = Memory.space c.mem := by
              rw [kept2.space]; simp only [space_memStore]
            have rret : (memLoad c.mem (B + 72#64) 64).toNat < Memory.userLimit := by
              have := ret.2; unfold Call.ret at this; rw [rsp] at this; exact this
            refine ⟨?acc2, _, by simp only [Thread.enter_of_func lookupStringRead, Fn.string_read.ir,
              Table.reduceGet?, Option.map_some]; rfl, ?run3⟩
            case acc2 => rw [tag2]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq]
            case run3 =>
              apply Runs.doneK lookupStringRead 13
              · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b5_eval]
                scan_simp [w3, w5, w12, w13, w14, w15, rsp2, v3, v5, v12, v13, v14, v15, orsp, hs2,
                  sep.left.wrL, sep.symm.out, fr.rdL, fr.skipB0L, kept2.loadL (fr.ofSpace (by simp only [space_memStore]))
                    (Apart.of_space' (by simp only [space_memStore]) dA'), fr.skipL, fr.hitL, rret]
                rfl
              · have hret : c.ret = memLoad c.mem (B + 72#64) 64 := by unfold Call.ret; rw [rsp]
                refine ⟨⟨?qtag, ?qrsp, ?qcs⟩, ?qdf, ?qax, ?qlive, ?qbyte, ?qkept⟩
                case qtag => rw [hret]
                case qrsp => call_norm; rw [g4]; bv_omega
                case qcs =>
                  call_norm
                  simp only [true_and]
                  simp only [savedControls] at wctl vctl ⊢
                  dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
                    List.getElem_cons_zero] at wctl vctl ⊢
                  rw [wctl, vctl]
                case qdf =>
                  dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
                  rw [df2, odf]
                case qax => call_norm
                case qlive =>
                  rw [hp]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals
                    scan_simp [ReadCall.after, BitVec.ofNat_add, hs2, sep.left.skipL, sep.left.hitL,
                      sep.left.skipA0L,
                      kept2.loadL (sep.left.ofSpace (by simp only [space_memStore]))
                        (Apart.of_space' (by simp only [space_memStore]) dF'),
                      kept2.loadL0 (sep.left.ofSpace (by simp only [space_memStore]))
                        (Apart.of_space' (by simp only [space_memStore]) dF'),
                      sep.out, sep.outA0, sep.outB0, sep.outAB0, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
                      live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend,
                      live.shlim, live.shcnt]
                case qbyte =>
                  intro hn1'
                  have pa : Apart c.mem (c.src + BitVec.ofNat 64 c.pos) 1 B 80 := by
                    have e := toNat_add_ofNat plow (show c.pos < c.bs.length + 1 by omega)
                    refine Apart.within srcApart plow fr.low ?_ ?_ (Nat.le_refl _) (Nat.le_refl _)
                    all_goals omega
                  have pl : (c.src + BitVec.ofNat 64 c.pos).toNat + 1 ≤ Memory.userLimit := by
                    rw [toNat_add_ofNat plow (show c.pos < c.bs.length + 1 by omega)]; omega
                  have dF' : Apart c.mem (Value.get 64 c.args[6]) 1 p 232 := dstFile
                  have wl : (Value.get 64 c.args[6]).toNat + 1 ≤ Memory.userLimit := wdst.1
                  simp only [word]
                  scan_simp [sep.left.outRead dF' wl, hs2]
                  rw [byte2 (by rw [hn1']; rfl)]
                  scan_simp [fr.outRead pa pl, fr.outRead0 pa pl]
                case qkept =>
                  have fr72 : Region c.mem B 72 := by simpa using fr.sub 0 72 (by decide) (by decide)
                  have e : [(c.rsp - 72, 72), (word c.args 7, 232), (word c.args 6, c.n)] =
                      [(B, 72), (p, 232), (Value.get 64 c.args[6], c.n)] := by rw [hB, hp]; rfl
                  rw [e]
                  refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
                  refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
                  refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
                  refine KeptBytes.absorb ?_ kept2 ?_
                  · kept_chain fr72
                  · intro w hw; simp only [List.mem_singleton] at hw; subst hw
                    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                      Nat.le_refl _, Nat.le_refl _, by
                        have w1 : (Value.get 64 c.args[6]).toNat + 1 ≤ Memory.userLimit := wdst.1
                        dsimp only; omega⟩
              · decide
          all_goals decide
    all_goals first | decide | (dsimp only; omega)
  · refine within_of_runs entry ?_
    apply Runs.mono
    apply Runs.stepK lookupStringRead 9
    · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b0_eval]
      scan_simp [g2, g4, g7, fr.wrL, Thread.enter_of_func lookupStringRead, Fn.string_read.ir]
      rfl
    apply Runs.callK memchr_within (c := ⟨⟨_, _⟩, c.k⟩) lookupStringRead 8
    · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b1_eval]
      scan_simp [g2, g4, g7, fr.wrL, sep.out, sep.left.rdL, live.cookie, cookie, pcMemchrRet]
      rfl
    · refine ⟨⟨rfl, rfl⟩, Piece.span (piece.kept (W := [(B, 80)]) ?kp ?ap) posLe,
        room_of_frame (p := c.src + BitVec.ofNat 64 c.pos) (n := 257) (d := c.k)
          (fr.ofSpace (by simp only [space_memStore])) rfl ?ret ?apart⟩
      case kp => kept_chain fr
      case ap => simpa using srcApart
      case ret => scan_simp [fr.hitL]; decide
      case apart =>
        intro i hi hn
        have kle : c.k ≤ c.bs.length - c.pos := by unfold ReadCall.k; omega
        have e := toNat_add_ofNat plow (show c.pos + i < c.bs.length + 1 by omega)
        rw [← Memchr.addOffset] at e
        refine Apart.of_space' (by simp only [space_memStore]) (Apart.within srcApart plow fr.low ?_ ?_ ?_ ?_)
        all_goals first | (rw [e]; omega) | omega
    · rintro o' ⟨⟨⟨tag, orsp, keep⟩, mem, ans⟩, odf⟩
      simp only [CalleeSavedKept, Call.ret, Call.rsp, word, Memchr.answer, Memchr.SearchCall.count,
        Memchr.SearchCall.stop, Memchr.spilled] at tag orsp keep ans odf mem
      dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        value_get_mk] at tag orsp keep ans odf mem
      simp only [value_get_mk, add_add_lit, BitVec.reduceAdd, BitVec.reduceToNat, hk, Nat.lt_irrefl,
        ↓reduceIte] at tag orsp keep ans odf mem
      obtain ⟨v3, v5, v12, v13, v14, v15, vctl⟩ := keep
      have hn : c.n = 1 := by unfold ReadCall.n; omega
      refine ⟨?acc, _, by simp only [Thread.enter_of_func lookupStringRead, Fn.string_read.ir,
        Table.reduceGet?, Option.map_some]; rfl, ?run2⟩
      case acc =>
        rw [tag]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq]
      case run2 =>
        rcases mem with hm | hm <;> rw [hm]
        all_goals
          apply Runs.stepK lookupStringRead 2
          · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b2_eval]
            scan_simp [ans, Thread.enter_of_func lookupStringRead, Fn.string_read.ir]
            rfl
          apply Runs.callK memcpy1_within (c := ⟨_, _⟩) lookupStringRead 7
          · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b4_eval]
            scan_simp [v3, v12, v13, v14, v15, orsp, fr.wrL, pcMemcpyRet]
            rfl
          · refine ⟨⟨rfl, rfl⟩, ?r, ?l, ?d, ?b⟩
            all_goals call_norm
            case r => exact ⟨fr.rdL (by simp only [space_memStore]) (by decide), by scan_simp [fr.hitL]; decide⟩
            case l => exact Or.inr rfl
            case d => rw [odf]; exact df
            case b =>
              intro _
              refine ⟨readOfSpace (by simp only [space_memStore]) (piece.readByte c.pos (by omega)), writeOfSpace (by simp only [space_memStore]) wdst, ?_⟩
              have e8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_ofNat fr.read.1 (show 8 < 80 by decide)
              refine Apart.of_space' (by simp only [space_memStore]) (Apart.within dstApart.symm fr.low wdst.1 ?_ ?_ ?_ ?_)
              all_goals first | omega | (rw [e8]; omega) | exact Nat.le_refl _
          · intro o2 post2
            obtain ⟨⟨tag2, rsp2, keep2⟩, df2, kept2, byte2⟩ := post2
            call_norm at tag2 rsp2 keep2 df2 kept2 byte2
            obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep2
            have dA' : Apart c.mem (Value.get 64 c.args[6]) 1 B 80 := dstApart
            have dF' : Apart c.mem (Value.get 64 c.args[6]) 1 p 232 := dstFile
            have hs2 : Memory.space o2.store = Memory.space c.mem := by
              rw [kept2.space]; simp only [space_memStore]
            have rret : (memLoad c.mem (B + 72#64) 64).toNat < Memory.userLimit := by
              have := ret.2; unfold Call.ret at this; rw [rsp] at this; exact this
            refine ⟨?acc2, _, by simp only [Thread.enter_of_func lookupStringRead, Fn.string_read.ir,
              Table.reduceGet?, Option.map_some]; rfl, ?run3⟩
            case acc2 => rw [tag2]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq]
            case run3 =>
              apply Runs.doneK lookupStringRead 13
              · rw [Thread.blockStep_enter lookupStringRead, Fn.string_read.b5_eval]
                scan_simp [w3, w5, w12, w13, w14, w15, rsp2, v3, v5, v12, v13, v14, v15, orsp, hs2,
                  sep.left.wrL, sep.symm.out, fr.rdL, fr.skipB0L, kept2.loadL (fr.ofSpace (by simp only [space_memStore]))
                    (Apart.of_space' (by simp only [space_memStore]) dA'), fr.skipL, fr.hitL, rret]
                rfl
              · have hret : c.ret = memLoad c.mem (B + 72#64) 64 := by unfold Call.ret; rw [rsp]
                refine ⟨⟨?qtag, ?qrsp, ?qcs⟩, ?qdf, ?qax, ?qlive, ?qbyte, ?qkept⟩
                case qtag => rw [hret]
                case qrsp => call_norm; rw [g4]; bv_omega
                case qcs =>
                  call_norm
                  simp only [true_and]
                  simp only [savedControls] at wctl vctl ⊢
                  dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
                    List.getElem_cons_zero] at wctl vctl ⊢
                  rw [wctl, vctl]
                case qdf =>
                  dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
                  rw [df2, odf]
                case qax => call_norm; exact (congrArg (BitVec.ofNat 64) hn).symm
                case qlive =>
                  rw [hp]
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  all_goals
                    scan_simp [ReadCall.after, hk, hn, BitVec.ofNat_add, hs2, sep.left.skipL, sep.left.hitL,
                      sep.left.skipA0L,
                      kept2.loadL (sep.left.ofSpace (by simp only [space_memStore]))
                        (Apart.of_space' (by simp only [space_memStore]) dF'),
                      kept2.loadL0 (sep.left.ofSpace (by simp only [space_memStore]))
                        (Apart.of_space' (by simp only [space_memStore]) dF'),
                      sep.out, sep.outA0, sep.outB0, sep.outAB0, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
                      live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend,
                      live.shlim, live.shcnt]
                case qbyte =>
                  intro hn1'
                  have pa : Apart c.mem (c.src + BitVec.ofNat 64 c.pos) 1 B 80 := by
                    have e := toNat_add_ofNat plow (show c.pos < c.bs.length + 1 by omega)
                    refine Apart.within srcApart plow fr.low ?_ ?_ (Nat.le_refl _) (Nat.le_refl _)
                    all_goals omega
                  have pl : (c.src + BitVec.ofNat 64 c.pos).toNat + 1 ≤ Memory.userLimit := by
                    rw [toNat_add_ofNat plow (show c.pos < c.bs.length + 1 by omega)]; omega
                  have dF' : Apart c.mem (Value.get 64 c.args[6]) 1 p 232 := dstFile
                  have wl : (Value.get 64 c.args[6]).toNat + 1 ≤ Memory.userLimit := wdst.1
                  simp only [word]
                  scan_simp [sep.left.outRead dF' wl, hs2]
                  rw [byte2 rfl]
                  scan_simp [fr.outRead pa pl, fr.outRead0 pa pl]
                case qkept =>
                  have fr72 : Region c.mem B 72 := by simpa using fr.sub 0 72 (by decide) (by decide)
                  have e : [(c.rsp - 72, 72), (word c.args 7, 232), (word c.args 6, c.n)] =
                      [(B, 72), (p, 232), (Value.get 64 c.args[6], 1)] := by rw [hB, hp, hn]; rfl
                  rw [e]
                  refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
                  refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
                  refine Region.keptStore sep.left ?_ (by simp) _ (by decide)
                  refine KeptBytes.absorb ?_ kept2 ?_
                  · kept_chain fr72
                  · intro w hw; simp only [List.mem_singleton] at hw; subst hw
                    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                      Nat.le_refl _, Nat.le_refl _, by
                        have w1 : (Value.get 64 c.args[6]).toNat + 1 ≤ Memory.userLimit := wdst.1
                        dsimp only; omega⟩
              · decide
          all_goals decide
    all_goals first | decide | (dsimp only; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
