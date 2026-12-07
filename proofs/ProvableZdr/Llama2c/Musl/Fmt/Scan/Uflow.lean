import ProvableZdr.Llama2c.Img.Evals434
import ProvableZdr.Llama2c.Img.Evals435
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Toread
import ProvableZdr.Llama2c.Musl.Fmt.Scan.StringRead

/-! # `__uflow` on vsscanf's string FILE

`__toread`, then `f->read(f, &c, 1)` through the FILE's read slot, which holds
`string_read` (an indirect call the generator checks against the call-site table),
then the byte or EOF. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

set_option maxRecDepth 8192 in
theorem lookupUflow : image.func "__uflow" = some (Fn.__uflow.ir place___uflow) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__uflow.fn, place___uflow⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__uflow")) rfl

theorem symStringRead : place___uflow.sym "string_read" = 4243141#64 := by decide +kernel
theorem symStdioRead : (place___uflow.sym "__stdio_read").toNat = 4255532 := by decide +kernel
theorem dialectKey (cm : X86.UserProcess.CodeMap) (v : Value) :
    (dialect (σ := KernelData) cm).key v = (v.get 64).toNat := rfl
theorem userLimit_eq : Memory.userLimit = 140737488355328 := rfl
theorem pcToreadRet : place___uflow.pc Fn.__uflow.code 4 = 4256299#64 := by decide +kernel
theorem pcReadRet : place___uflow.pc Fn.__uflow.code 9 + 3#64 = 4256319#64 := by decide +kernel
theorem pcReadRet10 : place___uflow.pc Fn.__uflow.code 10 = 4256319#64 := by decide +kernel

/-- The FILE state after `__toread`. -/
def ReadCall.reset (c : ReadCall) : SF :=
  { c.s with rpos := c.src, rend := c.src, mode := (c.s.mode - 1) ||| c.s.mode }

def uflowSpec : FnSpec KernelData where
  Ctx := ReadCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ v[22].get 1 = 0 ∧
    Sep m (word v 7) 232 (c.rsp - 104) 112 ∧ Live m (word v 7) c.src c.s ∧
    c.s.cookie = c.src + BitVec.ofNat 64 c.pos ∧ c.pos ≤ c.bs.length ∧
    Piece m c.src c.bs ∧ Apart m c.src (c.bs.length + 1) (c.rsp - 104) 112 ∧
    Apart m c.src (c.bs.length + 1) (word v 7) 232
  post c o := c.Returns o ∧ o.values[22] = c.args[22] ∧
    word o.values 0 = (if c.n = 1 then (memLoad c.mem (c.src + BitVec.ofNat 64 c.pos) 8).setWidth 64
      else 4294967295#64) ∧
    Live o.store (word c.args 7) c.src { c.after with mode := (c.s.mode - 1) ||| c.s.mode } ∧
    KeptBytes c.mem o.store [(c.rsp - 104, 104), (word c.args 7, 232)]

set_option maxHeartbeats 20000000 in
theorem uflow_within : SatisfiesWithin image "__uflow" uflowSpec (fun c => 9 * c.k + 180) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, df, sep, live, cookie, posLe, piece, srcApart, srcFile⟩
  change ReadCall at c
  have fr := sep.right
  obtain ⟨-, -⟩ := (fr.base_toNat (by decide) : 104 ≤ c.rsp.toNat ∧ _)
  have rsp : c.rsp = (c.rsp - 104) + 104#64 := by bv_omega
  generalize hB : c.rsp - 104 = B at fr sep srcApart rsp
  generalize hp : word c.args 7 = p at sep live srcFile
  have entry : Thread.enterFn image "__uflow" c.args c.mem [] =
      some ⟨"__uflow", 0, 0, ⟨c.args, Fn.__uflow.b0 place___uflow, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupUflow]; rfl
  have g4 : Value.get 64 c.args[4] = B + 104#64 := rsp
  have g7 : Value.get 64 c.args[7] = p := hp
  have rret : (memLoad c.mem (B + 104#64) 64).toNat < Memory.userLimit := by
    have := ret.2; unfold Call.ret at this; rw [rsp] at this; exact this
  have plow := piece.low
  refine within_of_runs entry ?_
  apply Runs.mono
  apply Runs.callK toread_within (c := ⟨⟨_, _⟩, c.src, c.s⟩) lookupUflow 4
  · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b0_eval]
    scan_simp [g4, g7, fr.wrL, pcToreadRet]
    rfl
  · refine ⟨⟨rfl, rfl⟩, ?r, ?s, ?l⟩
    all_goals call_norm
    case r => exact ⟨fr.rdL (by simp only [space_memStore]) (by decide), by scan_simp [fr.hitL]; decide⟩
    case s =>
      rw [g7]
      refine (sep.subR 64 16 (by decide) (by decide)).ofSpace ?_
      simp only [space_memStore]
    case l =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals scan_simp [g7, sep.out, sep.outA0, live.flags, live.rpos, live.rend, live.wpos, live.wbase,
        live.read, live.buf, live.size, live.mode, live.lock, live.cookie, live.shend, live.shlim, live.shcnt]
  · intro o1 post1
    obtain ⟨⟨tag1, rsp1, keep1⟩, df1, ax1, live1, kept1⟩ := post1
    call_norm at tag1 rsp1 keep1 df1 ax1 live1 kept1
    simp only [g7] at live1 kept1
    obtain ⟨w3, w5, w12, w13, w14, w15, wctl⟩ := keep1
    have hs1 : Memory.space o1.store = Memory.space c.mem := by
      rw [kept1.space]; simp only [space_memStore]
    have k1 : KeptBytes c.mem (memStore o1.store (B + 72#64) 4256319#64) [(B, 104), (p, 232)] := by
      have f104 : Region c.mem B 104 := by simpa using fr.sub 0 104 (by decide) (by decide)
      refine Region.keptStore f104 ?_ (by simp) _ (by decide)
      refine KeptBytes.absorb ?_ kept1 ?_
      · kept_chain f104
      · intro w hw
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
        have e64 := toNat_add_ofNat fr.read.1 (show 64 < 112 by decide)
        rcases hw with rfl | rfl
        · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega, by have := fr.low; dsimp only; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _,
            sep.left.low⟩
    refine ⟨by rw [tag1]; scan_simp [fr.hitL, Frame.accepts, decide_eq_true_eq], _,
      by simp only [Thread.enter_of_func lookupUflow, Fn.__uflow.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
    apply Runs.mono (B' := 9 * c.k + 145)
    apply Runs.stepK lookupUflow 2
    · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b1_eval]
      scan_simp [ax1, Thread.enter_of_func lookupUflow, Fn.__uflow.ir]
      rfl
    apply Runs.callK read_within
      (c := ⟨⟨_, memStore o1.store (B + 72#64) 4256319#64⟩, c.src, c.bs, c.reset, c.pos⟩) lookupUflow 4
    · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b2_eval]
      scan_simp [w3, rsp1, hs1, live1.read, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.out, sep.outA0, sep.symm.out, dialectKey, functionEdges, List.map, symStringRead,
        symStdioRead, List.lookup_cons, List.lookup_nil, Nat.reduceBEq, Edge.eval, Cont.eval, userLimit_eq,
        pcReadRet]
      rfl
    · have hs2 : Memory.space (memStore o1.store (B + 72#64) 4256319#64) = Memory.space c.mem := by
        simp only [space_memStore]; exact hs1
      refine ⟨⟨rfl, rfl⟩, ?r, ?d, ?s, ?l, ?ck, posLe, ?pc, ?pa, ?n1, ?wb, ?ba, ?bf⟩
      all_goals call_norm
      case r => exact ⟨fr.rdL hs2 (by decide), by scan_simp [fr.hitL]; decide⟩
      case d => rw [df1]; exact df
      case s => exact (sep.subR0 80 (by decide) (by decide)).ofSpace hs2
      case l =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals scan_simp [ReadCall.reset, hs1, sep.out, sep.outA0, live1.flags, live1.rpos, live1.rend,
          live1.wpos, live1.wbase, live1.read, live1.buf, live1.size, live1.mode, live1.lock, live1.cookie,
          live1.shend, live1.shlim, live1.shcnt]
      case ck => simp only [ReadCall.reset, cookie]
      case pc =>
        refine piece.kept k1 (fun w hw => ?_)
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            (by dsimp only; omega)
        · exact srcFile
      case pa =>
        exact Apart.of_space' hs2 (Apart.within srcApart plow fr.low (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) (by omega))
      case n1 => rfl
      case wb => exact fr.wrL hs2 (by decide)
      case ba =>
        have := fr.apartAt 95 1 0 80 (by decide) (by decide) (by decide) (by decide) (by decide)
        exact Apart.of_space' hs2 (by simpa using this)
      case bf =>
        have e95 := toNat_add_ofNat fr.read.1 (show 95 < 112 by decide)
        exact Apart.of_space' hs2 (Apart.within sep.apart.symm fr.low sep.left.low (by omega) (by omega)
          (Nat.le_refl _) (Nat.le_refl _))
    · intro o2 post2
      obtain ⟨⟨tag2, rsp2, keep2⟩, df2, ax2, live2, byte2, kept2⟩ := post2
      call_norm at tag2 rsp2 keep2 df2 ax2 byte2 kept2 live2
      obtain ⟨u3, u5, u12, u13, u14, u15, uctl⟩ := keep2
      simp only [savedControls] at uctl wctl
      dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
        at u3 u5 u12 u13 u14 u15 uctl df2 wctl
      call_norm at uctl
      try simp only [Vector.getElem_push, regCount, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte] at uctl
      try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at uctl
      have ax2' : Value.get 64 o2.values[0] = BitVec.ofNat 64 c.n := ax2
      have hn1 : c.n ≤ 1 := by unfold ReadCall.n; omega
      have hs3 : Memory.space o2.store = Memory.space c.mem := by
        rw [kept2.space]; simp only [space_memStore]; exact hs1
      have hW2 : ∀ (a : BitVec 64), 96 ≤ a.toNat →
          ∀ w ∈ [(B, 72), (p, 232), (B + 95#64, c.n)], w = (p, 232) ∨ ∃ o : BitVec 64, w.1 = B + o ∧
            o.toNat + w.2 ≤ 112 ∧ (a.toNat + 64 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
        intro a ha w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · refine Or.inr ⟨0#64, by simp, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
        · exact Or.inl rfl
        · refine Or.inr ⟨95#64, rfl, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
      have hW1 : ∀ (a : BitVec 64), 96 ≤ a.toNat →
          ∀ w ∈ [(B + 64#64, 8), (p, 232)], w = (p, 232) ∨ ∃ o : BitVec 64, w.1 = B + o ∧
            o.toNat + w.2 ≤ 112 ∧ (a.toNat + 64 / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat) := by
        intro a ha w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · refine Or.inr ⟨64#64, rfl, ?_, Or.inr ?_⟩ <;> dsimp only <;> simp only [BitVec.toNat_ofNat] <;> omega
        · exact Or.inl rfl
      have l96 : memLoad o2.store (B + 96#64) 64 = Value.get 64 c.args[3] := by
        rw [kept2.loadFrame (sep.ofSpace (by simp only [space_memStore]; exact hs1)) (by decide)
          (hW2 _ (by decide))]
        scan_simp [fr.skipL, hs1]
        rw [kept1.loadFrame (sep.ofSpace (by simp only [space_memStore])) (by decide) (hW1 _ (by decide))]
        scan_simp [fr.skipL, fr.hitL]
      have l104 : memLoad o2.store (B + 104#64) 64 = memLoad c.mem (B + 104#64) 64 := by
        rw [kept2.loadFrame (sep.ofSpace (by simp only [space_memStore]; exact hs1)) (by decide)
          (hW2 _ (by decide))]
        scan_simp [fr.skipL, hs1]
        rw [kept1.loadFrame (sep.ofSpace (by simp only [space_memStore])) (by decide) (hW1 _ (by decide))]
        scan_simp [fr.skipL, fr.hitL]
      have hret : c.ret = memLoad c.mem (B + 104#64) 64 := by unfold Call.ret; rw [rsp]
      refine ⟨by rw [tag2]; scan_simp [fr.hitL, hs1, Frame.accepts, decide_eq_true_eq, Fin.getElem_fin,
          Fin.val_last, Vector.getElem_push, regCount, Nat.lt_irrefl, pcReadRet10], _,
        by simp only [Thread.enter_of_func lookupUflow, Fn.__uflow.ir, Table.reduceGet?, Option.map_some]; rfl, ?_⟩
      have kept2' : KeptBytes (memStore o1.store (B + 72#64) 4256319#64) o2.store
          [(B, 72), (p, 232), (B + 95#64, c.n)] := kept2
      have kfin : KeptBytes c.mem o2.store [(B, 104), (p, 232)] := by
        refine KeptBytes.absorb k1 kept2' (fun w hw => ?_)
        have e95 := toNat_add_ofNat fr.read.1 (show 95 < 112 by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega,
            by have := fr.low; dsimp only; omega⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, sep.left.low⟩
        · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega,
            by have := fr.low; dsimp only; omega⟩
      have klist : [(c.rsp - 104, 104), (word c.args 7, 232)] = [(B, 104), (p, 232)] := by rw [hB, hp]
      show Runs 7 _ _
      rcases (show c.n = 1 ∨ c.n = 0 by omega) with hn | hn
      · have ax : Value.get 64 o2.values[0] = 1#64 := by rw [ax2', hn]
        apply Runs.mono (B' := 7)
        apply Runs.stepK lookupUflow 2
        · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b3_eval]
          scan_simp [ax, Thread.enter_of_func lookupUflow, Fn.__uflow.ir]
          try rfl
        apply Runs.stepK lookupUflow 1
        · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b4_eval]
          scan_simp [rsp2, hs3, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.out, sep.outA0, sep.symm.out, Thread.enter_of_func lookupUflow, Fn.__uflow.ir]
          rfl
        apply Runs.doneK lookupUflow 3
        · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b5_eval]
          scan_simp [rsp2, hs3, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.out, sep.outA0, sep.symm.out, l96, l104, rret]
          rfl
        · refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qv, ?ql, ?qk⟩
          case qt => rw [hret]
          case qr => call_norm; rw [g4]; bv_omega
          case qc =>
            call_norm
            simp only [savedControls]
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨trivial, u5.trans w5, u12.trans w12, u13.trans w13, u14.trans w14, u15.trans w15, uctl.trans wctl⟩
          case qd =>
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [df2, df1]
          case qv =>
            call_norm
            rw [ite_eq_left hn]
            congr 1
            rw [byte2 hn]
            have e := toNat_add_ofNat plow (show c.pos < c.bs.length + 1 by omega)
            refine k1.load (by rw [e]; omega) (fun w hw => ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact Apart.within srcApart plow fr.low (by omega) (by omega) (Nat.le_refl _) (by dsimp only; omega)
            · exact Apart.within srcFile plow sep.left.low (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
          case ql => rw [hp]; exact live2
          case qk => rw [klist]; exact kfin
        all_goals first | decide | (dsimp only; omega)
      · have ax : Value.get 64 o2.values[0] = 0#64 := by rw [ax2', hn]
        apply Runs.mono (B' := 7)
        apply Runs.stepK lookupUflow 2
        · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b3_eval]
          scan_simp [ax, Thread.enter_of_func lookupUflow, Fn.__uflow.ir]
          try rfl
        apply Runs.stepK lookupUflow 2
        · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b6_eval]
          scan_simp [Thread.enter_of_func lookupUflow, Fn.__uflow.ir]
          rfl
        apply Runs.doneK lookupUflow 3
        · rw [Thread.blockStep_enter lookupUflow, Fn.__uflow.b5_eval]
          scan_simp [rsp2, hs3, fr.rdL, fr.wrL, fr.hitL, fr.skipL, sep.left.rdL, sep.left.wrL, sep.out, sep.outA0, sep.symm.out, l96, l104, rret]
          rfl
        · refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qv, ?ql, ?qk⟩
          case qt => rw [hret]
          case qr => call_norm; rw [g4]; bv_omega
          case qc =>
            call_norm
            simp only [savedControls]
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            exact ⟨trivial, u5.trans w5, u12.trans w12, u13.trans w13, u14.trans w14, u15.trans w15, uctl.trans wctl⟩
          case qd =>
            try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [df2, df1]
          case qv =>
            call_norm
            rw [ite_eq_right (by omega)]
          case ql => rw [hp]; exact live2
          case qk => rw [klist]; exact kfin
        all_goals first | decide | (dsimp only; omega)
    all_goals first | decide | (dsimp only; omega) | (dsimp only [ReadCall.k]; omega)
  all_goals first | decide | (dsimp only; omega)

end ProvableZdr.Llama2c.Musl.Fmt.Scan
