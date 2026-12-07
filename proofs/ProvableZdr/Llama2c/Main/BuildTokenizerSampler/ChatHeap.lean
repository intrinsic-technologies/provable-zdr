import ProvableZdr.Llama2c.ChatLoop.Alloc.MainWindow
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Layout
import ProvableZdr.Llama2c.ChatLoop.Public.Contract
import ProvableZdr.Llama2c.Main.LegPlans.Prepare
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout
import ProvableZdr.Llama2c.Calls.Room.Calls

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs LinuxUser LinuxUserProofs Mallocng Musl.Stdio Llama2c.Calls ChatLoop
set_option maxRecDepth 10000

/-- The two writes in mode selection transport the heap recovered from sampler malloc. -/
theorem modeHeap {caller v m c E H tp ks}
    (here : HeapHere E H tp ks m caller.rsp 32712 56) (body : word v 4 = Argv.sp caller)
    (args : LegPlans.ChatArgs v m c) : HeapHere E H tp ks c.mem caller.rsp 32712 56 := by
  apply here.kept args.writes
  intro x hx
  simp only [Mode.chatWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl
  · exact ⟨976,by decide,by change 8 ≤ 976+56; decide,body ▸ pushAddress caller⟩
  · exact ⟨912,by decide,by change 8 ≤ 912+56; decide,body ▸ localAddress caller 56 (by decide)⟩

/-- Stack ranges retained by chat's first malloc are adjacent to its scratch area.
All the remaining retained ranges already belong to the caller. -/
theorem chatAllocation {caller c : Call} {E H tp ck rest}
    (here : HeapHere E H tp (ck :: (FileHeap.staticRanges ++ rest)) c.mem caller.rsp 32712 56)
    (geometry : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp 32712 56)
    (sp : c.rsp = caller.rsp-976) (abi : caller.rsp.toNat%16=8)
    (fs : word c.args 53=tp) (df : c.args[22].get 1=0)
    (externalKeep : ∀ k∈ck :: (FileHeap.staticRanges ++ rest), NumDisjoint k (caller.rsp-4384,stackScratch))
    (reserve : DataRoom (Alloc.stored c) H (Budget.need 4608)) :
    Alloc.Room c ∧ HeapPre (Alloc.heap c E H tp ck rest) (Alloc.args c) (Alloc.stored c) := by
  have bottom : Alloc.bottom c = caller.rsp-4384 := by unfold Alloc.bottom; rw [sp]; bv_omega
  have stack : Alloc.sp c = caller.rsp-3352 := by unfold Alloc.sp; rw [bottom]; bv_omega
  have push : Alloc.sp c-8 = caller.rsp-3360 := by rw [stack]; bv_omega
  have win := here.window
  have room : Alloc.Room c := by
    rw [Alloc.Room,bottom]
    exact ⟨win.readAt (by decide) (by decide),win.writeAt (by decide) (by decide),fun x y _ _ => win.injective x y trivial trivial⟩
  have atStores := here.kept (Alloc.frame c) (fun _ => Alloc.insideMainWindow sp)
  have saved := atStores.window
  let ks := (Alloc.heap c E H tp ck rest).keep
  have casesOf {k : Range} (mem : k∈ks) :
      k ∈ ck :: (FileHeap.staticRanges ++ rest) ∨ k = (Alloc.sp c,2384) ∨ k=(Alloc.sp c-8,8) := by
    change k∈ck :: _ :: _ :: (FileHeap.staticRanges ++ rest) at mem
    simp only [List.mem_cons] at mem ⊢
    grind only
  have withinStack {k : Range} (mem : k=(Alloc.sp c,2384) ∨ k=(Alloc.sp c-8,8)) :
      InWindow caller.rsp 32712 56 k ∧ 1≤k.2 := by
    rcases mem with rfl|rfl
    · exact ⟨⟨3352,by decide,by change 2384 ≤ 3352+56; decide,stack⟩,by change 1 ≤ 2384; decide⟩
    · exact ⟨⟨3360,by decide,by change 8 ≤ 3360+56; decide,push⟩,by change 1 ≤ 8; decide⟩
  have full : HeapHere E H tp ks (Alloc.stored c) caller.rsp 32712 56 := by
    refine { atStores with keepOff := ?_, keepMapped := ?_ }
    · intro k member
      rcases casesOf member with ext|extra
      · exact atStores.keepOff _ ext
      obtain ⟨hw,positive⟩ := withinStack extra
      have off := HeapHere.offWindow atStores.stackOff saved hw
      have eq : keepRange k = k := Prod.ext rfl (Nat.max_eq_right positive)
      refine ⟨fun r hr => by rw [eq]; exact (off.regions r hr).symm,off.ctx.symm,?_⟩
      have out := geometry.errnoOut
      have sub := HeapHere.within saved hw
      unfold Within at sub
      simp only [saved.base] at sub
      rcases out.2 with lo|hi <;> unfold NumDisjoint <;> dsimp only <;> have := saved.low <;> omega
    · intro k member
      rcases casesOf member with ext|extra
      · exact atStores.keepMapped _ ext
      obtain ⟨⟨j,hj,fit,addr⟩,positive⟩ := withinStack extra
      rw [Nat.max_eq_right positive,addr]; exact saved.readAt hj fit
  have child : (Alloc.call c).rsp = caller.rsp-3360 := by change Alloc.bottom c+1024 = _; rw [bottom]; bv_omega
  have aligned : (Alloc.call c).rsp.toNat%16=8 := by
    rw [child,show (caller.rsp-3360).toNat = caller.rsp.toNat-3360 from saved.at_ (by decide : 3360≤32712)]
    have := saved.low; omega
  have ret : (Alloc.call c).Returnable := by
    refine ⟨child ▸ saved.readAt (by decide : 3360≤32712) (by decide),?_⟩
    have pc : (Alloc.call c).ret = Alloc.pc := by
      change memLoad (Alloc.stored c) (Alloc.bottom c+1024) 64 = _
      rw [show Alloc.bottom c+1024 = Alloc.sp c-8 by unfold Alloc.sp; bv_omega]; exact (Alloc.locals room).2
    rw [pc]; decide
  exact ⟨room,full.pre geometry.codeEq (d:=Alloc.call c) rfl child (by decide) (by decide) ret fs df aligned
    geometry.errnoOut (fun n eq _ => Option.some.inj eq ▸ reserve) (by
      intro k member
      rcases casesOf member with ext|rfl|rfl
      · exact externalKeep _ ext
      all_goals apply Or.inr
      · change (caller.rsp-4384).toNat+1024 ≤ (Alloc.sp c).toNat
        rw [stack]
        have a : (caller.rsp-4384).toNat=caller.rsp.toNat-4384 := saved.at_ (by decide : 4384≤32712)
        have b : (caller.rsp-3352).toNat=caller.rsp.toNat-3352 := saved.at_ (by decide : 3352≤32712)
        have := saved.low; omega
      · change (caller.rsp-4384).toNat+1024 ≤ (Alloc.sp c-8).toNat
        rw [push]
        have a : (caller.rsp-4384).toNat=caller.rsp.toNat-4384 := saved.at_ (by decide : 4384≤32712)
        have b : (caller.rsp-3360).toNat=caller.rsp.toNat-3360 := saved.at_ (by decide : 3360≤32712)
        have := saved.low; omega)⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
