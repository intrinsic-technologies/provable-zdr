import Hkdf.Proofs.Key.Hash.Prepare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyFrame
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev rows := Key.Hash.Initialize.initializeRows
private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem longSetupRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? rows := by
  check_block_rows Key.Hash.Initialize.initializeRows

/-- The six initial writes of the long-salt branch stay in the key helper's stack.
The resulting SHA input and block count refer to this very same raw state. -/
theorem extractLongKeySetup {e ret initial args} (v : EntryView e.after initial)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (long : 64 < (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    ∃ helper s t, Advances (returnBoundary initial) 22 initial helper ∧
      Advances (returnBoundary initial) 17 helper s ∧ Advances (returnBoundary initial) 19 s t ∧
      Key.Context helper (returnBoundary initial) key ∧ stackPtr helper = stackPtr initial - 528 ∧
      Key.Hash.InitialBlocks helper (returnBoundary initial) key t ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict rows HkdfBody.table.guardedRamWrites?)
        (returnBoundary initial) s 19 (fun a => frame e a.toNat) := by
  obtain ⟨_,helper,prior,_,_,_,called,ctx,sp,_,_⟩ := extractKeyInvocation v call machine valid
  obtain ⟨s,prologue,state,branch,_⟩ := keyEntryTrace ctx
  rcases branch with ⟨short,_⟩ | ⟨_,ip⟩
  · omega
  obtain ⟨t,run,marked,post⟩ := Key.Hash.prepare_checked ctx state ip _ longSetupRegistered.restrict
  refine ⟨helper,s,t,prior.trans called,prologue,run,ctx,sp,post,marked.mono ?_⟩
  intro a hit
  obtain ⟨_,pre⟩ := valid
  exact .inr (.inl (stackInside v call pre.stack (depth := 528) (by decide) sp hit))

/-- SHR by six leaves OF unspecified. CF is defined by every arithmetic row
in the setup and preserved by every move. -/
def longSetupLive (f : StatusFlag) : Prop := f = .CF

private def keeps : List (BitVec 64 × BitVec 64) :=
  [(0x2001638e,0x20016396), (0x20016396,0x200163a0), (0x200163a8,0x200163b2),
   (0x200163ba,0x200163c4), (0x200163cc,0x200163d6), (0x200163e6,0x200163e9),
   (0x200163ed,0x200163f7), (0x20016408,0x2001640b), (0x2001640b,0x2001640e)]

private def arithmetic : List (BitVec 64 × BitVec 64) :=
  [(0x200163e9,0x200163ed), (0x200163f7,0x200163fa), (0x200163fa,0x200163fd),
   (0x200163fd,0x20016400)]

private theorem keepsRow {pc next} (member : (pc,next) ∈ keeps) :
    RegisterEffect.Registered HkdfBody.table pc next .keep := by
  simp only [keeps,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals check_register_row

private theorem arithmeticRow {pc next} (member : (pc,next) ∈ arithmetic) :
    RegisterEffect.Registered HkdfBody.table pc next (.write longSetupLive) := by
  simp only [arithmetic,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    apply RegisterEffect.register rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) rfl
    intro s
    refine ⟨_, rfl, ?_⟩
    rintro f (rfl : f = StatusFlag.CF)
    rfl

private theorem classify {pc} (member : pc ∈ rows.map _root_.Crypto.BlockRow.pc) :
    (∃ (x : ScalarStore) (v : StoreSource x.bits), x.Registered HkdfBody.table ∧ pc = x.pc ∧ x.op = .move v) ∨
    (∃ next, RegisterEffect.Registered HkdfBody.table pc next .keep) ∨
    (∃ next, RegisterEffect.Registered HkdfBody.table pc next (.write longSetupLive)) := by
  have census : (rows.map _root_.Crypto.BlockRow.pc).all (fun p => decide
      (moveAt p = true ∨ p ∈ keeps.map Prod.fst ∨ p ∈ arithmetic.map Prod.fst)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp census pc member) with move | keep | arith
  · exact .inl (registeredMove move)
  · obtain ⟨⟨_,next⟩,site,rfl⟩ := List.mem_map.mp keep
    exact .inr (.inl ⟨next,keepsRow site⟩)
  · obtain ⟨⟨_,next⟩,site,rfl⟩ := List.mem_map.mp arith
    exact .inr (.inr ⟨next,arithmeticRow site⟩)

/-- Long extract reaches the SHA block-call instruction after 58 paired steps. -/
theorem extractLongKeyPrepared {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (long : 64 < (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size) :
    RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      58 0x2001640e longSetupLive := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,s,t,invoked,prelude,adv,_,_,post,marked⟩ := extractLongKeySetup v call machine valid long
  have path : Advances (returnBoundary initial) 39 initial s := invoked.trans prelude
  have first := extractKeyTestPrefix v dep ep call entry machine valid fp
  have base : PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after 39 longSetupLive := by
    refine ⟨first.1,fun here => ?_⟩
    have rd := first.2 here
    exact ⟨rd.ram,rd.shadow,rd.kernel,fun f hf => rd.flags f (by rcases (show f = .CF from hf) with rfl; exact (by decide : StatusFlag.CF ≠ .AF)),
      fun f hf => rd.shadowFlags f (by rcases (show f = .CF from hf) with rfl; exact (by decide : StatusFlag.CF ≠ .AF))⟩
  constructor
  · apply PairedPrefix.extend src base (by decide)
    intro j r p k here lo hi rd i
    obtain ⟨off,rfl⟩ := Nat.exists_eq_add_of_le lo
    have index : off < 19 := by omega
    obtain ⟨site,_⟩ := here.atBlockSite path marked index
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    rw [cur.fullCPU.rip] at site
    rcases classify site with ⟨x,val,reg,ip,op⟩ | ⟨_,reg⟩ | ⟨_,reg⟩
    · obtain ⟨t,q,u,step,tr,qr,kr,af,pf⟩ := ScalarStore.reached .extract args (by decide) v dep ep call machine
        valid fp src path marked.of_restrict index here reg ip (live := longSetupLive)
        (fun f hf => rd.flags f hf.1) (fun f hf => rd.shadowFlags f hf.1)
        (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput])
        (by simp [ScalarStore.FlagInputEq,op,ScalarStore.flagInput]) (by simp [ScalarStore.Live,op])
        rd.shadow rd.kernel i
      exact ⟨t,q,u,step,⟨tr,qr,kr,af,pf⟩⟩
    all_goals
      obtain ⟨t,q,u,owned,after,_⟩ := RegisterEffect.reached (w := .extract) (by decide) v dep ep call machine valid
        fp src here reg rfl rd (output := longSetupLive) (fun _ h => h) i
      exact ⟨t,q,u,owned,after⟩
  · intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans adv))
    exact post.rip

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
