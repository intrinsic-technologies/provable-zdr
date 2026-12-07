import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.Prefix
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.RequestKind
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F400980P2

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser Machine Sub.Kept CallSetup Census
open X86 X86Proofs X86.UserProcess

def RequestBytes (u s : KernelState) : Prop :=
  ∀ a, 0x4510c8 ≤ a → a < 0x4514c8 → Control.gateByte u a = Control.gateByte s a

def SinceLaunch (h : List Edge) (s : KernelState) : Prop :=
  ∃ g e tail j v, h = g ++ e :: tail ∧ Invariant installed g e.before v ∧ SourceFacts g e.before ∧
    e.decision = .run j ∧ Control.selected e.before ∧ e.before.RIP = 0x400eb5 ∧
    (monAt installed h).active = (monAt installed g).active ∧ RequestBytes s e.before

theorem SinceLaunch.extend {g h s u} (old : SinceLaunch g s) {suffix} (cut : h = g ++ suffix)
    (active : (monAt installed h).active = (monAt installed g).active) (same : RequestBytes u s) :
    SinceLaunch h u := by
  obtain ⟨pre,e,tail,j,v,eq,inv,src,run,sel,pc,act,mem⟩ := old
  exact ⟨pre,e,tail ++ suffix,j,v,by simp [cut,eq],inv,src,run,sel,pc,active.trans act,
    fun a lo hi => (same a lo hi).trans (mem a lo hi)⟩

private theorem rowActive {r : Row} {h s w g e tail} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (cut : h = g ++ e :: tail) (sel : Control.selected e.before)
    (on : ∃ p ∈ r.anchors, onSpan g (ThreadContext.capture e.before) p)
    (stay : ∀ pre x post, tail = pre ++ x :: post → ∀ c, Here x.before c →
      ReleasePC.reached c.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (g ++ e :: pre) c p)
    (included : ∀ p ∈ r.live ++ r.anchors, p ∈ prefixSpans)
    (measured : ReleasePC.reached e.before.RIP.toNat = true) (empty : outstandingChild h = none) :
    outstandingChild g = none ∧ (monAt installed h).active = (monAt installed g).active := by
  obtain ⟨st,path⟩ := last_segment (e := e) (cut ▸ inv.reached)
  have all : DispatcherPath e.before (e :: tail) s := by cases e; exact .cons st (fun _ => trivial) path
  obtain ⟨clean,keep⟩ := prefixActive all (cut ▸ inv) (cut ▸ src) (Control.activeContext sel.1 sel.2)
    measured (cut ▸ empty) (by
      intro l x t eq c here real
      cases l with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain rfl := here_selected sel here
        obtain ⟨p,mem,span⟩ := on
        exact List.any_eq_true.mpr ⟨p,included p (List.mem_append_right _ mem),has_of_on span⟩
      | cons y l =>
        obtain ⟨rfl,rest⟩ := List.cons.inj eq
        obtain ⟨p,mem,span⟩ := stay l x t rest c here real
        exact List.any_eq_true.mpr ⟨p,included p mem,has_of_on span⟩)
  exact ⟨clean,cut ▸ keep sel⟩

private theorem requestSetter {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e97) : (s.regValue .r12).setWidth 32 ≠ 130 := by
  obtain ⟨g,e,v,rest,j,cut,old,dec,on,anch,regs,_⟩ := kindHolds inv src _ (here_capture sel)
    ⟨_,List.mem_cons_self,by show 0x400e90 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400e97; rw [pc]; decide,List.nil_prefix⟩
  rcases anch with ⟨_,p,mp,lo,hi,_⟩ | ⟨_,m,_⟩
  · obtain rfl := List.mem_singleton.mp mp
    have ip := PhaseSrc.pc_of_at (a := 0x400e89) rfl rfl lo hi
    have st := PhaseSrc.anchor_step inv cut dec
    have kept : e.after.regValue .r12 = e.before.regValue .r12 :=
      (F400980P1.row400e89.step old.endpoint.refined.machine on ip st).1.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl
    have same : s.regValue .r12 = e.after.regValue .r12 := regs .r12 (by decide)
    rw [same,kept]
    exact requestOpcode old (src_prefix src cut) on ip
  · cases m

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The taken comparison in the shared prologue uses the opcode written by the
launch caller. Recover its header and the snapshot on that same invocation. -/
theorem originAtBranch {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4012b3)
    (taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true) : SinceLaunch h s := by
  obtain ⟨_,c,_,_,_,_,ic,_,sc,pcc,stc,_,cap⟩ := preceding inv src sel 0x4012ad _ pc
    (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
  have eff := (F4011a0P00.row4012ad.step ic.endpoint.refined.machine sc pcc stc).1
  have sameC := cap (Receive.selected_of_tables sc (CryptoBridge.kernelTables_of_effect eff))
  have fs : s.RFLAGS = c.after.RFLAGS := congrArg ThreadContext.RFLAGS sameC
  have eq : s.regValue .rdx = c.after.regValue .rdx := congrArg (fun t : ThreadContext => t.get .rdx) sameC
  have equalDx : c.after.regValue .rdx = c.before.regValue .rdx :=
    eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
  have zf : (StatusFlags.ofRFLAGS c.after.RFLAGS).ZF = (cmpSpec ((c.before.regValue .rdx).setWidth 32) 130).ZF := eff.flags.2.2.2.1
  rw [fs,condHolds_4,zf] at taken
  change ((c.before.regValue .rdx).setWidth 32 - 130 == 0) = true at taken
  have tag : (s.regValue .rdx).setWidth 32 = 130 := by
    rw [eq,equalDx]
    have h := beq_iff_eq.mp taken
    rw [BitVec.sub_eq_iff_eq_add] at h
    exact h
  obtain ⟨g,e,v,tail,j,cut,old,dec,on,anch,regs,mem,stay,_⟩ := opcodeHolds inv src _ (here_capture sel)
    ⟨⟨0x4012ad,0x4012b3,[]⟩,by decide,by show 0x4012ad ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x4012b3; rw [pc]; decide,List.nil_prefix⟩
  rcases anch with ⟨real,p,atSet,span⟩ | ⟨_,m,_⟩
  · have st := PhaseSrc.anchor_step inv cut dec
    have sf := src_prefix src cut
    have rdx : s.regValue .rdx = e.after.regValue .rdx := regs .rdx (by decide)
    rw [rdx] at tag
    have setter : e.before.RIP = 0x400ec3 := by
      obtain ⟨lo,hi,_⟩ := span
      simp only [opcodeRow,List.mem_cons,List.not_mem_nil,or_false] at atSet
      rcases atSet with rfl | rfl | rfl | rfl | rfl | rfl
      · have wr : e.after.regValue .rdx = 1 :=
          (F400980P1.row400d40.step old.endpoint.refined.machine on (PhaseSrc.pc_of_at rfl rfl lo hi) st).1.writes
        rw [wr] at tag
        contradiction
      · have wr : e.after.regValue .rdx = 3 :=
          (F400980P1.row400db6.step old.endpoint.refined.machine on (PhaseSrc.pc_of_at rfl rfl lo hi) st).1.writes
        rw [wr] at tag
        contradiction
      · have wr : e.after.regValue .rdx = 0x85 :=
          (F400980P1.row400e3e.step old.endpoint.refined.machine on (PhaseSrc.pc_of_at rfl rfl lo hi) st).1.writes
        rw [wr] at tag
        contradiction
      · have ip := PhaseSrc.pc_of_at (a := 0x400e97) rfl rfl lo hi
        have wr : e.after.regValue .rdx = ((e.before.regValue .r12).setWidth 32).setWidth 64 :=
          (F400980P1.row400e97.step old.endpoint.refined.machine on ip st).1.writes
        rw [wr] at tag
        exact (requestSetter old sf on ip (by simpa using tag)).elim
      · exact PhaseSrc.pc_of_at rfl rfl lo hi
      · have wr : e.after.regValue .rdx = 4 :=
          (F400980P2.row400fc6.step old.endpoint.refined.machine on (PhaseSrc.pc_of_at rfl rfl lo hi) st).1.writes
        rw [wr] at tag
        contradiction
    have clean : outstandingChild h = none := by
      cases ch : outstandingChild h with
      | none => rfl
      | some tid =>
        have window := inv.endpoint.refined.lifetime.parent tid ch sel.1 sel.2
        rw [pc] at window
        exact ((by decide : ¬ ChildWindow 0x4012b3) window).elim
    obtain ⟨cleanG,activeG⟩ := rowActive inv src cut on ⟨p,atSet,span⟩ stay
      (fun x hx => by rcases List.mem_append.mp hx with q | q <;> simp [prefixSpans,q]) real clean
    obtain ⟨g₀,b,v₀,middle,k,eq₀,old₀,chosen,atB,origin,_,mem₀,stay₀,_⟩ := launchHolds old sf _ (here_capture on)
      ⟨_,List.mem_cons_self,by show 0x400ebc ≤ e.before.RIP.toNat; rw [setter]; decide,
        by show e.before.RIP.toNat ≤ 0x400ec3; rw [setter]; decide,List.nil_prefix⟩
    rcases origin with ⟨real₀,p₀,pm,pos⟩ | ⟨_,m,_⟩
    · obtain ⟨_,act₀⟩ := rowActive old sf eq₀ atB ⟨p₀,pm,pos⟩ stay₀
        (fun x hx => by rcases List.mem_append.mp hx with q | q <;> simp [prefixSpans,q]) real₀ cleanG
      obtain rfl := List.mem_singleton.mp pm
      have header := PhaseSrc.pc_of_at (a := 0x400eb5) rfl rfl pos.1 pos.2.1
      have r₀ := PhaseSrc.anchor_step old eq₀ chosen
      refine ⟨g₀,b,middle ++ e :: tail,k,v₀,by simp [cut,eq₀],old₀,src_prefix sf eq₀,chosen,atB,header,activeG.trans act₀,?_⟩
      intro a lo hi
      have q : opcodeRow.Q a := ⟨_,List.mem_cons_self,lo,hi⟩
      have q₀ : launchRow.Q a := ⟨_,List.mem_cons_self,lo,hi⟩
      exact (mem a q).trans (((WriteCensus.W400980P1.write400ec3 old on setter st).1 a (fun b => b)).trans
        ((mem₀ a q₀).trans ((WriteCensus.W400980P1.write400eb5 old₀ atB header r₀).1 a (fun b => b))))
    · cases m
  · cases m

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
