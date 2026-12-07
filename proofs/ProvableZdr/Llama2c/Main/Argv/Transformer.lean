import ProvableZdr.Llama2c.Main.Argv.Frame
import ProvableZdr.Llama2c.Main.LegPlans.Prepare

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs

private theorem offset (c : Call) (i : Nat) : sp c-8+BitVec.ofNat 64 (8+i)=sp c+BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem skipTop {c : Call} (e : Entry c) {m : KernelData} (hs : Memory.space m=Memory.space c.mem)
    (i : Nat) {w : Nat} (value : BitVec w) (fit : 4≤i ∧ 8+i+w/8≤984 ∧ 0<w/8) :
    memLoad (memStore m (sp c+BitVec.ofNat 64 i) value) (sp c) 32=memLoad m (sp c) 32 := by
  have h := e.frame.skip (a:=8) (b:=8+i) (r:=32) value hs (by omega)
  have zero : sp c-8+BitVec.ofNat 64 8=sp c := by bv_omega
  rwa [zero,offset] at h

private theorem pushTop {c : Call} (e : Entry c) {m : KernelData} (hs : Memory.space m=Memory.space c.mem)
    (pc : BitVec 64) : memLoad (memStore m (sp c-8) pc) (sp c) 32=memLoad m (sp c) 32 := by
  have h := e.frame.skip0 (a:=8) (r:=32) pc hs (by decide)
  rwa [show sp c-8+BitVec.ofNat 64 8=sp c by bv_omega] at h

private theorem initialTop {c : Call} (e : Entry c) : memLoad (initialStore c) (sp c) 32=0x3f666666 := by
  have hs : Memory.space (withCheckpoint c)=Memory.space c.mem := by simp only [withCheckpoint,saves,space_memStore]
  have hit := e.frame.hit (a:=8) (0x3f666666 : BitVec 32) hs (by decide)
  rw [show sp c-8+BitVec.ofNat 64 8=sp c by bv_omega] at hit
  unfold initialStore firstDefaults
  erw [skipTop e _ 16 (0x4130f6 : BitVec 64) (by decide),skipTop e _ 4 (0x3f800000 : BitVec 32) (by decide),
    skipTop e _ 24 (0 : BitVec 64) (by decide),skipTop e _ 8 (0x4130ed : BitVec 64) (by decide),
    skipTop e _ 32 (0 : BitVec 64) (by decide)]
  exact hit
  all_goals simp only [space_memStore,hs]

/-- The sampler's top-p word survives every flag handler. The only write
    outside the prologue window is atof's 8,664-byte scratch below its return
    slot, whose physical separation is needed once here. -/
theorem Writes.top {c i m} (h : Writes c i m) (e : Entry c)
    (deep : Apart c.mem (sp c) 4 (sp c-8672) 8664) : memLoad m (sp c) 32=0x3f666666 := by
  induction h with
  | start => exact initialTop e
  | @handle j m n v prior cur written ih =>
    have hs := prior.frame.space
    have saved : memLoad (pushed (sp c) m) (sp c) 32=0x3f666666 := (pushTop e hs lenPC).trans ih
    have hp : Memory.space (pushed (sp c) m)=Memory.space c.mem := (space_memStore ..).trans hs
    cases f : flag j <;> rw [f] at written
    case tokenizer =>
      change n=memStore _ (word v 4+16) _ at written
      rw [written,cur.stack]; exact (skipTop e hp 16 (argPtr v _) (by decide)).trans saved
    case mode =>
      change n=memStore _ (word v 4+8) _ at written
      rw [written,cur.stack]; exact (skipTop e hp 8 (argPtr v _) (by decide)).trans saved
    case temperature =>
      have fr := written.2.1
      rw [cur.stack] at fr
      have atTop : sp c-8+BitVec.ofNat 64 8=sp c := by bv_omega
      have low := (e.frame.readAt 8 4 (by decide) (by decide)).1
      rw [atTop] at low
      apply (fr.load low ?_).trans saved
      intro r member
      change r∈[(sp c-8,8),(sp c-8672,8664),(sp c+4,4)] at member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      · have ap := e.frame.apartAt 8 4 0 8 (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [atTop,show sp c-8+BitVec.ofNat 64 0=sp c-8 by bv_omega] at ap
        exact Apart.of_space' hp ap
      · exact Apart.of_space' hp deep
      · have ap := e.frame.apartAt 8 4 12 4 (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [atTop,show sp c-8+BitVec.ofNat 64 12=sp c+4 by bv_omega] at ap
        exact Apart.of_space' hp ap
    case seed =>
      change n=memStore _ (word v 4-8) _ at written
      rw [written,cur.stack,pushTop e hp]; exact saved
    case steps =>
      change n=memStore _ (word v 4-8) _ at written
      rw [written,cur.stack,pushTop e hp]; exact saved

/-- Supply the first builder's entire machine layout at the parsed seed
    test from main's entry window and the read-only float literal. -/
theorem transformerLayout {c v m} (h : At c 5 v m) (e : Ready c)
    (deep : Apart c.mem (sp c) 4 (sp c-8672) 8664)
    (one : Readable c.mem 0x4137a0 4 ∧ memLoad c.mem 0x4137a0 32=0x3f800000)
    (fixed : ∀ r∈ranges c 5, Apart c.mem 0x4137a0 4 r.1 r.2) : LegPlans.Layout .transformer v m := by
  have fr := h.writes.frame
  have span := e.entry.frame.ofSpace fr.space
  have zero : sp c-8+BitVec.ofNat 64 8=sp c := by bv_omega
  have temp : sp c-8+BitVec.ofNat 64 12=sp c+4 := by bv_omega
  have ck : sp c-8+BitVec.ofNat 64 48=sp c+40 := by bv_omega
  have seed : word v 13=1 := h.cursor.seed
  exact ⟨seed,h.mx ▸ e.controls.mx,h.cursor.stack ▸ temp ▸ span.readAt 12 4 (by decide) (by decide),
    h.cursor.stack ▸ h.writes.temperature e.entry (by decide),h.cursor.stack ▸ zero ▸ span.readAt 8 4 (by decide) (by decide),
    h.cursor.stack ▸ h.writes.top e.entry deep,fr.readable one.1,(fr.load one.1.1 fixed).trans one.2,
    h.cursor.stack ▸ ck ▸ span.readAt 48 8 (by decide) (by decide),
    h.cursor.stack ▸ (by change Writable Img.code m (sp c-8) 8; simpa using span.writeAt 0 8 (by decide) (by decide))⟩

end ProvableZdr.Llama2c.Main.Argv
