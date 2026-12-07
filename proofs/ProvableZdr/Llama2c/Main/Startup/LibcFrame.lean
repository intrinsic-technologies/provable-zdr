import ProvableZdr.Llama2c.Main.Startup.Geometry

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Span

def globals : List Span :=
  [.fixed 0x418008 8,.fixed 0x417368 8,.fixed 0x417348 8,.fixed 0x417330 8,
   .fixed 0x417390 8,.fixed 0x417338 8,.fixed 0x417340 8]
def libcWrites : List Span := [.stack 392 8,.stack 352 304]++globals
def secureWrites : List Span := [.stack 384 24,.fixed 0x417362 1]
def libcKept : List Span := [.stack 40 8,.stack 264 8,.stack 256 8,.stack 248 8,
  .stack 240 8,.stack 168 8,.stack 152 8]++globals
def tlsWrites : List Span := [.stack 472 80,.fixed 0x417360 1,.fixed 0x417370 32,
  .fixed 0x418020 48,.fixed 0x417314 4,.fixed 0x418060 336]
def tlsReads : List Span := [.stack 392 8,.stack 328 24,.fixed 0x417330 8]++
  phdrs.map (fun p => .fixed p.addr.toNat 56)
def tlsWords : List Span := [.fixed 0x417370 8,.fixed 0x418028 8,.fixed 0x418030 8,
  .fixed 0x418038 8,.fixed 0x418040 8]

variable {s : KernelState} {c : InitLibcCall}
local notation "raw" => Boot.initialRsp s

theorem frameAddress (h : Input s c) : c.frame=raw-384 := by
  rw [InitLibcCall.frame,h.rsp]; bv_omega

theorem auxAddress (h : Input s c) : c.auxBase=raw-352 := by
  rw [InitLibcCall.auxBase,frameAddress h]; bv_omega

theorem writeSpans (h : Input s c) : c.writes syms=libcWrites.map (atRsp raw) := by
  rw [InitLibcCall.writes,frameAddress h,auxAddress h]
  have e : raw-384-8=raw-392 := by bv_omega
  rw [e]; rfl

theorem secureSpans (h : Input s c) : c.secureWrites syms=secureWrites.map (atRsp raw) := by
  rw [InitLibcCall.secureWrites,frameAddress h]; rfl

theorem keptSpans (h : Input s c) :
    c.kept syms=libcKept.map (fun x => (atRsp raw x).1) := by
  rw [InitLibcCall.kept,h.rsp,auxAddress h]
  change (_ :: (raw-352+88) :: (raw-352+96) :: (raw-352+104) :: (raw-352+112) ::
    (raw-352+184) :: (raw-352+200) :: _) = _
  rw [show raw-352+88=raw-264 by bv_omega,show raw-352+96=raw-256 by bv_omega,
      show raw-352+104=raw-248 by bv_omega,show raw-352+112=raw-240 by bv_omega,
      show raw-352+184=raw-168 by bv_omega,show raw-352+200=raw-152 by bv_omega]
  rfl

theorem pairwiseApart (h : Input s c) {ws : List Span}
    (ok : ws.all valid=true) (pair : ws.Pairwise (fun a b => separate a b=true)) :
    (ws.map (atRsp raw)).Pairwise (fun a b => Apart c.mem a.1 a.2 b.1 b.2) := by
  rw [List.pairwise_map]
  exact pair.imp_of_mem fun ha hb sep => Span.apart h (List.all_eq_true.mp ok _ ha) (List.all_eq_true.mp ok _ hb) sep

theorem listsApart (h : Input s c) {xs ys : List Span} (vx : xs.all valid=true) (vy : ys.all valid=true)
    (sep : xs.all (fun x => ys.all (separate x))=true) {r w : Range}
    (hr : r∈xs.map (atRsp raw)) (hw : w∈ys.map (atRsp raw)) : Apart c.mem r.1 r.2 w.1 w.2 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
  exact Span.apart h (List.all_eq_true.mp vx _ hx) (List.all_eq_true.mp vy _ hy)
    (List.all_eq_true.mp (List.all_eq_true.mp sep _ hx) _ hy)

/-- All the initializer's stack and data writes have room on this launch.
    Their backing bytes are pairwise disjoint and lie below the argv strings. -/
theorem libcFrame (h : Input s c) (data : Musl.Stdio.LaunchImage.DataAtLaunch s.external) :
    let ws := c.writes syms++c.secureWrites syms
    (∀ w∈ws, Readable c.mem w.1 w.2 ∧ Writable Img.code c.mem w.1 w.2) ∧
    ws.Pairwise (fun a b => Apart c.mem a.1 a.2 b.1 b.2) ∧
    (∀ w∈ws, w.1.toNat+w.2≤(Boot.initialRsp s).toNat ∧ Apart c.mem c.rsp 8 w.1 w.2) := by
  dsimp only
  rw [writeSpans h,secureSpans h,←List.map_append]
  have ok : (libcWrites++secureWrites).all mutable=true := by decide
  have valid : (libcWrites++secureWrites).all Span.valid=true := by decide
  refine ⟨?_,pairwiseApart h valid (by decide),?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact Span.access h data (List.all_eq_true.mp ok _ hx)
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    have vx := List.all_eq_true.mp valid _ hx
    rw [h.rsp]
    exact ⟨Span.below h vx,Span.apart (x:=.stack 40 8) h (by decide) vx
      (List.all_eq_true.mp (by decide : (libcWrites++secureWrites).all (separate (.stack 40 8))=true) _ hx)⟩

end ProvableZdr.Llama2c.Main.Startup
