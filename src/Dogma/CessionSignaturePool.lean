import Dogma.SecondDispositionJournal



set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 13000
namespace Dogma.Cession.SecondDisposition.Signatures
open Holder.Document AuthorityThen Warranty.Classification

def Same (es fs : List Proof) := ∀ p, p ∈ es ↔ p ∈ fs

theorem seen_iff (d a t es fs) (h : Same es fs) (k : Bool) :
    Allows d a t es k ↔ Allows d a t fs k := by
  unfold Same at h
  unfold Allows
  simp only [h]

theorem distinguish (x y : Evidence) (f : ∀ k, x.allows k=true ↔ y.allows k=true) :
    x=y := by
  have a := f true
  have b := f false
  cases x <;> cases y <;> simp [Evidence.allows] at *

theorem sameVoice (d a t es fs) (h : Same es fs) :
    verdict d a t es = verdict d a t fs := by
  apply distinguish
  intro k
  rw [admissible,admissible,seen_iff _ _ _ _ _ h]

theorem signatures (d t es fs) (h : Same es fs) : both d t es=both d t fs := by
  rw [both,both,sameVoice _ .assignor _ _ _ h,sameVoice _ .assignee _ _ _ h]

def packet (x : Offer) (es : List Proof) : Offer :=
  {x with sale:={x.sale with proofs:=es}}
def arrange (q : Case) (a c : List Proof) : Case := {q with a:=packet q.a a,c:=packet q.c c}
def all (q : Case) := q.a.sale.proofs ++ q.c.sale.proofs
def join (q : Case) := arrange q (all q) (all q)
def read (q : Case) (r : Records := {}) := Journal.read (join q) r

theorem united (q r z) : read q r=z ↔
    (Journal.SameFile q r ∧ z=⟨true,evaluate (join q) (Journal.asOf q r)⟩) ∨
    (¬Journal.SameFile q r ∧ z=⟨false,Journal.hide (evaluate (join q) (Journal.asOf q r))⟩) :=
  Journal.result (join q) r z

theorem member (e : Proof) (xs ys : List Proof) :
    e ∈ xs ++ ys ↔ e ∈ xs ∨ e ∈ ys := by
  induction xs with
  | nil => simp
  | cons a xs h => simp [h,or_assoc]

theorem packet_iff (q d a k) :
    (verdict d a q.view.known (all q)).allows k=true ↔
      Allows d a q.view.known q.a.sale.proofs k ∧
      Allows d a q.view.known q.c.sale.proofs k := by
  rw [admissible]
  simp only [Allows,all,member]
  exact ⟨fun f => ⟨fun p h => f p (.inl h),fun p h => f p (.inr h)⟩,
    fun ⟨x,y⟩ p h => h.elim (x p) (y p)⟩



private def row (x : Offer) (v : View) (rs : List Roll) (move : Option Posting)
    (missed : Bool) (ws : List Request) (ps : Option Exchange.Entries) (r : Records) : Row :=
  ⟨duty x v,both x.doc v.known x.sale.proofs,reports x.doc v.known rs,
   move,move.bind (fun p => collect x.doc.m v p.1 r),
   if missed then duty x v else none,ws,refund x v ws r.mode ps⟩

private theorem expand (q r) :
    evaluate q r =
    ⟨row q.a q.view q.rolls (first q) (failed q.a q.view q.rolls) (earlierRequests q) r.firstPrice r,
     row q.c q.view q.rolls (second q) (failed q.c q.view q.rolls || repeated q)
       (requests q) r.secondPrice r⟩ := rfl

theorem bySignatures (q : Case) (a c b d : List Proof)
    (h : both q.a.doc q.view.known a=both q.a.doc q.view.known b)
    (i : both q.c.doc q.view.known c=both q.c.doc q.view.known d) (r) :
    evaluate (arrange q a c) r=evaluate (arrange q b d) r := by
  rw [expand,expand]
  unfold Offer.doc at h i
  simp only [row,first,second,retained,repeated,acquire,linked,failed,denied,omitted,
    attempted,requests,earlierRequests,personal,original,transfer,nextBook,
    Case.rolls,Case.inquiry,Pool.copies,duty,due,bound,refund,arrange,packet,
    Offer.doc,Option.toList,List.map,h,i] <;> rfl

theorem invariant (q : Case) (a c b d : List Proof) (h : Same (a++c) (b++d)) (r) :
    read (arrange q a c) r=read (arrange q b d) r := by
  have eq := bySignatures q _ _ _ _ (signatures _ _ _ _ h) (signatures _ _ _ _ h)
    (Journal.asOf q r)
  change (if Journal.ordered q r then Journal.Finding.mk true
    (evaluate (arrange q (a++c) (a++c)) (Journal.asOf q r))
    else ⟨false,Journal.hide (evaluate (arrange q (a++c) (a++c)) (Journal.asOf q r))⟩) =
    (if Journal.ordered q r then Journal.Finding.mk true
    (evaluate (arrange q (b++d) (b++d)) (Journal.asOf q r))
    else ⟨false,Journal.hide (evaluate (arrange q (b++d) (b++d)) (Journal.asOf q r))⟩)
  rw [eq]

theorem relocate (q : Case) (p : Proof) (a c) (r) :
    read (arrange q (p::a) c) r=read (arrange q a (p::c)) r := by
  apply invariant
  intro x
  simp [member,or_assoc,or_comm,or_left_comm]

theorem duplicate (q : Case) (p : Proof) (a c) (r) :
    read (arrange q (p::a) (p::c)) r=read (arrange q (p::a) c) r := by
  apply invariant
  intro x
  simp [member,or_assoc,or_comm,or_left_comm]
end Dogma.Cession.SecondDisposition.Signatures
