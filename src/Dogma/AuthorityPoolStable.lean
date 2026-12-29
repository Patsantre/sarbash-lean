import Dogma.AuthorityPool

set_option autoImplicit false
namespace Dogma.Cession.AuthorityThen.Pool
open Holder.Document Warranty Warranty.Classification

theorem samePower (d : Draft) (z : Roll) (ws : List Window) (k : Moment)
    (same : ∀ w, w ∈ ws ↔ w ∈ z.windows) :
    power d {z with windows:=ws} k=power d z k := by
  have ord : ws.all Window.ordered=z.windows.all Window.ordered := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,same]
  have active : ws.any (fun w => w.live d.m.date)=z.windows.any (fun w => w.live d.m.date) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,same]
  simp only [power,covers,ord,active]

def Equivalent (q : Inquiry) (k : Moment) (r v : Roll) :=
  power q.target.doc r k=power q.target.doc v k ∧
    ∀ a, q.previous=some a → power a.doc r k=power a.doc v k

theorem applies (q k r v) (e : Equivalent q k r v) (w) :
    supports (one q r) k w = supports (one q v) k w ∧
      clear q k w r=clear q k w v := by
  cases h : q.previous with
  | none =>
    cases w <;> simp [one,h,supports,clear,basis,original,Option.all,Option.any,e.1]
  | some a =>
    have f := e.2 a h
    cases w <;> simp [one,h,supports,clear,basis,original,prior,post,Option.all,Option.any,e.1,f]



theorem replace (q rs k cut seen p) (u v) (e : Equivalent q k u v) :
    readList q (u::rs) k cut seen p=readList q (v::rs) k cut seen p := by
  have eq (w) : query q (u::rs) k cut seen p w=query q (v::rs) k cut seen p w := by
    obtain ⟨m,n⟩ := applies q k u v e w
    simp [query,proved,m,n]
  unfold readList
  cases q.previous <;> simp only [eq]

theorem sameWindows (q rs k cut seen p) (r : Roll) (ws : List Window)
    (same : ∀ w, w ∈ ws ↔ w ∈ r.windows) :
    readList q ({r with windows:=ws}::rs) k cut seen p=readList q (r::rs) k cut seen p :=
  replace _ _ _ _ _ _ _ _ ⟨samePower _ _ _ _ same,fun _ _ => samePower _ _ _ _ same⟩

theorem sameSet (q rs ts k cut seen p) (eq : ∀ r, r ∈ rs ↔ r ∈ ts) :
    readList q rs k cut seen p = readList q ts k cut seen p := by
  have h (w) : proved q rs k w=proved q ts k w := by
    apply Bool.eq_iff_iff.mpr
    simp only [proved_iff,Proven,eq]
  unfold readList
  cases q.previous <;> simp only [query,h]

theorem oneLoss (b c a k rs) (h : Proven ⟨b,c,some a⟩ rs k .authority) :
    ∃ r ∈ rs, ∃ w ∈ r.windows, Live w a.doc.m.date ∧
       ((∃ d, w.last = some d ∧ a.doc.m.date.through d = true ∧ d.earlier c.doc.m.date = true) ∨
        (∃ d, w.withdrawn = some d ∧ a.doc.m.date.earlier d = true ∧ d.through c.doc.m.date = true)) := by
  obtain ⟨r,i,h⟩ := h.1
  exact ⟨r,i,(paired_loss b {c with roll:=r} {a with roll:=r} k h).2⟩

theorem contraryFirst (b c a k rs w) (r) (i : r ∈ rs) (no : power a.doc r k=some false) :
    ¬Proven ⟨b,c,some a⟩ rs k w := fun h => (h.2 r i).1 a rfl no

theorem contraryLast (q k rs r) (i : r ∈ rs) (yes : power q.target.doc r k=some true) :
    ¬Proven q rs k .authority := fun h => (h.2 r i).2 rfl yes

end Dogma.Cession.AuthorityThen.Pool
