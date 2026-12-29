import Dogma.InsuranceReview
set_option autoImplicit false
namespace Dogma.Cession.Policy.Insurance
open Liability

def Compatible (d : File) (f : Claim) (xs : List Tranche) (t : Moment) (p : Pair) :=
  Basis d f xs t ∧ f.applicable.allows p.covered=true ∧
  d.proof.responsible.allows p.responsible=true ∧
  (∃ u, t.through u=true ∧ (∀ x∈xs, x.known.through u=true) ∧
    Course f u (p.covered && p.responsible) f.right.b.units xs p.conditional) ∧
  (∃ ys, Until t xs ys ∧
    Course f t (p.covered && p.responsible) f.right.b.units ys p.confirmed)

theorem substantiated {d f xs t} (v : Basis d f xs t) (a n ys) :
    ledger f a n (known t xs)=ys ↔ Course f t a n (known t xs) ys :=
  course v.1.2.1 _ _ _ _ (fun x m =>
    ⟨(v.1.2.2.2.2.2 x (prior m).1).1,(prior m).2⟩)

theorem ifProved {d f xs t} (v : Basis d f xs t) (a n ys) :
    ledger f a n xs=ys ↔
    ∃ u, t.through u=true ∧ (∀ x∈xs, x.known.through u=true) ∧ Course f u a n xs ys := by
  constructor
  · intro h
    obtain ⟨u,m,k⟩ := cutoff xs t
    exact ⟨u,m,k,(course v.1.2.1 _ _ _ _ (fun x i =>
      ⟨(v.1.2.2.2.2.2 x i).1,k x i⟩)).mp h⟩
  · rintro ⟨u,_,k,g⟩
    exact (course v.1.2.1 _ _ _ _ (fun x i =>
      ⟨(v.1.2.2.2.2.2 x i).1,k x i⟩)).mpr g

theorem review_iff (d f feed t p) :
    p∈(review d f feed t).accounts ↔ Compatible d f (seen feed t) t p := by
  change p∈pairs d f (seen feed t) t ↔ _
  rw [belongs]
  generalize seen feed t = xs
  constructor
  · rintro ⟨v,u,w,e⟩
    exact ⟨v,u,w,(ifProved v ..).mp (congrArg Pair.conditional e),_,
      (known_iff ..).mp rfl,(substantiated v ..).mp (congrArg Pair.confirmed e)⟩
  · rintro ⟨v,u,w,g,ys,k,c⟩
    obtain rfl := (known_iff ..).mpr k
    have e := (ifProved v ..).mpr g
    have j := (substantiated v ..).mpr c
    exact ⟨v,u,w,by rw [compute,e,j]⟩

theorem balances {d f feed t p} (r : p∈(review d f feed t).accounts) :
    let xs := seen feed t
    let ok := p.covered && p.responsible
    let n := f.right.b.units
    p.conditional.map Row.received=(review d f feed t).receipts ∧
    p.confirmed.map Row.received=(review d f feed t).datedPrefix ∧
    total p.conditional=(if ok then min n (given xs) else 0) ∧
    total p.confirmed=(if ok then min n (given (known t xs)) else 0) ∧
    total p.confirmed + rest ok n (given (known t xs))=n ∧
    ∃ more, p.conditional=p.confirmed ++ more := by
  have e := ((belongs d f (seen feed t) t p).mp r).2.2.2
  rw [←e]
  exact ⟨(preserve ..).1,(preserve ..).1,count_all ..,count_all ..,
    (preserve ..).2,portion ..⟩



theorem previous {d f xs t} (v : Basis d f xs t) :
    check d.proof f xs t=.ready ↔ f.duty.basis=.agreement ∧ known t xs=xs := by
  rw [check_iff,all_iff]
  obtain ⟨⟨_,c,u,l,m,k⟩,_,w,g⟩ := v
  exact ⟨fun h => ⟨(old_iff c).mp h.1.1,h.2.2.2⟩,fun h =>
    ⟨⟨(old_iff c).mpr h.1,u,l,m,fun x i => (k x i).1⟩,w,g,h.2⟩⟩

def priorAccount (p : Pair) : Liability.Account := ⟨p.covered,p.responsible,p.confirmed⟩

theorem onFormer {d f xs t} (v : Basis d f xs t) (h : check d.proof f xs t=.ready)
    (p : Pair) :
    p∈pairs d f xs t ↔ p.conditional=p.confirmed ∧
      priorAccount p∈answers d.proof f xs t := by
  have e := (previous v).mp h
  rw [belongs,answers_iff]
  have c := (check_iff ..).mp h
  constructor
  · rintro ⟨_,q,u,g⟩
    have a := congrArg Pair.conditional g
    have b := congrArg Pair.confirmed g
    simp only [compute,e.2] at a b
    exact ⟨a.symm.trans b,c,q,u,(course v.1.2.1 _ _ _ _ (fun x m =>
      ⟨c.1.2.2.2.2 x m,c.2.2.2 x m⟩)).mp b⟩
  · rintro ⟨i,_,q,u,k⟩
    have l := (course v.1.2.1 _ _ _ _ (fun x m =>
      ⟨c.1.2.2.2.2 x m,c.2.2.2 x m⟩)).mpr k
    simp only [priorAccount] at l
    exact ⟨v,q,u,by rw [compute,e.2,l,show p.confirmed=p.conditional from i.symm]; cases p; simp_all⟩

end Dogma.Cession.Policy.Insurance
