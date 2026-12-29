import Dogma.PromiseChoice
import Dogma.PromiseSuit




set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Path
open Promise Secondary.Means Tape

structure Outcome where
  source : Source
  initially : Option Nat
  solidarity : Option Balance
  deriving Repr, DecidableEq

def proceed (c : Cover) (k : Packet) (t : Moment) (es : List (Item Action))
    (row : Source × Option Nat) : Outcome :=
  ⟨row.1,row.2,go (selected c row.1) k.debt k.cut t es⟩

def untaken (o : PublicOrder) (k : Packet) (t : Moment) (es : List (Item Action)) :=
  (window t es).all fun x =>
    o.purchase.concluded.earlier x.time && x.uid != o.purchase.origin && unassigned k x.uid

def purchaseCase (o : PublicOrder) (id : Key) (k : Packet) (v : Reading) (e : Evidence)
    (t : Moment) (es : List (Item Action)) :=
  if untaken o k t es then
    (legal o id k v e).map (List.map (proceed (PublicPrice.cover o id) k t es))
  else none

theorem available (o id k v e t es ys) (h : purchaseCase o id k v e t es=some ys) :
    unassigned k o.purchase.origin=true ∧ ∀ x∈es, x.time.through t=true →
      o.purchase.concluded.earlier x.time=true ∧ x.uid≠o.purchase.origin ∧
      unassigned k x.uid=true := by
  unfold purchaseCase at h
  split at h <;> try contradiction
  rename_i a
  obtain ⟨xs,u,_⟩ := Option.map_eq_some'.mp h
  refine ⟨purchaseKeys _ _ _ _ _ _ u,?_⟩
  simp [untaken,window,List.all_eq_true,List.mem_filter,and_assoc] at a
  exact a

def byPact (c : Cover) (k : Packet) (v : Reading) (e : Evidence)
    (t : Moment) (es : List (Item Action)) :=
  (written c k v e).map (List.map (proceed c k t es))

theorem routed (c k t es) (xs : List (Source × Option Nat)) (s n a) :
    Outcome.mk s n a ∈ xs.map (proceed c k t es) ↔
      (s,n) ∈ xs ∧ go (selected c s) k.debt k.cut t es=a := by
  simp only [List.mem_map,proceed,Outcome.mk.injEq]
  constructor
  · rintro ⟨⟨s,n⟩,p,rfl,rfl,r⟩;exact ⟨p,r⟩
  rintro ⟨p,r⟩;exact ⟨_,p,rfl,rfl,r⟩

theorem separateMode (c k t es s n b)
    (h : (proceed c k t es (s,n)).solidarity=some b) : s=.regular := by
  obtain ⟨_,_,r,_⟩ := (permitted ..).mp h
  cases s <;> simp [selected,mode] at r ⊢

theorem publicTape (o id k v e t es s n b) :
    (∃ ys, purchaseCase o id k v e t es=some ys ∧ Outcome.mk s n (some b) ∈ ys) ↔
      untaken o k t es=true ∧ (∃ xs, legal o id k v e=some xs) ∧ e.allows false=true ∧ s=.regular ∧
      dueNow .regular v (PublicPrice.cover o id) k=n ∧
      go (selected (PublicPrice.cover o id) .regular) k.debt k.cut t es=some b := by
  cases test : untaken o k t es
  · simp [purchaseCase,test]
  simp only [purchaseCase,test,if_true,eq_self,true_and,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨xs,h,rfl⟩,z⟩
    obtain ⟨m,a⟩ := (routed ..).mp z
    have exactMode := separateMode (PublicPrice.cover o id) k t es s n b a
    subst s
    obtain ⟨g,r⟩ := (statutory _ _ _ _ _ _ _ _ h).mp m
    exact ⟨⟨_,h⟩,g.elim And.right (fun u => by cases u.1),rfl,r,a⟩
  rintro ⟨⟨xs,h⟩,g,rfl,r,a⟩
  exact ⟨_,⟨_,h,rfl⟩,(routed ..).mpr
    ⟨(statutory _ _ _ _ _ _ _ _ h).mpr ⟨Or.inl ⟨rfl,g⟩,r⟩,a⟩⟩

theorem contractTape (c k v e t es s n b) :
    (∃ ys, byPact c k v e t es=some ys ∧ Outcome.mk s n (some b) ∈ ys) ↔
      (∃ xs, written c k v e=some xs) ∧ e.allows false=true ∧ s=.regular ∧
      c.guaranty.route=.solidary ∧ dueNow .regular v c k=n ∧
      go (selected c .regular) k.debt k.cut t es=some b := by
  simp only [byPact,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨xs,h,rfl⟩,z⟩
    obtain ⟨m,a⟩ := (routed ..).mp z
    have exactMode := separateMode c k t es s n b a
    subst s
    obtain ⟨_,⟨j,g,r⟩,u⟩ := (agreement _ _ _ _ _ _ _ h).mp m
    simp at r
    exact ⟨⟨_,h⟩,r.1 ▸ g,rfl,r.2,u,a⟩
  rintro ⟨⟨xs,h⟩,g,rfl,rt,r,a⟩
  have legalForm : contract c.guaranty.formation=true := by
    simp only [written] at h
    split at h <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true,and_assoc] at ok
    exact ok.1
  exact ⟨_,⟨_,h,rfl⟩,(routed ..).mpr
    ⟨(agreement _ _ _ _ _ _ _ h).mpr
      ⟨legalForm,⟨false,g,Or.inr (Or.inr ⟨rfl,rfl,rt⟩)⟩,r⟩,a⟩⟩

end Dogma.Personal.Routes.Choice.Path
