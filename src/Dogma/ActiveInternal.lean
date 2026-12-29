import Dogma.ActiveWholeTable



set_option autoImplicit false
namespace Dogma.Plural.Active.Division

def wires (r : Receipt) (c : Moment) (xs : List Wire) :=
  let f := file r
  xs.filter fun x => x.time.through c && x.deal==f.deal && x.what.forKey==f.key &&
    internal f .holders x.what.giver x.what.recipient

def prepared (r : Receipt) (c : Moment) (xs : List Wire) (full : Evidence) :=
  let ys := wires r c xs
  let u := scope r.a r.tape c
  full==.yes && r.t.through c && Trace.ordered ys &&
    EventKeys.disjoint u.handovers ys && EventKeys.disjoint u.demands ys &&
    ys.all fun x => r.t.earlier x.time && x.what.giver==r.p &&
      x.what.object==(file r).object && decide (0<x.what.units)

theorem entries (r c xs x) : x∈wires r c xs ↔
    x∈xs ∧ x.time.through c=true ∧ x.deal=(file r).deal ∧ x.what.forKey=(file r).key ∧
    x.what.giver∈(file r).group.holders.ids ∧ x.what.recipient∈(file r).group.holders.ids ∧
    x.what.giver≠x.what.recipient := by
  simp [wires,List.mem_filter,internal,Parties.member_iff,File.side,and_assoc]

theorem required (r c xs full) : prepared r c xs full=true ↔
    let ys := wires r c xs
    let u := scope r.a r.tape c
    full=.yes ∧ r.t.through c=true ∧ Trace.Admissible ys ∧
    (∀ x∈u.handovers,∀ y∈ys,x.uid≠y.uid) ∧ (∀ x∈u.demands,∀ y∈ys,x.uid≠y.uid) ∧
    ∀ x∈ys,r.t.earlier x.time=true ∧ x.what.giver=r.p ∧ x.what.object=(file r).object ∧
      0<x.what.units := by
  simp [prepared,Trace.ordered_iff,EventKeys.disjoint_iff,List.all_eq_true,and_assoc]

def amounts (q : Person) : List Wire → Nat
  | [] => 0
  | x::xs => (if x.what.recipient=q then x.what.units else 0) + amounts q xs

theorem actual {r c xs full} (h : prepared r c xs full=true) (q : Person) (n : Nat) :
    volume (Forms.obligation (file r) r.p q n) c (wires r c xs) = amounts q (wires r c xs) := by
  have g := ((required ..).mp h).2.2.2.2.2
  have key (x) (m : x∈wires r c xs) :
      x.time.through c=true ∧
      ((Forms.obligation (file r) r.p q n).direct x=true ↔ x.what.recipient=q) := by
    obtain ⟨_,t,d,b,_⟩ := (entries ..).mp m
    obtain ⟨_,p,i,z⟩ := g _ m
    exact ⟨t,by simp [Forms.obligation,File.route,Bond.direct,d,b,p,i,z]⟩
  generalize wires r c xs=ys at key ⊢
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    obtain ⟨i,j⟩ := key _ (.head _)
    simp only [volume,amounts,i,j,true_and,ih (fun x m => key x (.tail _ m))]

structure Statement where
  scale : Nat
  paid : Nat
  balance : Account
  deriving Repr, DecidableEq

def remaining (r : Receipt) (c : Moment) (xs : List Wire) (full : Evidence) (q : Person) :=
  if prepared r c xs full then
    (claim r q).map fun y =>
      let n := amounts q (wires r c xs)
      Statement.mk y.count n (settle y.total (n*y.count))
  else none

theorem statement (r c xs full q z) : remaining r c xs full q=some z ↔
    prepared r c xs full=true ∧
    ∃ y,claim r q=some y ∧ z.scale=y.count ∧ z.paid=amounts q (wires r c xs) ∧
      Balances y.total (z.paid*z.scale) z.balance := by
  cases z with
  | mk a b k =>
    cases e : prepared r c xs full
    · simp [remaining,e]
    cases g : claim r q with
    | none => simp [remaining,e,g]
    | some y =>
      simp [remaining,e,g,←settle_iff]
      constructor
      · rintro ⟨rfl,rfl,h⟩;exact ⟨rfl,rfl,h⟩
      rintro ⟨rfl,rfl,h⟩;exact ⟨rfl,rfl,h⟩

theorem allMoney (ps : List Person) (xs : List Wire)
    (k : Many.Distinct ps) (m : ∀ x∈xs,x.what.recipient∈ps) :
    sum (ps.map fun p => (p,amounts p xs))=total xs := by
  induction xs with
  | nil =>
    clear m k
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa [sum,amounts,total] using ih
  | cons x xs ih =>
    have add (ls : List Person) :
        sum (ls.map fun p => (p,amounts p (x::xs)))=
        ShareBack.byPerson x.what.recipient (equalTable ls x.what.units)+
          sum (ls.map fun p => (p,amounts p xs)) := by
      induction ls with
      | nil => rfl
      | cons p ls hw =>
        change ((if x.what.recipient=p then x.what.units else 0)+amounts p xs)+
          sum (ls.map fun q => (q,amounts q (x::xs))) =
          ((if x.what.recipient=p then x.what.units else 0)+
            ShareBack.byPerson x.what.recipient (equalTable ls x.what.units))+
          (amounts p xs+sum (ls.map fun q => (q,amounts q xs)))
        rw [hw]
        omega
    have e := (computed ps x.what.units).1
    have a := ShareBack.oneEntry _ _ (show Many.Distinct ((equalTable ps x.what.units).map Prod.fst)
      by rw [e];exact k) (e.symm ▸ m x (.head _))
    simp [equalTable] at a
    obtain ⟨_,_,_,g⟩ := a
    change x.what.units = ShareBack.byPerson x.what.recipient (equalTable ps x.what.units) at g
    rw [add,ih (fun y t => m y (.tail _ t)),←g]
    rfl
end Dogma.Plural.Active.Division
