import Dogma.SeveralQuarters

set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Quarters
open Account

def actual (f : File) := total (fun _ => true) (receipts f.payments f.cut)

theorem owners (f) : (parts f).map Part.who=names f := by
  simp [parts,Function.comp_def]

theorem quadruple (f) (a : Group f) : f.debt.units=4*f.share := by
  have size : ∀ ps : List Person, sum Part.face (ps.map fun i => Part.mk i f.share) =
      ps.length * f.share := by
    intro ps
    induction ps with
    | nil => simp [sum]
    | cons _ ps ih => simp [sum,ih,Nat.succ_mul,Nat.add_comm]
  rw [←a.2.2.2.1,parts,size,names,List.length_map,a.2.1]

theorem sameReceipts (f r ask) (q : Standing f r ask) :
    sum (fun z => paid f.payments f.cut z.who) (parts f)=actual f := by
  apply allPaid
  · rw [owners]
    have g := q.1.2.2.2.2.1
    cases g with
    | add _ l => cases l;assumption
  · intro e h
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    obtain ⟨j,l⟩ := List.mem_filter.mp a
    obtain ⟨_,_,_,_,_,_,_,z,t,g,_⟩ := q.2.2.2.2.1.2.2.2.2 e j l b
    exact List.mem_map.mpr ⟨z,t,g⟩

theorem limited (f r ask n) (h : request f r ask=some n) : n + actual f ≤ f.debt.units := by
  obtain ⟨a,rfl⟩ := (request_iff ..).mp h
  rw [←sameReceipts _ _ _ a,←a.1.2.2.2.1]
  exact covered _ _ _ _ _ a.2.2.2.2.2

theorem allAccess (f) (ask : List Person) (n)
    (h : request f .each ask=some n) (a : ∀ i ∈ names f, i ∈ ask) :
    n+actual f=f.debt.units := by
  obtain ⟨g,rfl⟩ := (request_iff ..).mp h
  rw [←sameReceipts _ _ _ g,←g.1.2.2.2.1,shares,←distribute]
  have eq (ps : List Part)
      (m : ∀ p ∈ ps, p.who ∈ names f)
      (bound : ∀ p ∈ ps, paid f.payments f.cut p.who ≤ p.face) :
      sum (fun z => (if includePart f.debt.debtor ask z then z.face-paid f.payments f.cut z.who
        else 0) + paid f.payments f.cut z.who) ps = sum Part.face ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.forall_mem_cons] at m bound
      have ok : includePart f.debt.debtor ask p=true := by simp [includePart,a _ m.1]
      rw [sum,sum,if_pos ok,Nat.sub_add_cancel bound.1,ih m.2 bound.2]
  exact eq _ (fun p j => by rw [←owners f];exact List.mem_map.mpr ⟨p,j,rfl⟩) g.2.2.2.2.2

theorem preferred (f r ask m n)
    (h : request f .each (names f)=some m) (v : request f r ask=some n) : n ≤ m := by
  have b := allAccess _ _ _ h (fun _ g => g)
  have c := limited _ _ _ _ v
  omega

theorem shared (f i ask n) (ok : request f (.overlap i) ask=some n)
    (no : f.debt.debtor ∉ ask) : n=f.share-paid f.payments f.cut i := by
  obtain ⟨g,rfl⟩ := (request_iff ..).mp ok
  have u : EventKeys.Unique ((parts f).map Part.who) := by
    rw [owners]
    have h := g.1.2.2.2.2.1
    cases h with
    | add _ l => cases l;assumption
  have owner : i ∈ names f := g.2.1.1
  have members : ∃ y, y ∈ ask := by
    have a := g.2.2.1
    cases ask with
    | nil => contradiction
    | cons p ps => exact ⟨p,List.mem_cons_self ..⟩
  have e (z : Part) : access (.overlap i) f.debt.debtor ask z=true ↔ i=z.who := by
    rw [access_iff]
    obtain ⟨p,m⟩ := members
    constructor
    · rintro ⟨j,q,rfl|d|⟨d,_⟩|d⟩
      · contradiction
      · cases d
      · cases d
      · exact Rule.overlap.inj d
    · exact fun a => ⟨p,m,.inr (.inr (.inr (congrArg Rule.overlap a)))⟩
  have totalOf (xs : List Part) (l : ∀ z ∈ xs, z.face=f.share) :
      capacity (.overlap i) f.debt.debtor ask (paid f.payments f.cut) xs =
        sum (fun z => if i==z.who then f.share-paid f.payments f.cut i else 0) xs := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.forall_mem_cons] at l
      unfold capacity at *
      rw [sum,sum,ih l.2]
      by_cases eq : i=z.who
      · rw [if_pos ((e z).mpr eq),if_pos ((beq_iff_eq _ _).mpr eq),l.1,eq]
      · simp [e,l.1,eq]
  rw [totalOf,indicator _ _ _ u,owners,if_pos owner]
  intro z hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  rfl

theorem strictly (f i m n)
    (h : request f .each (names f)=some m)
    (v : request f (.overlap i) (names f)=some n)
    (no : f.debt.debtor ∉ names f) (unpaid : actual f=0) :
    m=f.debt.units ∧ n ≤ f.share ∧ n<m := by
  have b := allAccess _ _ _ h (fun _ g => g)
  have c := shared _ _ _ _ v no
  have g := ((request_iff ..).mp h).1.1
  have d := quadruple _ g
  have p := g.2.2.1
  omega
end Dogma.Personal.Team.Book.Quarters
