import Dogma.PromiseBySubject



set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Dogma.Personal.Promise.Selection.Disagreement.Identified

def Separated (c : Case) :=
  ∀ r ∈ c.debts.entries, ∀ s ∈ c.debts.entries,
    r.bond.key = s.bond.key → r.bond.deal = s.bond.deal

def OneBalance (c : Case) :=
  ∀ b ∈ c.books, ledger c b.file.debt = [b]

theorem identify {c d b z} (u : OneBalance c) (m : b ∈ c.books)
    (h : claim (drafting c d .writtenAgreement) c.debts b c.cut = some z) :
    ∃ r, Good c d ⟨r,z⟩ := by
  obtain ⟨r,a,_,e,_,_⟩ := (entitlement ..).mp h
  exact ⟨r,a,b,show ledger c r.bond = [b] by rw [e,u b m],h⟩

theorem common {c d e z r s} (p : Separated c) (u : Good c d ⟨r,z⟩)
    (v : Good c e ⟨s,z⟩) : s = r := by
  obtain ⟨a,i,_⟩ := grounded u
  obtain ⟨b,j,_⟩ := grounded v
  have m : r.bond.key = s.bond.key := i.trans j.symm
  exact u.1.2.2.2 _ b (.inr ⟨p _ a _ b m,m⟩)

theorem old_iff {c} (p : Separated c) (u : OneBalance c) (ds z) :
    certain c ds z = true ↔ ∃ r, stable c ds = some ⟨r,z⟩ := by
  constructor
  · intro h
    obtain ⟨n,t⟩ := (certainty ..).mp h
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨b,m,g⟩ := t d (List.mem_cons_self ..)
      obtain ⟨r,a⟩ := identify u m g
      refine ⟨r,(stable_iff ..).mpr ⟨n,?_⟩⟩
      intro e l
      obtain ⟨w,k,j⟩ := t _ l
      obtain ⟨s,v⟩ := identify u k j
      rw [common p a v] at v
      exact v
  · rintro ⟨r,w⟩
    exact refines w

theorem any_old {c} (u : OneBalance c) (ds z) :
    possible c ds z = true ↔ ∃ r, (⟨r,z⟩ : Request) ∈ alternatives c ds := by
  constructor
  · intro t
    obtain ⟨d,m,b,n,a⟩ := (possibility ..).mp t
    obtain ⟨r,k⟩ := identify u n a
    exact ⟨r,(any_iff ..).mpr ⟨d,m,k⟩⟩
  · rintro ⟨r,h⟩
    obtain ⟨d,m,g⟩ := (any_iff ..).mp h
    obtain ⟨b,n,_,w⟩ := (grounded g).2.2
    exact (possibility ..).mpr ⟨d,m,b,n,w⟩

theorem sameBook {c ds q} (h : stable c ds = some q) :
    ∃ b ∈ c.books, b.file.debt = q.debt.bond ∧ ledger c q.debt.bond = [b] ∧
      ∀ d ∈ ds, select d c.debts = some q.debt ∧
        claim (drafting c d .writtenAgreement) c.debts b c.cut = some q.demand := by
  obtain ⟨n,u⟩ := (stable_iff ..).mp h
  cases ds with
  | nil => contradiction
  | cons d ds =>
    obtain ⟨h,b,t,p⟩ := u d (List.mem_cons_self ..)
    obtain ⟨r,g,_,e,_,_⟩ := (entitlement ..).mp p
    have z := Option.some.inj (((confirm ..).mpr g).symm.trans ((confirm ..).mpr h))
    subst r
    refine ⟨b,onFile t,e.symm,t,?_⟩
    intro k m
    obtain ⟨det,y,ty,v⟩ := u k m
    have z : b = y := (List.cons.inj (t.symm.trans ty)).1
    subst y
    exact ⟨(confirm ..).mpr det,v⟩

theorem incompatible {c ds d e r s} (p : d ∈ ds) (q : e ∈ ds)
    (a : select d c.debts = some r) (b : select e c.debts = some s) (n : r ≠ s) :
    stable c ds = none := by
  cases h : stable c ds with
  | none => rfl
  | some z =>
    obtain ⟨_,_,_,_,m⟩ := sameBook h
    exact False.elim (n (Option.some.inj (a.symm.trans
      ((m _ p).1.trans ((m _ q).1.symm.trans b)))))

end Dogma.Personal.Promise.Selection.Disagreement.Identified
