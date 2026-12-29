import Dogma.PartialDestinationPosting



set_option autoImplicit false
namespace Dogma.Personal.Cash.PartialDestination.Dates
open Destination Designation

def period (c : Promise.Cover) (e : Entry) :=
  match c.words with
  | .series ex fut =>
    (ex && decide (e.born ≤ c.signed.day)) || (fut && decide (c.signed.day ≤ e.born))
  | _ => true

theorem period_iff (c : Promise.Cover) (e : Entry) (ex fut)
    (s : c.words=.series ex fut) :
    period c e=true ↔ ∃ p, (if (Moment.mk e.born p).through c.signed then ex else fut)=true := by
  simp only [period,s,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨ok,b⟩ | ⟨ok,b⟩)
    · have a : (Moment.mk e.born 0).through c.signed=true := by
        simp [Moment.through_iff];omega
      exact ⟨0,by simp [a,ok]⟩
    · have a : (Moment.mk e.born (c.signed.pos+1)).through c.signed=false := by
        simp [←Bool.not_eq_true,Moment.through_iff];omega
      exact ⟨_,by rw [if_neg (by rw [a];decide),ok]⟩
  rintro ⟨p,a⟩
  split at a
  · rename_i q
    simp [Moment.through_iff] at q
    exact Or.inl ⟨a,by omega⟩
  · rename_i q
    simp [Moment.through_iff] at q
    exact Or.inr ⟨a,by omega⟩

theorem needed (c : Promise.Cover) (e : Entry) (y : Promise.DebtBalance) (t : Moment)
    (eq : y.file.debt=e.bond) (day : y.file.born.day=e.born) (a : attaches c y t=true) :
    possible c e.bond=true ∧ period c e=true := by
  refine ⟨eq ▸ necessary _ _ _ a,?_⟩
  have h := ((attachment ..).mp a).2.1
  cases s : c.words <;> try solve | simp only [period,s]
  apply (period_iff _ _ _ _ s).mpr
  refine ⟨y.file.born.pos,?_⟩
  rw [←day]
  simp only [included,s,Bool.and_eq_true] at h
  exact h.2

def safe (i : Input) :=
  i.debts.all fun e => e.secured || !(possible i.cover e.bond && period i.cover e)



def project (i : Input) :=
  {i with cover:={i.cover with words:=.keys [i.anchor.bond.key]}}

def checkDate (i : Input) :=
  attaches i.cover i.balance i.cash.whenPaid && safe i && check (project i)

def Supported (i : Input) :=
  attaches i.cover i.balance i.cash.whenPaid=true ∧
    (∀ e ∈ i.debts, e.secured=false → possible i.cover e.bond=true → period i.cover e=false) ∧
    Facts (project i)

theorem supported (i : Input) : checkDate i=true ↔ Supported i := by
  simp only [checkDate,safe,Bool.and_eq_true,List.all_eq_true,check_iff,Supported,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro e
  cases e.secured <;> cases possible i.cover e.bond <;> simp

theorem unprotected {i} (h : Supported i) {e : Entry} (m : e ∈ i.debts)
    (n : e.bond.key ≠ i.anchor.bond.key)
    (y : Promise.DebtBalance) (eq : y.file.debt=e.bond) (day : y.file.born.day=e.born) (t) :
    attaches i.cover y t=false ∧ Promise.recover i.cover y t=none := by
  have b : e.secured=false := Bool.eq_false_iff.mpr fun yes =>
    n (congrArg (fun x : Entry => x.bond.key) ((h.2.2.only m).mp yes))
  have off : attaches i.cover y t=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    have g := needed _ _ _ _ eq day a
    exact Bool.false_ne_true ((h.2.1 e m b g.1).symm.trans g.2)
  refine ⟨off,?_⟩
  cases k : Promise.recover i.cover y t with
  | none => rfl
  | some r => exact False.elim (Bool.false_ne_true (off.symm.trans (actionNeeds _ _ _ _ k)))

theorem preserved {i} (h : Facts i) : Supported i := by
  refine ⟨h.attached,fun e m n a => False.elim (Bool.false_ne_true
    (((h.apart e m).2 n).symm.trans a)),?_⟩
  refine ⟨h.exclusive,h.ordinary,h.sole,h.another,h.identified,h.birth,h.capital,h.size,
    ?_,?_,h.positive,h.pool,h.paid,h.insufficient⟩
  · intro e m
    refine ⟨(h.apart e m).1,fun n => ?_⟩
    have diff : e.bond.key ≠ i.anchor.bond.key := by
      intro eq
      have k := h.pool.2.2.1.key m h.member.1 eq
      exact Bool.false_ne_true (n.symm.trans ((h.only m).mpr k))
    simp [project,possible,refers]
    intro _
    change ((e.bond.key == i.anchor.bond.key) || false)=false
    simp [diff]
  · obtain ⟨u,_,a,b,c,d,e,f,g,l,r,q⟩ := (attachment ..).mp h.attached
    apply (attachment ..).mpr
    refine ⟨u,?_,a,b,c,d,e,f,g,l,r,q⟩
    simp [project,included,agreed,related,refers,h.identified,l,r,List.isEmpty]
end Dogma.Personal.Cash.PartialDestination.Dates
