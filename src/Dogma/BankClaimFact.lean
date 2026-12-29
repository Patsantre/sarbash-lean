import Dogma.BankClaimClock


set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Clock
open Call.Trigger.Fault (Clause Cover History Ground grounds grounds_iff fact)
theorem prior {x u t} (h : Certain x t) (k : Moment.through u t=true) : Certain x u := by
  simp only [Certain,Moment.through_iff] at *
  rcases h with h|⟨a,b⟩
  · exact .inl (by omega)
  by_cases q : u.day < (doc x).last
  · exact .inl q
  refine .inr ⟨by omega,?_⟩
  intro n e
  specialize b n e
  omega
theorem inTime {x t} (h : arrival x=some t) :
    onTime x=some true ↔ Certain x t := by
  obtain ⟨_,_,g,p,z,e⟩ := (latest_iff ..).mp h
  rw [timely]
  constructor
  · intro q
    obtain ⟨m,a,b⟩ := (moment ..).mp (q p z)
    exact Option.some.inj (a.symm.trans e) ▸ b
  · intro q r w
    obtain ⟨u,c,v⟩ := g r w
    exact (moment ..).mpr ⟨u,c,prior q v⟩

def verified (x : Case) (p : Cover) (h : History) :=
  (arrival x).map fun t => grounds (doc x) p h t
def factAt (x : Case) (h : History) (r : Clause) :=
  (arrival x).map fun t => fact (doc x) h t r
def together (x : Case) (p : Cover) (h : History) :=
  (verified x p h).map fun rs => if clean x then rs else []
def delivered (x : Case) :=
  resolved x=true ∧ entry x=true ∧ matched x=true ∧ covered x=some true ∧
  relevant x=true ∧ (∀ r ∈ rows x, Visible x r)
theorem both_iff (x p h r) : (∃ rs, together x p h=some rs ∧ r ∈ rs) ↔
    ∃ t, Current x t ∧ delivered x ∧ Certain x t ∧ Call.Trigger.Fault.Ground (doc x) p h t r := by
  have iff (t) (u : Current x t) : clean x=true ↔ delivered x ∧ Certain x t := by
    rw [clear,←inTime ((latest_iff ..).mpr u),timely]
    simp only [delivered,u.1,u.2.1,true_and,and_assoc]
  unfold together verified
  constructor
  · rintro ⟨rs,v,a⟩
    obtain ⟨z,m,rfl⟩ := Option.map_eq_some'.mp v
    obtain ⟨t,g,rfl⟩ := Option.map_eq_some'.mp m
    have j := (latest_iff ..).mp g
    cases c : clean x with
    | false => simp [c] at a
    | true =>
      rw [if_pos c] at a
      exact ⟨t,j,(iff t j |>.mp c).1,(iff t j |>.mp c).2,(grounds_iff ..).mp a⟩
  · rintro ⟨t,j,d,g,k⟩
    have a := (latest_iff ..).mpr j
    have c := (iff t j).mpr ⟨d,g⟩
    refine ⟨_,?_,(grounds_iff ..).mpr k⟩
    simp [a,c]
theorem unaffected (x q p h) : together (changeTruth x q) p h=together x p h := by
  have a : clean (changeTruth x q)=clean x := by
    have e : clean (changeTruth x q)=true ↔ clean x=true := by
      simp only [clear_iff,stable]
    cases g : clean (changeTruth x q) <;> cases d : clean x <;> simp_all
  have l (m ps) : latest (changeTruth x q) m ps=latest x m ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [latest,ih]; rfl
  have u : arrival (changeTruth x q)=arrival x := by
    simp only [arrival,l]
    rfl
  simp only [together,verified,u,a]
  rfl
theorem sameTime (x : Case) (t u : Moment) (a : Current x t) (b : Current x u) : t=u :=
  Option.some.inj (((latest_iff ..).mpr a).symm.trans ((latest_iff ..).mpr b))
theorem unsettled (x p h) : together x p h=none ↔ ¬∃ t, Current x t := by
  simp only [together,verified,← latest_iff]
  cases arrival x <;> simp
end Dogma.Guarantee.Desk.Clock
