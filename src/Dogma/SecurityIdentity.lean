import Dogma.Third
import Dogma.Distinct


set_option autoImplicit false
namespace Dogma.Third
def signedOnce (e : Item Extension) (gs : List (Item Security)) (t : Moment) :=
  if Many.distinct (gs.map Item.deal) then audit e gs t else none

theorem signed_iff (e : Item Extension) (gs : List (Item Security)) (t : Moment) (b : Bond) :
    (∃ bs, signedOnce e gs t = some bs ∧ b ∈ bs) ↔
    Many.Distinct (gs.map Item.deal) ∧ Trace.Admissible gs ∧
      ∃ g ∈ gs, g.time.through t = true ∧ Undertook e g b := by
  by_cases ok : Many.Distinct (gs.map Item.deal) <;>
    simp [signedOnce,Many.distinct_iff,ok,audit_iff]

def released (e : Item Extension) (t : Moment) (gs : List (Item Security)) :=
  (gs.filter fun g => g.time.through t).bind fun g => (guaranty e g).toList

theorem originates (e : Item Extension) (t : Moment) (gs : List (Item Security)) (b : Bond)
    (h : b ∈ released e t gs) : b.deal ∈ gs.map Item.deal := by
  obtain ⟨g,hg,k⟩ := Joint.collect.mp h
  have atG : guaranty e g = some b := by
    cases he : guaranty e g <;> simp [he] at k ⊢
    exact k.symm
  have u := (own_contract ..).mp atG
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := u
  exact List.mem_map.mpr ⟨g,(List.mem_filter.mp hg).1,rfl⟩

theorem deals (e : Item Extension) (t : Moment) (gs : List (Item Security))
    (ok : Many.Distinct (gs.map Item.deal)) :
    Many.Distinct ((released e t gs).map Bond.deal) := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    have tail : Many.Distinct (gs.map Item.deal) := by cases ok; assumption
    have no : g.deal ∉ gs.map Item.deal := by cases ok; assumption
    by_cases seen : g.time.through t = true
    · cases a : guaranty e g with
      | none => simpa [released,seen,a,List.bind] using ih tail
      | some b =>
        have same : b.deal = g.deal := by
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := (own_contract ..).mp a
          rfl
        have out : b.deal ∉ (released e t gs).map Bond.deal := by
          intro h
          obtain ⟨x,hx,hk⟩ := List.mem_map.mp h
          exact no (by rw [← same,← hk]; exact originates e t gs x hx)
        simpa [released,seen,a,List.bind] using Many.Distinct.cons out (ih tail)
    · simpa [released,seen] using ih tail

theorem noDoubling (e : Item Extension) (gs : List (Item Security)) (t : Moment) (bs : List Bond)
    (h : signedOnce e gs t = some bs) : Many.Distinct (bs.map Bond.deal) := by
  by_cases dis : Many.Distinct (gs.map Item.deal)
  · by_cases ord : Trace.Admissible gs
    · have f := Trace.ordered_subset ord (fun g => g.time.through t)
      simp [signedOnce,Many.distinct_iff,dis,audit,Trace.ordered_iff,ord,separate,f] at h
      subst bs
      exact deals e t gs dis
    · simp [signedOnce,Many.distinct_iff,dis,audit,Trace.ordered_iff,ord] at h
  · simp [signedOnce,Many.distinct_iff,dis] at h

def copySigned := {consent with uid := 3, time := ⟨2,2⟩}
theorem copies :
    signedOnce postponement [] ⟨2,2⟩ = some [] ∧
    signedOnce postponement [consent] ⟨2,1⟩ = some [⟨2,8,2,.accessory,30,20,.doAct,.money 1,60⟩] ∧
    (separate postponement [consent,copySigned]).length = 2 ∧
    signedOnce postponement [consent,copySigned] ⟨2,2⟩ = none ∧
    signedOnce postponement [consent,{copySigned with what := {copySigned.what with limit := 61}}]
      ⟨2,2⟩ = none := by decide
end Dogma.Third
