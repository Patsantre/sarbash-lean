import Dogma.WhoByChoice



set_option autoImplicit false
namespace Dogma.Plural.Formation.Originating

def eligible (c : Case) := admissible c.facts c.law && admissible c.facts c.offer
def response (c : Case) (d k : Person) :=
  (route c.facts c.law d k, signed c && route c.facts c.offer d k)
def results (cs : List Case) (d k : Person) :=
  Joint.run cs eligible (fun c => response c d k)

def Occurs (s : Option (List Endpoints)) (d k : Person) :=
  ∃ ps, s = some ps ∧ (d,k) ∈ ps

theorem sources {c} (t : eligible c = true) (d k) :
    ((response c d k).1 = true ↔ Occurs (assess c).imposed d k) ∧
    ((response c d k).2 = true ↔ Occurs (assess c).chosen d k) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp t
  unfold Occurs
  rw [byRule,byConsent,and_iff_right ((proper_iff ..).mp a),and_iff_right ((proper_iff ..).mp b)]
  exact ⟨route_iff ..,by simp [response,agreed_iff,route_iff]⟩

theorem jointly (cs d k a b) : (a,b) ∈ results cs d k ↔
    ∃ c ∈ cs, Proper c.facts c.law ∧ Proper c.facts c.offer ∧
      (a=true ↔ Occurs (assess c).imposed d k) ∧ (b=true ↔ Occurs (assess c).chosen d k) := by
  have e (c) : eligible c = true ↔ Proper c.facts c.law ∧ Proper c.facts c.offer := by
    simp [eligible,proper_iff]
  rw [results,Joint.run_iff _ _ _ _ _ e]
  constructor
  · rintro ⟨c,m,⟨p,q⟩,w⟩
    obtain ⟨u,v⟩ := sources ((e c).mpr ⟨p,q⟩) d k
    rw [w] at u v
    exact ⟨c,m,p,q,u,v⟩
  · rintro ⟨c,m,p,q,u,v⟩
    obtain ⟨a',b'⟩ := sources ((e c).mpr ⟨p,q⟩) d k
    exact ⟨c,m,⟨p,q⟩,Prod.ext (Bool.eq_iff_iff.mpr (a'.trans u.symm))
      (Bool.eq_iff_iff.mpr (b'.trans v.symm))⟩

theorem uncoerced {c d k} (h : (response c d k).2 = true) {p}
    (s : d=p ∨ k=p) (t : eligible c = true) (ys : List Choice)
    (no : Choice.mk p (text c) true ∉ ys) :
    response {c with votes:=ys} d k = ((response c d k).1,false) := by
  obtain ⟨ps,b,m⟩ := (sources t d k).2.mp h
  have r := (remove b m s ys no).2
  have g : eligible {c with votes:=ys} = true := t
  refine Prod.ext rfl (Bool.eq_false_iff.mpr ?_)
  intro a
  obtain ⟨_,y,_⟩ := (sources g d k).2.mp a
  rw [r] at y
  contradiction

end Dogma.Plural.Formation.Originating
