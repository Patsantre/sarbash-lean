import Dogma.DemandUnified
set_option autoImplicit false
namespace Dogma.DemandTime

private theorem precedes (m x y : Moment) (a : m.through x = true)
    (b : x.through y = true) : m.through y = true := by
  simp only [Moment.through_iff] at *
  omega

private theorem firstMoment (ms : List Moment) (h : ∃ x, x ∈ ms) :
    ∃ m ∈ ms, ∀ x ∈ ms, m.through x = true := by
  induction ms with
  | nil => simp at h
  | cons x xs ih =>
    have refl : x.through x = true := by simp [Moment.through_iff]
    by_cases ok : ∃ y, y ∈ xs
    · obtain ⟨m,hm,low⟩ := ih ok
      by_cases a : x.through m = true
      · refine ⟨x,by simp,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|k
        · exact refl
        · exact precedes _ _ _ a (low z k)
      · refine ⟨m,List.mem_cons.mpr (.inr hm),?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|k
        · simp only [Moment.through_iff] at *
          omega
        · exact low z k
    · refine ⟨x,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|k
      · exact refl
      · exact False.elim (ok ⟨z,k⟩)

theorem starts_iff (b v t cut xs) :
    (∃ d, d ∈ deadlines b v t cut xs) ↔
    Trace.Admissible xs ∧ t.clause.fixed = none ∧
    (t.clause.form = .unscheduled ∨ t.clause.form = .demand) ∧
    ∃ y, Started b (clock v t) cut xs y := by
  constructor
  · rintro ⟨d,z⟩
    obtain ⟨m,⟨a,p,q,r,_⟩,_⟩ := (deadlines_iff ..).mp z
    exact ⟨p,q,r,m,a⟩
  · rintro ⟨p,q,r,y,hy⟩
    obtain ⟨m,a,low⟩ := firstMoment (times b (clock v t) cut xs)
      ⟨y,(times_iff ..).mpr hy⟩
    exact ⟨m.day + grace t,(deadlines_iff ..).mpr
      ⟨m,⟨(times_iff ..).mp a,p,q,r,fun z h => low z ((times_iff ..).mpr h)⟩,rfl⟩⟩

theorem one_end (b v t cut xs) :
    (∃ d, deadlines b v t cut xs = [d]) ↔
    Trace.Admissible xs ∧ t.clause.fixed = none ∧
    (t.clause.form = .unscheduled ∨ t.clause.form = .demand) ∧
    ∃ y, Started b (clock v t) cut xs y := by
  rw [← starts_iff]
  have h := atMostOne b v t cut xs
  generalize deadlines b v t cut xs = days at h ⊢
  cases days with
  | nil => simp
  | cons d ds => cases ds <;> simp_all

def twoLetters := [sent 1 1 10 (some 7),sent 2 2 10 (some 3)]
def ended (v : Clock) (t : Terms) (n : Nat) :=
  (deadlines b v t ⟨n,9⟩ twoLetters,
    DefaultTime.debtorLate .with405 v t {DefaultTime.base with cut:=⟨n,9⟩} twoLetters)

theorem competing_dates :
    ended .presentation blank 8 = ([8],false) ∧
    ended .presentation blank 9 = ([8],true) ∧
    ended .receipt blank 9 = ([10],false) ∧
    ended .receipt blank 10 = ([10],false) ∧
    ended .receipt blank 11 = ([10],true) ∧
    ended .receipt {blank with loan:=true} 31 = ([31],false) ∧
    ended .receipt {blank with loan:=true} 32 = ([31],true) ∧
    ended .receipt {blank with loan:=true,different:=some (.terms,5)} 9 = ([8],true) ∧
    ended .presentation {blank with clause:=⟨.contract,.demand,none⟩} 9 = ([8],true) ∧
    deadlines b .receipt blank ⟨3,1⟩ twoLetters = [] ∧
    deadlines b .receipt blank ⟨3,2⟩ twoLetters = [10] ∧
    deadlines b .receipt blank ⟨9,1⟩ twoLetters.reverse = [] := by decide
end Dogma.DemandTime
