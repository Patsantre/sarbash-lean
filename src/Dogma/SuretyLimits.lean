import Dogma.SuretyAmendment

set_option autoImplicit false
namespace Dogma.Personal.Amend

def unbounded : Advance := ⟨true,none,none⟩

theorem blank (v a c xs cut known) :
    terms v a c unbounded xs cut known = terms v a c {} xs cut known := by
  simp [terms,unbounded,limited,stays,allowedDate,harmless,Option.all,Option.any,Nat.min_comm]

theorem upper (v : Scope) (a : Terms) (c : Change) (p : Advance) (xs cut known d)
    (explicit : p.explicit=true) (bound : p.latest=some d)
    (prior : a.date ≤ d) (no : assents c cut known xs=false) :
    (terms v a c p xs cut known).2.date ≤ d := by
  have delay (ok : allowedDate a c p=true) : c.terms.date ≤ d := by
    obtain ⟨_,⟨e,k,t⟩,_⟩ := (date_iff ..).mp ok
    rw [bound] at k
    cases k
    exact t
  have main (ok : stays a c p = true) : c.terms.date ≤ d := by
    rcases ((scope_iff ..).mp ok).2 with ⟨_,_,y⟩ | ⟨_,y⟩
    · rcases y with u | u | u
      · simp [explicit] at u
      · exact Nat.le_trans u prior
      · exact u d bound
    · rcases y with u|u
      · exact Nat.le_trans u.2 prior
      · exact delay ((date_iff ..).mpr u)
  unfold terms
  split
  · exact prior
  · simp only [no,Bool.false_or]
    split
    · next ok => exact main ok
    · unfold limited
      split
      · dsimp only
        split
        · next ok => exact delay ok
        · exact prior
      · exact prior

theorem harmlessChange (v : Scope) (a : Terms) (c : Change) (xs cut known)
    (active : c.day ≤ cut) (better : c.terms.amount ≤ a.amount)
    (time : c.timeRisk=false) (other : c.otherHarm=false) :
    (terms v a c {} xs cut known).2 = c.terms := by
  simp [terms,Nat.not_lt.mpr active,stays,harmless,time,other,better]

theorem bothLimits (v : Scope) (a : Terms) (c : Change) (p : Advance) (xs cut known)
    (grows : a.amount < c.terms.amount) (later : a.date < c.terms.date)
    (no : assents c cut known xs=false)
    (whole : (terms v a c p xs cut known).2=c.terms) :
    (∃ m, p.maxAmount=some m ∧ c.terms.amount ≤ m) ∧ DateRange a c p := by
  unfold terms at whole
  simp only [no,Bool.false_or] at whole
  split at whole
  · have x := congrArg Terms.amount whole
    exact False.elim (Nat.ne_of_lt grows x)
  · split at whole
    · next ok =>
      rcases ((scope_iff ..).mp ok).2 with h|⟨h,k⟩
      · exact False.elim ((Nat.not_le.mpr grows) h.2.1)
      exact ⟨(h.resolve_left (Nat.not_le.mpr grows)).2,
        k.resolve_left (fun r => (Nat.not_le.mpr later) r.2)⟩
    · have x := congrArg Terms.amount whole
      have y := congrArg Terms.date whole
      simp only [limited] at x y
      split at x
      · next test =>
        simp only [test,if_true] at y
        split at y
        · next ok =>
          refine ⟨?_,(date_iff ..).mp ok⟩
          dsimp only at x
          cases u : p.maxAmount <;> simp [u] at x ⊢ <;> omega
        · exact False.elim (Nat.ne_of_lt later y)
      · dsimp only at x
        omega

def revised (risk : Bool) : Change := ⟨8,4,⟨110,24⟩,risk,false⟩
def trial (v : Scope) (p : Advance) (risk := false) (xs : List Specific := []) :=
  (terms v ⟨105,12⟩ (revised risk) p xs 5 5).2

theorem crossed :
    trial .whole ⟨true,some 110,some 23⟩=⟨105,12⟩ ∧
    trial .whole ⟨true,some 110,some 23⟩ true=⟨105,12⟩ ∧
    trial .whole ⟨true,some 110,some 24⟩ true=⟨110,24⟩ ∧
    trial .whole ⟨true,some 110,none⟩=⟨105,12⟩ ∧
    trial .severable ⟨true,some 110,some 23⟩=⟨110,12⟩ ∧
    trial .severable ⟨true,some 109,some 24⟩=⟨109,24⟩ ∧
    trial .severable unbounded=⟨105,12⟩ ∧
    trial .severable {}=⟨105,12⟩ ∧
    trial .whole ⟨true,some 110,some 23⟩ true [⟨8,5,5⟩]=⟨110,24⟩ ∧
    trial .whole ⟨true,some 110,some 23⟩ true [⟨8,6,5⟩]=⟨105,12⟩ ∧
    (delay (some 23) false).2=⟨100,12⟩ ∧ (delay none false).2=⟨100,24⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Amend
