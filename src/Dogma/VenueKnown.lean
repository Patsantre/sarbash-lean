import Dogma.VenueContinuous


set_option autoImplicit false
namespace Dogma.Venue.History.Continuous

def knownAll (s : Span) (r : Reading) (v : Source) :=
  decide (v=.allChanges) && valid s && s.entries.all (fun e => (address s r e).isSome)

def Determinate (s : Span) (r : Reading) :=
  Valid s ∧ ∀ t, inside s t=true → ∃ a, site s r t .allChanges=some a

theorem recordedInside {s : Span} (h : Valid s) {e : Entry} (j : e ∈ s.entries) :
    inside s e.time=true := by
  have w := onRecord h e j .allChanges
  simp only [lookupAt] at w
  split at w
  · rename_i ok
    exact ((Bool.and_eq_true ..).mp ok).2
  contradiction

theorem recordwise (s r) :
    Determinate s r ↔ Valid s ∧ ∀ e ∈ s.entries, ∃ a, AtSite s r e a := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    intro e j
    obtain ⟨a,q⟩ := k _ (recordedInside h j)
    rw [site,onRecord h e j] at q
    exact ⟨a,(address_iff ..).mp q⟩
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    intro t u
    obtain ⟨e,j,hits,_⟩ := lastChange h u
    obtain ⟨a,g⟩ := k e j
    refine ⟨a,?_⟩
    rw [site,hits]
    exact (address_iff ..).mpr g

theorem knownAll_iff (s r v) :
    knownAll s r v = true ↔ v=.allChanges ∧ Determinate s r := by
  have one (e : Entry) : (address s r e).isSome = true ↔ ∃ a, AtSite s r e a := by
    simp only [← address_iff]
    cases address s r e <;> simp
  rw [recordwise]
  simp only [knownAll,Bool.and_eq_true,decide_eq_true_eq,valid_iff,List.all_eq_true,one,and_assoc]

theorem uniqueAt {s r v} (k : knownAll s r v=true) {t} (j : inside s t=true) :
    ∃ a, site s r t v = some a ∧ ∀ b, site s r t v = some b → b=a := by
  obtain ⟨rfl,_,g⟩ := (knownAll_iff ..).mp k
  obtain ⟨a,y⟩ := g t j
  exact ⟨a,y,fun _ h => Option.some.inj (h.symm.trans y)⟩

theorem noAnswer {s r} (h : Valid s) :
    knownAll s r .allChanges = false ↔
      ∃ e ∈ s.entries, inside s e.time=true ∧
        lookupAt s e.time .allChanges=some e ∧ site s r e.time .allChanges=none := by
  constructor
  · intro k
    apply Classical.byContradiction
    intro n
    have p : knownAll s r .allChanges = true := by
      refine (knownAll_iff ..).mpr ⟨rfl,(recordwise ..).mpr ⟨h,?_⟩⟩
      intro e j
      have atE := onRecord h e j .allChanges
      cases l : address s r e with
      | none => exact False.elim (n ⟨e,j,recordedInside h j,atE,by simp [site,atE,l]⟩)
      | some a => exact ⟨a,(address_iff ..).mp l⟩
    rw [k] at p
    contradiction
  · rintro ⟨e,_,j,_,no⟩
    cases l : knownAll s r .allChanges with
    | false => rfl
    | true =>
        obtain ⟨a,w,_⟩ := uniqueAt l j
        rw [no] at w
        contradiction

theorem preservedKnown {s r v a} (h : assess s r v = .preserved a) :
    knownAll s r v=true := by
  obtain ⟨rfl,d,g⟩ := (stable ..).mp h
  exact (knownAll_iff ..).mpr ⟨rfl,d,fun t m => ⟨a,g t m⟩⟩

end Dogma.Venue.History.Continuous
