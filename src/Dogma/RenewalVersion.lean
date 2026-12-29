import Dogma.RenewalSupplement
import Dogma.RenewalStatement



set_option autoImplicit false
namespace Dogma.Renewal.Supplement.Version

abbrev Text := Terms × Fields

def original (f : Annex) : Text := (f.main.first,f.record.first)
def revised (f : Annex) : Text := (modified f.main,f.record.second)
def replacement (f : Annex) : Text := (f.main.second,f.record.second)

def commands (f : Annex) : Effect → List Text
  | .original => [original f]
  | .revised => [revised f]
  | .substituted => [replacement f]
  | .both => [original f,replacement f]

def different (f : Annex) :=
  Different f.main.first f.main.second ∨ f.record.first≠f.record.second

theorem earlierGone (f a) (h : different f) :
    original f ∉ commands f a ↔ a=.revised ∨ a=.substituted := by
  rcases h with k|k
  · obtain ⟨x,y⟩ := superseded _ k
    cases a <;> simp [commands,original,revised,replacement,x,y]
  cases a <;> simp [commands,original,revised,replacement,k]

theorem lostNumber (f a) (h : f.main.first.b.key≠f.main.second.b.key) :
    f.main.first.b.key ∉ (commands f a).map (fun z => z.1.b.key) ↔ a=.substituted := by
  cases a <;> simp [commands,original,revised,replacement,modified,h]

def result (v : Reading) (f : Annex) (t : Moment) (extra : Fallback) :=
  if applyTo v f t then Effect.substituted else
  match extra with
  | .noOther => Effect.original
  | .amendment => Effect.revised
  | .inAddition => Effect.both

theorem selected (v f t a) :
    (result v f t a=.substituted ↔ applyTo v f t=true) ∧
    (result v f t a=.revised ↔ applyTo v f t=false ∧ a=.amendment) := by
  cases b : applyTo v f t <;> cases a <;> simp [result,b]

theorem exact (v f t a) (m : result v f t a=.substituted) :
    SameAct f t ∧ different f ∧ commands f (result v f t a)=[replacement f] ∧
    original f ∉ commands f (result v f t a) := by
  have s := (selected ..).1.mp m
  have b : SameAct f t ∧ different f := by
    cases v
    · exact (broad ..).mp s
    obtain ⟨u,j⟩ := (narrow ..).mp s
    exact ⟨u,Or.inl (Or.inl j)⟩
  exact ⟨b.1,b.2,by rw [m];rfl,(earlierGone _ _ b.2).mpr (Or.inr m)⟩

theorem place (f : Annex) (h : f.record.first.place≠f.record.second.place) :
    original f ∉ commands f .revised ∧
    (commands f .revised).map (fun z => (z.1.b.key,z.2.place)) =
      [(f.main.first.b.key,f.record.second.place)] ∧
    (commands f .substituted).map (fun z => (z.1.b.key,z.2.place)) =
      [(f.main.second.b.key,f.record.second.place)] :=
  ⟨(earlierGone _ _ (Or.inr (fun k => h (congrArg Fields.place k)))).mpr (Or.inl rfl),rfl,rfl⟩
end Dogma.Renewal.Supplement.Version
