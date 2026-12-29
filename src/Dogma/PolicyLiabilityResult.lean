import Dogma.PolicyLiabilityLedger
set_option autoImplicit false
namespace Dogma.Cession.Policy.Liability

structure Account where
  applies : Bool
  responsible : Bool
  entries : List Row
  deriving DecidableEq, Repr

def book (f : Claim) (xs : List Tranche) (a b : Bool) : Account :=
  ⟨a,b,ledger f (a && b) f.right.b.units xs⟩

def answers (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  if check d f xs t=.ready then
    f.applicable.options.bind fun a => d.responsible.options.map (book f xs a)
  else []

def Consistent (d : File) (f : Claim) (xs : List Tranche) (t : Moment) (a : Account) :=
  Complete d f xs t ∧ f.applicable.allows a.applies=true ∧
    d.responsible.allows a.responsible=true ∧
    Course f t (a.applies && a.responsible) f.right.b.units xs a.entries

theorem certified (d f xs t a b) :
    book f xs a b ∈ answers d f xs t ↔
      Complete d f xs t ∧ f.applicable.allows a=true ∧ d.responsible.allows b=true := by
  unfold answers
  split
  · next h =>
    have k := (check_iff ..).mp h
    simp [Dogma.Joint.collect,Evidence.option_iff,k,book]
    constructor
    · rintro ⟨x,i,y,j,rfl,rfl,_⟩; exact ⟨i,j⟩
    · rintro ⟨i,j⟩; exact ⟨_,i,_,j,rfl,rfl,rfl⟩
  · next h =>
    have k := mt (check_iff ..).mpr h
    simp [k]

theorem answers_iff (d f xs t p) : p ∈ answers d f xs t ↔ Consistent d f xs t p := by
  have all (a b) (h : Complete d f xs t) (ys) :
      ledger f (a && b) f.right.b.units xs=ys ↔
      Course f t (a && b) f.right.b.units xs ys :=
    course_iff h.1.1 _ _ _ ys (fun x m => ⟨h.1.2.2.2.2 x m,h.2.2.2 x m⟩)
  constructor
  · unfold answers
    split
    · next h =>
      intro q
      obtain ⟨a,i,j⟩ := Dogma.Joint.collect.mp q
      obtain ⟨b,k,rfl⟩ := List.mem_map.mp j
      have u := (check_iff ..).mp h
      exact ⟨u,(Evidence.option_iff ..).mp i,(Evidence.option_iff ..).mp k,(all a b u _).mp rfl⟩
    · simp
  · cases p with
    | mk a b rs =>
      rintro ⟨h,i,j,g⟩
      obtain rfl := (all a b h rs).mpr g
      exact (certified ..).mpr ⟨h,i,j⟩

theorem witness (e : Evidence) (h : e≠.conflict) : ∃ a, e.allows a=true := by
  cases e <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩ | contradiction

theorem nonempty (d f xs t) : (∃ p, p ∈ answers d f xs t) ↔ check d f xs t=.ready := by
  rw [check_iff]
  constructor
  · rintro ⟨p,h⟩;exact ((answers_iff ..).mp h).1
  · intro h
    obtain ⟨a,i⟩ := witness _ h.2.2.1
    obtain ⟨b,j⟩ := witness _ h.2.1
    exact ⟨_,(certified d f xs t a b).mpr ⟨h,i,j⟩⟩

theorem uniquePlan {d f xs t p} (h : p ∈ answers d f xs t) :
    p=book f xs p.applies p.responsible := by
  unfold answers at h
  split at h
  · obtain ⟨_,_,m⟩ := Dogma.Joint.collect.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; rfl
  · cases h

theorem amounts {d f xs t p} (h : p ∈ answers d f xs t) :
    let n := f.right.b.units
    p.entries.map Row.received = xs.map Tranche.receipt ∧
    total p.entries = (if p.applies && p.responsible then min n (given xs) else 0) ∧
    total p.entries + rest (p.applies && p.responsible) n (given xs) = n := by
  rw [uniquePlan h]
  exact ⟨(preserve ..).1, count_all ..,(preserve ..).2⟩

theorem possible (d f xs t k) :
    (∃ p ∈ answers d f xs t, total p.entries=k) ↔
      Complete d f xs t ∧ ∃ a b, f.applicable.allows a=true ∧
        d.responsible.allows b=true ∧
        (if a && b then min f.right.b.units (given xs) else 0)=k := by
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨v,i,j,_⟩ := (answers_iff ..).mp h
    exact ⟨v,_,_,i,j,(amounts h).2.1.symm.trans e⟩
  · rintro ⟨h,a,b,i,j,e⟩
    have m := (certified d f xs t a b).mpr ⟨h,i,j⟩
    exact ⟨_,m,(amounts m).2.1.trans e⟩

end Dogma.Cession.Policy.Liability
