import Dogma.ActiveSingle


set_option autoImplicit false
namespace Dogma.Plural.Active.Mail

def Local (t : Moment) (xs ys : List Letter) :=
  ∀ e : Letter,e.time.through t=true → (e∈xs ↔ e∈ys)

theorem timely {a d t e} (h : live a d t e=true) : e.time.through t=true := by
  have w := ((live_iff ..).mp h).2.2.2.2.2.1
  simp [Moment.through,w]

theorem sameFree {xs ys t} (h : Local t xs ys) (a d) :
    free a d t xs=free a d t ys := by
  apply Bool.eq_iff_iff.mpr
  rw [free_iff,free_iff]
  constructor
  · intro g e m
    cases l : live a d t e
    · rfl
    exact l.symm.trans (g _ ((h _ (timely l)).mpr m))
  intro g e m
  cases l : live a d t e
  · rfl
  exact l.symm.trans (g _ ((h _ (timely l)).mp m))

theorem sameChoice {xs ys t} (h : Local t xs ys) (w a d p) :
    p∈candidates w a d t xs ↔ p∈candidates w a d t ys := by
  rw [chosen_iff,chosen_iff]
  have step (ls rs) (v : Local t ls rs) :
      (∃ e∈ls,e.what.creditor=p ∧ live a d t e=true ∧
        (w=.all ∨ ¬∃ j∈ls,live a d t j=true ∧ j.time.earlier e.time=true)) →
      ∃ e∈rs,e.what.creditor=p ∧ live a d t e=true ∧
        (w=.all ∨ ¬∃ j∈rs,live a d t j=true ∧ j.time.earlier e.time=true) := by
    rintro ⟨e,m,r,b,g⟩
    refine ⟨e,(v _ (timely b)).mp m,r,b,?_⟩
    rcases g with k|k
    · exact Or.inl k
    right
    rintro ⟨j,n,f,q⟩
    exact k ⟨j,(v _ (timely f)).mpr n,f,q⟩
  exact ⟨step xs ys h,step ys xs (fun e m => (h e m).symm)⟩

theorem sameTarget {xs ys t} (h : Local t xs ys) (w a d) :
    target w a d t xs=target w a d t ys := by
  have v : target w a d t xs=.choice ↔ target w a d t ys=.choice := by
    rw [voluntary,voluntary,←free_iff,←free_iff,sameFree h]
  have m (p) : target w a d t xs=.only p ↔ target w a d t ys=.only p := by
    simp only [claimant,sameChoice h,sameFree h]
  cases g : target w a d t xs with
  | choice => exact ((v.mp g).symm)
  | only p => exact ((m p).mp g).symm
  | contested =>
    cases j : target w a d t ys with
    | contested => rfl
    | choice => have e := v.mpr j;rw [g] at e;contradiction
    | only p => have e := (m p).mpr j;rw [g] at e;contradiction

theorem samePermission {xs ys} {x : Wire} (h : Local x.time xs ys) (u w a) :
    permission u w a xs x=permission u w a ys x := by
  have i (e : Letter) (s : e.time=x.time) := h e (by simp [s,Moment.through])
  have k : xs.all (fun e => e.time != x.time)=ys.all (fun e => e.time != x.time) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,bne_iff_ne]
    exact ⟨fun m e j s => m e ((i e s).mpr j) s,fun m e j s => m e ((i e s).mp j) s⟩
  simp only [permission,route,k,sameTarget h]

def safe (u : Effect) (w : Priority) (a : FileAt) (ls : List Letter)
    (certain : Moment → Bool) (z : Passive.Book) : List Wire → Bool
  | [] => z.due==0
  | x::xs => z.due==0 || (certain x.time &&
      (update u w a ls z x).any fun y => safe u w a ls certain y xs)

theorem zero {u w a ls z} (xs) (h : z.due=0) :
    walk u w a ls z xs=some {z with excess:=z.excess+total xs} := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [walk,update,h,if_true,Option.bind]
    rw [ih (z:=⟨0,z.credits,z.excess+x.what.units⟩) rfl]
    simp [total,Nat.add_assoc]

theorem stable {u w a ls rs certain z xs} (h : safe u w a ls certain z xs=true)
    (g : ∀ t,certain t=true → Local t ls rs) :
    walk u w a ls z xs=walk u w a rs z xs ∧
      ∃ y,walk u w a ls z xs=some y ∧ y.due=0 := by
  induction xs generalizing z with
  | nil => exact ⟨rfl,_,rfl,(beq_iff_eq ..).mp h⟩
  | cons x xs ih =>
    by_cases e : z.due=0
    · rw [zero _ e,zero _ e]
      exact ⟨rfl,_,rfl,e⟩
    simp only [safe,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true] at h
    obtain ⟨b,k⟩ := h.resolve_left e
    have eq : update u w a ls z x=update u w a rs z x := by
      simp only [update,samePermission (g _ b)]
    cases f : update u w a ls z x with
    | none => simp [f,Option.any] at k
    | some r =>
      simp [f,Option.any] at k
      rw [walk,walk,←eq,f]
      exact ih k
end Dogma.Plural.Active.Mail
