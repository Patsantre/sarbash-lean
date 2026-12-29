import Dogma.ConformJoint



set_option autoImplicit false

namespace Dogma.SingleConform
open Standard Standard.Conform

theorem reproduce :
    let q := Tests.whenDue
    let a := Quality.truck 5 true
    grade .jointly q [a] a = .unknown ∧
    assess .jointly [q] [a] a = .unknown ∧
    Conform.Joint.strong .jointly [q] [a] a = .unknown ∧
    grade .jointly q [] a = .unknown ∧
    assess .jointly [q] [] a = .unknown ∧
    Conform.Joint.strong .jointly [q] [] a = .unknown := by
  repeat' first | apply And.intro | rfl

variable {α : Type}

def Met (v : Fallback) (q : Question α) (a : α) :=
  ∃ t r, reach q = .consider (.reached t (.resolved r)) ∧ Fits v (q.interpret t r) a

def Miss (v : Fallback) (q : Question α) (a : α) :=
  ∃ t r, reach q = .consider (.reached t (.resolved r)) ∧
    q.interpret t r ≠ [] ∧ ¬ Fits v (q.interpret t r) a

def Meets (v : Fallback) (qs : List (Question α)) (a : α) :=
  (∃ q, q ∈ qs) ∧ ∀ q ∈ qs, Met v q a


def misses (v : Fallback) (q : Question α) (a : α) : Bool :=
  match reach q with
  | .consider (.reached t (.resolved r)) =>
      let ds := q.interpret t r
      !ds.isEmpty && !accepts v ds a
  | _ => false

theorem misses_iff (v) (q : Question α) (a) : misses v q a = true ↔ Miss v q a := by
  have ne (ds : List (Conform.Demand α)) : ds.isEmpty = false ↔ ds ≠ [] := by
    cases ds <;> simp [List.isEmpty]
  cases h : reach q with
  | consider ans =>
    cases ans with
    | exhausted => simp [misses,Miss,h]
    | reached t f =>
      cases f <;> simp [misses,Miss,h,ne,← Conform.exact,and_assoc]
  | _ => simp [misses,Miss,h]



def judge (v : Fallback) (qs : List (Question α)) (a : α) : Evidence :=
  if qs.any (fun q => misses v q a) then .no else assess v qs [] a

theorem no_iff (v) (qs : List (Question α)) (a) :
    judge v qs a = .no ↔ ∃ q ∈ qs, Miss v q a := by
  have empty : assess v qs [] a ≠ .no := by
    intro bad
    obtain ⟨q,_,g⟩ := (breach ..).mp bad
    obtain ⟨_,_,_,_,b,m,_⟩ := (deviation ..).mp g
    exact List.not_mem_nil b m
  simp [judge,empty,List.any_eq_true,misses_iff]

theorem exclusive (v) (q : Question α) (a) : Miss v q a → ¬ Met v q a := by
  rintro ⟨t,r,h,_,n⟩ ⟨u,s,k,p⟩
  cases h.symm.trans k
  exact n p

theorem yes_iff (v) (qs : List (Question α)) (a) :
    judge v qs a = .yes ↔ Meets v qs a := by
  unfold judge
  split
  · next h =>
    obtain ⟨q,m,k⟩ := List.any_eq_true.mp h
    exact iff_of_false (by decide) (fun ok => exclusive v q a ((misses_iff ..).mp k) (ok.2 q m))
  · simp only [complete,proper,Meets,Met]

theorem old_yes (v) (qs : List (Question α)) (acts a) :
    assess v qs acts a = .yes ↔ judge v qs a = .yes := by
  simp only [yes_iff,complete,proper,Meets,Met]

theorem has_content (v) (ds : List (Conform.Demand α)) (a) (h : Fits v ds a) :
    ds ≠ [] := by
  rintro rfl
  cases v <;> simp [Fits,AnyMain,ForKind] at h


theorem old_grade (v) (q : Question α) (acts a) :
    grade v q acts a = .no ↔ Miss v q a ∧ ∃ b ∈ acts, Met v q b := by
  rw [deviation]
  constructor
  · rintro ⟨t,r,h,n,b,m,p⟩
    exact ⟨⟨t,r,h,has_content _ _ _ p,n⟩,b,m,t,r,h,p⟩
  · rintro ⟨⟨t,r,h,_,n⟩,b,m,u,s,k,p⟩
    cases h.symm.trans k
    exact ⟨t,r,h,n,b,m,p⟩

theorem old_assess (v) (qs : List (Question α)) (acts a) :
    assess v qs acts a = .no ↔ ∃ q ∈ qs, Miss v q a ∧ ∃ b ∈ acts, Met v q b := by
  simp only [breach,old_grade]


theorem old_strong (v) (qs : List (Question α)) (acts a) :
    Conform.Joint.strong v qs acts a = .no ↔
      judge v qs a = .no ∧ ∃ b ∈ acts, Meets v qs b := by
  simp only [Conform.Joint.rejects,no_iff,old_grade,proper,Meets,Met]
  constructor
  · rintro ⟨⟨q,m,h,_⟩,b,k,g⟩
    exact ⟨⟨q,m,h⟩,b,k,⟨q,m⟩,g⟩
  · rintro ⟨⟨q,m,h⟩,b,k,_,g⟩
    exact ⟨⟨q,m,h,b,k,g q m⟩,b,k,g⟩

def search (v : Fallback) (qs : List (Question α)) (acts : List α) : Evidence :=
  if (Conform.Joint.whole v qs acts).isEmpty then .unknown else .yes

theorem found_iff (v) (qs : List (Question α)) (acts) :
    search v qs acts = .yes ↔ ∃ b ∈ acts, Meets v qs b := by
  have test (bs : List α) :
      (if bs.isEmpty then Evidence.unknown else .yes) = .yes ↔ ∃ b, b ∈ bs := by
    rw [← nonempty]
    cases bs.isEmpty <;> decide
  simp only [search,test,Conform.Joint.alternative,Meets,Met]

theorem open_iff (v) (qs : List (Question α)) (acts) :
    search v qs acts = .unknown ↔ ¬ ∃ b ∈ acts, Meets v qs b := by
  rw [← found_iff]
  unfold search
  split <;> decide

theorem obtainable (v) (qs : List (Question α)) (a) :
    (∃ acts, Conform.Joint.strong v qs acts a = .no) ↔
      judge v qs a = .no ∧ ∃ b, Meets v qs b := by
  simp only [old_strong]
  constructor
  · rintro ⟨_,h,b,_,p⟩
    exact ⟨h,b,p⟩
  · rintro ⟨h,b,p⟩
    exact ⟨[b],h,b,List.mem_cons_self ..,p⟩



theorem singleton (v) (qs : List (Question α)) (a) :
    assess v qs [a] a ≠ .no ∧ Conform.Joint.strong v qs [a] a ≠ .no := by
  have nope : assess v qs [a] a ≠ .no := by
    intro h
    obtain ⟨q,_,k,b,m,p⟩ := (old_assess ..).mp h
    have eq : b = a := by simpa using m
    exact exclusive v q a k (eq ▸ p)
  exact ⟨nope,fun h => nope ((breach ..).mpr ((Conform.Joint.rejects ..).mp h).1)⟩



theorem determinate (v) (qs : List (Question α)) (a)
    (present : ∃ q, q ∈ qs)
    (known : ∀ q ∈ qs, ∃ t r, reach q = .consider (.reached t (.resolved r)) ∧
      q.interpret t r ≠ []) : judge v qs a = .no ↔ ¬ Meets v qs a := by
  constructor
  · intro h ok
    obtain ⟨q,m,k⟩ := (no_iff ..).mp h
    exact exclusive v q a k (ok.2 q m)
  · intro h
    by_cases bad : judge v qs a = .no
    · exact bad
    apply False.elim
    apply h
    refine ⟨present,?_⟩
    intro q m
    obtain ⟨t,r,k,ne⟩ := known q m
    refine ⟨t,r,k,?_⟩
    rw [← Conform.exact]
    cases p : accepts v (q.interpret t r) a with
    | true => rfl
    | false =>
      exact (bad ((no_iff ..).mpr ⟨q,m,t,r,k,ne,fun fit =>
        Bool.noConfusion (p.symm.trans ((Conform.exact ..).mpr fit))⟩)).elim

theorem with_sample (v) (qs : List (Question α)) (acts a)
    (h : search v qs acts = .yes) :
    assess v qs acts a = judge v qs a ∧ Conform.Joint.strong v qs acts a = judge v qs a := by
  have witness := (found_iff ..).mp h
  obtain ⟨b,_,present,each⟩ := witness
  have known (q) (m : q ∈ qs) :
      ∃ t r, reach q = .consider (.reached t (.resolved r)) ∧ q.interpret t r ≠ [] := by
    obtain ⟨t,r,k,f⟩ := each q m
    exact ⟨t,r,k,has_content _ _ _ f⟩
  by_cases ok : judge v qs a = .yes
  · have g := (old_yes v qs acts a).mpr ok
    exact ⟨g.trans ok.symm,((Conform.Joint.positive ..).mpr g).trans ok.symm⟩
  · have n := (determinate v qs a present known).mpr (fun m => ok ((yes_iff ..).mpr m))
    have k := (old_strong v qs acts a).mpr ⟨n,(found_iff ..).mp h⟩
    exact ⟨((breach ..).mpr ((Conform.Joint.rejects ..).mp k).1).trans n.symm,k.trans n.symm⟩



def KindFails (ds : List (Conform.Demand α)) (s : Source) (a : α) :=
  (∃ d ∈ ds, d.source = s) → ∃ d ∈ ds, d.source = s ∧ d.fits a = false

def Failure (v : Fallback) (ds : List (Conform.Demand α)) (a : α) :=
  ds ≠ [] ∧
  ((∃ d ∈ ds, d.source.primary = true ∧ d.fits a = false) ∨
    (¬ AnyMain ds ∧ match v with
      | .jointly => ∃ d ∈ ds, d.fits a = false
      | .bySource => KindFails ds .custom a ∧ KindFails ds .ordinary a
      | .anyRule => ∀ d ∈ ds, d.fits a = false))

theorem failure_iff (v) (ds : List (Conform.Demand α)) (a) :
    Failure v ds a ↔ ds ≠ [] ∧ ¬ Fits v ds a := by
  unfold Failure
  apply and_congr_right
  intro ne
  by_cases h : AnyMain ds
  · simp [Fits,h,Classical.not_forall]
  · have none : ¬∃ d ∈ ds, d.source.primary = true ∧ d.fits a = false := by
      rintro ⟨d,m,k,_⟩
      exact h ⟨d,m,k⟩
    cases v <;> simp [Fits,h,ne,none,All,ForKind,KindFails,Classical.not_forall]

theorem rule_iff (v) (qs : List (Question α)) (a) :
    judge v qs a = .no ↔ ∃ q ∈ qs, ∃ t r,
      reach q = .consider (.reached t (.resolved r)) ∧ Failure v (q.interpret t r) a := by
  simp only [no_iff,Miss,failure_iff]

end Dogma.SingleConform
