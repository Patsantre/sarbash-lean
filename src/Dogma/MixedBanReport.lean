import Dogma.AbstainChoiceEffect




set_option autoImplicit false
namespace Dogma.Alternative.MixedBan
open Abstain

variable (h : History) (t : Moment) (r : Parts.Rules) (xs : List Event)

def Survey : Prop :=
  ∀ i ∈ r.a.acts, i.mode = .abstain →
    Covered h.spans (.conduct r.a.d i.object) h.start h.stop

def surveyed := r.a.acts.all fun i =>
  i.mode != .abstain || watched r.a h h.stop i

theorem surveyed_iff : surveyed h r = true ↔ Survey h r := by
  have test (i : Act) : (i.mode != .abstain || watched r.a h h.stop i) = true ↔
      (i.mode = .abstain → Watched r.a h h.stop i) := by
    cases i.mode <;> simp [watched_iff]
  simp only [surveyed,List.all_eq_true,test,Survey]
  exact ⟨fun f i m a u l v => f i m a u l v v, fun f i m a u l v _ => f i m a u l v⟩



def remaining := (survivors r.a h h.stop).filter fun i => i.mode == .abstain

def report : Option (List Act) :=
  if baseOK h t r xs && h.stop.through t && surveyed h r
  then some (remaining h r) else none

theorem report_iff (ys) : report h t r xs = some ys ↔
    Base h t r xs ∧ h.stop.through t = true ∧ Survey h r ∧ remaining h r = ys := by
  simp [report,base_iff,surveyed_iff,and_assoc]

theorem missing_iff : report h t r xs = none ↔
    ¬ (Base h t r xs ∧ h.stop.through t = true ∧ Survey h r) := by
  simp [report,base_iff,surveyed_iff,and_assoc]

theorem remaining_iff (i) : i ∈ remaining h r ↔
    i ∈ r.a.acts ∧ i.mode = .abstain ∧ ¬ Hit r.a h h.stop i := by
  simp only [remaining,List.mem_filter,survives,beq_iff_eq]
  exact ⟨fun ⟨⟨m,n⟩,a⟩ => ⟨m,a,n⟩,fun ⟨m,a,n⟩ => ⟨⟨m,n⟩,a⟩⟩

theorem kept_in_report {ys} (ok : report h t r xs = some ys) (i) :
    i ∈ ys ↔ i ∈ r.a.acts ∧ i.mode = .abstain ∧ Kept r.a h t i := by
  obtain ⟨_,e,w,rfl⟩ := (report_iff ..).mp ok
  rw [remaining_iff]
  exact ⟨fun ⟨m,a,n⟩ => ⟨m,a,e,w i m a,n⟩,fun ⟨m,a,_,_,n⟩ => ⟨m,a,n⟩⟩

private theorem distinctFilter (f : Act → Bool) {ys : List Act} (d : Many.Distinct ys) :
    Many.Distinct (ys.filter f) := by
  induction d with
  | nil => exact .nil
  | @cons i is n _ ih =>
    cases e : f i <;> simp [e]
    · exact ih
    · exact .cons (fun m => n (List.mem_filter.mp m).1) ih



def Sole (i : Act) : Prop :=
  i ∈ r.a.acts ∧ i.mode = .abstain ∧ ¬ Hit r.a h h.stop i ∧
  ∀ j ∈ r.a.acts, j.mode = .abstain → j ≠ i → Hit r.a h h.stop j

theorem sole_iff (i) : report h t r xs = some [i] ↔
    Base h t r xs ∧ h.stop.through t = true ∧ Survey h r ∧ Sole h r i := by
  rw [report_iff]
  refine and_congr_right fun b => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro e
    obtain ⟨m,a,n⟩ := (remaining_iff h r i).mp (by rw [e]; simp)
    refine ⟨m,a,n,?_⟩
    intro j k v d
    rw [← hit_iff]
    apply Decidable.byContradiction
    intro no
    have q := (remaining_iff h r j).mpr ⟨k,v,fun p => no ((hit_iff ..).mpr p)⟩
    simp [e,d] at q
  · rintro ⟨m,a,n,rest⟩
    have mem := (remaining_iff h r i).mpr ⟨m,a,n⟩
    have only (j) (k : j ∈ remaining h r) : j = i := by
      obtain ⟨u,v,w⟩ := (remaining_iff ..).mp k
      exact Decidable.byContradiction fun d => w (rest j u v d)
    have dis : Many.Distinct (remaining h r) :=
      distinctFilter _ (distinctFilter _ b.1.2.2.1.2.2.2.1)
    cases e : remaining h r with
    | nil => rw [e] at mem; cases mem
    | cons j js =>
      have one := only j (by rw [e]; simp)
      rw [e] at dis
      cases dis with
      | cons fresh _ =>
        cases js with
        | nil => rw [one]
        | cons k ks =>
          have two := only k (by rw [e]; simp)
          exact (fresh (List.mem_cons.mpr (.inl (one.trans two.symm)))).elim



theorem oldProfile (i) :
    profile h t r xs = some (.oneKept i) ↔ Bans r.a ∧ report h t r xs = some [i] := by
  rw [profile_iff,sole_iff]
  constructor
  · rintro ⟨b,a,e,w,m,n,d⟩
    exact ⟨a,b,e,fun j k _ => w j k,m,a i m,n,fun j k _ => d j k⟩
  · rintro ⟨a,b,e,w,m,_,n,d⟩
    exact ⟨b,a,e,fun j k => w j k (a j k),m,n,fun j k => d j k (a j k)⟩




def receipt (x : Event) : Bool :=
  match x.what.way with
  | .conduct d =>
    r.a.fromTime.through x.time && x.what.debt == r.a.debt && x.what.actor == r.a.d &&
    decide (x.what.act ∈ r.a.acts) && r.accepted x.uid &&
    (owes r.a x.what.act).direct (delivery x d)
  | _ => false

def Receipt (x : Event) : Prop :=
  r.a.fromTime.through x.time = true ∧ x.what.debt = r.a.debt ∧ x.what.actor = r.a.d ∧
  x.what.act ∈ r.a.acts ∧ r.accepted x.uid = true ∧
  ∃ d, x.what.way = .conduct d ∧ Qualifies (owes r.a x.what.act) (delivery x d)

theorem receipt_iff (x) : receipt r x = true ↔ Receipt r x := by
  cases e : x.what.way <;> simp [receipt,Receipt,e,direct_iff,and_assoc]

def Clear : Prop := ∀ x ∈ Parts.line r t xs, ¬ Receipt r x

def clear := !(Parts.line r t xs).any (receipt r)

theorem clear_iff : clear t r xs = true ↔ Clear t r xs := by
  simp only [clear,Clear,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,receipt_iff,not_exists,not_and]



theorem emptyBook (no : Clear t r xs) (i) (m : i ∈ r.a.acts) (w : Parts.Window) :
    Parts.book r i w 0 (Parts.line r t xs) = [] := by
  have reg := Parts.registered r i w 0 (Parts.line r t xs)
  cases eq : Parts.book r i w 0 (Parts.line r t xs) with
  | nil => rfl
  | cons p ps =>
    rw [eq] at reg
    obtain ⟨x,j,k,g⟩ := Parts.origin r i w reg (List.mem_cons_self ..)
    have q := (Parts.posted_facts _ _ _ g).2.2.2.1
    obtain ⟨l,_,_,debt,who,rfl,got,_,d,way,rfl⟩ := g
    exact (no x j ⟨l,debt,who,m,got,d,way,q⟩).elim

end Dogma.Alternative.MixedBan
