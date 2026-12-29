import Dogma.LastWords
import Dogma.DebtorChoice



set_option autoImplicit false
namespace Dogma.Destination.Quota

structure Row where
  debt : Entry
  numerator : Nat
  deriving Repr, DecidableEq

structure Plan where
  reason : Cause
  denominator : Nat
  rows : List Row
  surplus : Nat
  deriving Repr, DecidableEq

def top (n : Nat) (es : List Entry) :=
  es.map fun e => Row.mk e (n*e.bond.units)

def total : List Row → Nat
  | [] => 0
  | h::t => h.numerator + total t

def plan (p : Payment) (s : Selection) : Option Plan :=
  match s with
  | .stop _ => none
  | .target c ys =>
    let d := principal ys
    if d=0 then none else some ⟨c,d,top (min p.units d) ys,p.units-d⟩

theorem volume (n es) : total (top n es)=n*principal es := by
  induction es with
  | nil => simp [total,top,principal]
  | cons x xs ih => simp [top,total,principal,Nat.mul_add,show total (xs.map (fun e =>
      Row.mk e (n*e.bond.units)))=n*principal xs from ih]

theorem plan_iff (p s z) :
    plan p s=some z ↔ ∃ ys, s=.target z.reason ys ∧
    0<z.denominator ∧ z.denominator=principal ys ∧
    z.rows=top (min p.units z.denominator) ys ∧ z.surplus=p.units-z.denominator := by
  cases s with
  | stop => simp [plan]
  | target c ys =>
    cases z
    by_cases h : principal ys=0
    · simp [plan,h]; omega
    · have pos : 0<principal ys := Nat.pos_of_ne_zero h
      simp only [plan,h,if_false,Option.some.injEq,Plan.mk.injEq,Selection.target.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl,rfl⟩
        exact ⟨ys,⟨rfl,rfl⟩,pos,rfl,rfl,rfl⟩
      · rintro ⟨u,⟨rfl,rfl⟩,_,rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,rfl,rfl⟩

theorem exactAmount {p s z} (h : plan p s=some z) :
    0<z.denominator ∧ total z.rows+z.surplus*z.denominator=p.units*z.denominator ∧
    ∀ r ∈ z.rows, r.numerator=min p.units z.denominator * r.debt.bond.units ∧
      r.numerator≤r.debt.bond.units*z.denominator := by
  obtain ⟨ys,_,a,b,c,d⟩ := (plan_iff ..).mp h
  rw [c,d,volume,← b,← Nat.add_mul,show min p.units z.denominator + (p.units-z.denominator)=p.units by omega]
  refine ⟨a,rfl,?_⟩
  intro r w
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp w
  refine ⟨rfl,?_⟩
  rw [Nat.mul_comm _ z.denominator]
  exact Nat.mul_le_mul_right _ (Nat.min_le_right ..)

theorem sameDebts {p s z} (h : plan p s=some z) :
    s=.target z.reason (z.rows.map Row.debt) := by
  obtain ⟨ys,k,_,_,u,_⟩ := (plan_iff ..).mp h
  simpa [u,top,List.map_map,Function.comp_def] using k

def scale (d : Nat) (xs : List Share) :=
  xs.map fun x => Row.mk x.entry (x.received*d)

theorem integer {n d es xs} (h : Proportional n d es xs) :
    scale d xs=top n es := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [scale,top,List.map_cons,h]
    exact congrArg (List.cons _) ih

theorem recorded {p s c xs k} (h : settle p s=.recorded c xs k) :
    ∃ z, plan p s=some z ∧ z.reason=c ∧ z.surplus=k ∧ scale z.denominator xs=z.rows := by
  obtain ⟨ys,rfl,⟨pos,_,part⟩,sum⟩ := (settle_iff ..).mp h
  have spentEq := Nat.eq_of_mul_eq_mul_right pos part.volume
  refine ⟨⟨c,principal ys,top (min p.units (principal ys)) ys,p.units-principal ys⟩,
    (plan_iff ..).mpr ⟨ys,rfl,pos,rfl,rfl,rfl⟩,rfl,?_,integer part⟩
  dsimp; omega

def selected (v r p es s d) := plan p (Last.choose v r p es s d)

theorem equalDates (r p es s d) (under : enoughToAsk p es=true)
    (common : ∃ u, u≤p.whenPaid.day ∧ ∀ z ∈ es, z.due=some u)
    (consistentInput : Histories s d) :
    selected .separate r p es s d=
      some ⟨.isolatedTie,principal es,top p.units es,0⟩ := by
  obtain ⟨_,pos,lt⟩ := (applies_iff ..).mp under
  have route := (Last.oneLine r p es s d .isolatedTie es under common).mpr
    ⟨consistentInput,rfl,rfl⟩
  simp [selected,route,plan,Nat.ne_of_gt (Nat.lt_trans pos lt),Nat.min_eq_left (Nat.le_of_lt lt),
    Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]

theorem tieAll (es : List Entry) (h : ∀ x ∈ es, ∀ y ∈ es, date x=date y) :
    earliest es=es := by
  have aux (xs : List Entry) (s : ∀ x ∈ xs, x ∈ es) :
      (xs.filter fun x => es.all fun y => decide (date x ≤ date y))=xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have best : (es.all fun y => decide (date a ≤ date y))=true := by
        simp only [List.all_eq_true,decide_eq_true_eq]
        exact fun y m => Nat.le_of_eq (h a (s _ (by simp)) y m)
      simp [List.filter,best,ih (fun _ u => s _ (List.mem_cons_of_mem _ u))]
  exact aux es (fun _ t => t)

theorem connected (p es b) (under : enoughToAsk p es=true)
    (same : ∀ x ∈ es, x.secured=b) (dates : ∀ x ∈ es, ∀ y ∈ es, date x=date y)
    (scaleOk : clock es≠.mixed) :
    selected .connected {} p es .absent usual=
    some ⟨tie (clock es),principal es,top p.units es,0⟩ := by
  obtain ⟨pool,pos,lt⟩ := (applies_iff ..).mp under
  have notOne := Nat.ne_of_gt pool.2.1
  have ne : es≠[] := by rintro rfl; simp [principal] at lt; omega
  have route : Last.choose .connected {} p es .absent usual=.target (tie (clock es)) es := by
    apply (needsNext {} p es b _ _ rfl rfl under same).mpr
    exact ⟨(tieAll _ dates).symm,fun c => False.elim (scaleOk c),ne,
      Or.inr ⟨notOne,fun n => False.elim (n rfl),fun _ => rfl,fun _ => Or.inl rfl,rfl⟩⟩
  simp [selected,route,plan,Nat.ne_of_gt (Nat.lt_trans pos lt),Nat.min_eq_left (Nat.le_of_lt lt),
    Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)]

end Dogma.Destination.Quota
