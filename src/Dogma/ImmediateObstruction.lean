import Dogma.ImmediateAmountReport



set_option autoImplicit false
namespace Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor.Choice
open Life Life.Ledger Mixed Revision Integrated Common

def allowed (x : View) (p : Path) :=
  (x.event.elected.isNone || x.event.elected==some p) &&
  match p with
  | .refund => x.event.permitted.refund
  | .repeatRegress => x.event.permitted.regress
  | _ => false

def Open (x : View) (p : Path) :=
  (∀ r, x.event.elected=some r → r=p) ∧
  ((p=.refund ∧ x.event.permitted.refund=true) ∨
    (p=.repeatRegress ∧ x.event.permitted.regress=true))

theorem allowed_iff (x p) : allowed x p=true ↔ Open x p := by
  cases h : x.event.elected <;> cases p <;> simp [allowed,Open,h]

def someWay (x : View) := allowed x .refund || allowed x .repeatRegress

def refused (t : Sheet) (p : Path) :=
  (t.details.filter fun x => !(allowed x p)).map fun x => x.event.source

def diagnose (t : Sheet) :=
  (t.details.all someWay, t.route.choices, refused t .refund, refused t .repeatRegress)

theorem refuses (t p j) : j ∈ refused t p ↔
    ∃ x ∈ t.details, x.event.source=j ∧ ¬Open x p := by
  simp only [refused,List.mem_map,List.mem_filter,Bool.not_eq_true',←allowed_iff]
  constructor
  · rintro ⟨x,⟨m,w⟩,rfl⟩; exact ⟨x,m,rfl,by simp [w]⟩
  · rintro ⟨x,m,rfl,w⟩; exact ⟨x,⟨m,Bool.eq_false_iff.mpr w⟩,rfl⟩

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {t : Sheet} {ts : List Sheet}

theorem common (g : report i s q=.ok (u,ts)) (p : t ∈ ts) (r : Path) :
    r ∈ t.route.choices ↔ ∀ x ∈ t.details, Open x r := by
  obtain ⟨b,k,h,rfl⟩ := (graph ..).mp ⟨_,g,p⟩
  change r ∈ Hearing.active s q b k ↔ ∀ x ∈ k.course.map (view s q b), Open x r
  rw [shared h]
  constructor
  · intro a x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact a y j
  · intro a y j;exact a _ (List.mem_map.mpr ⟨y,j,rfl⟩)

theorem missing (g : report i s q=.ok (u,ts)) (p : t ∈ ts) (r : Path) :
    r ∉ t.route.choices ↔ ∃ x ∈ t.details, ¬Open x r := by
  rw [common g p]
  constructor
  · suffices aux : ∀ xs : List View, ¬(∀ x ∈ xs, Open x r) → ∃ y ∈ xs, ¬Open y r from aux _
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      cases a : allowed x r with
      | false => exact ⟨x,by simp,fun f => Bool.false_ne_true (a.symm.trans ((allowed_iff ..).mpr f))⟩
      | true =>
        obtain ⟨y,m,k⟩ := ih (fun b => h (List.forall_mem_cons.mpr ⟨(allowed_iff ..).mp a,b⟩))
        exact ⟨y,List.mem_cons_of_mem _ m,k⟩
  · rintro ⟨x,m,f⟩ y;exact f (y x m)

theorem blocked (g : report i s q=.ok (u,ts)) (p : t ∈ ts) :
    t.route.choices=[] ↔
      ∃ x ∈ t.details, ∃ y ∈ t.details, ¬Open x .refund ∧ ¬Open y .repeatRegress := by
  constructor
  · intro z
    obtain ⟨x,m,hx⟩ := (missing g p .refund).mp (by simp [z])
    obtain ⟨y,n,hy⟩ := (missing g p .repeatRegress).mp (by simp [z])
    exact ⟨x,m,y,n,hx,hy⟩
  · rintro ⟨x,m,y,n,hx,hy⟩
    cases e : t.route.choices with
    | nil => rfl
    | cons r rs =>
      have h := (common g p r).mp (by simp [e])
      rcases (h x m).2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact False.elim (hx (h x m))
      · exact False.elim (hy (h y n))

theorem different (g : report i s q=.ok (u,ts)) (p : t ∈ ts)
    (none : t.route.choices=[]) (each : t.details.all someWay=true) :
    ∃ x ∈ t.details, ∃ y ∈ t.details, x≠y ∧
      Open x .repeatRegress ∧ ¬Open x .refund ∧ Open y .refund ∧ ¬Open y .repeatRegress := by
  obtain ⟨x,m,y,n,hx,hy⟩ := (blocked g p).mp none
  simp only [List.all_eq_true,someWay,Bool.or_eq_true,allowed_iff] at each
  have a := (each x m).resolve_left hx
  have b := (each y n).resolve_right hy
  exact ⟨x,m,y,n,fun e => hx (e.symm ▸ b),a,hx,b,hy⟩

end Dogma.Repeat.Immediate.SeriesLink.ReturnToDebtor.Choice
