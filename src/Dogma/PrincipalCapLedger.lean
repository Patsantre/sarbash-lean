import Dogma.PrincipalCap




set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap
open Promise (Within Basis prepare eligible within_iff)

def base (f : File) : Prop :=
  f.component ≠ .principal ∧ contract f.cover.guaranty.formation = true ∧
  f.cover.guaranty.route = .solidary ∧ f.special = .no ∧
  f.packet.debt.file.defaultAt = some f.packet.due ∧
  f.packet.debt.component = .principal ∧ f.cover.guaranty.id ≠ f.packet.debt.principal.key ∧
  0 < f.packet.debt.due ∧ 0 < f.additional ∧ Basis f.packet.debt ∧
  (Scope.main f = true ∨ Scope.more f = true)

instance (f : File) : Decidable (base f) := by unfold base; infer_instance

def Qualified (f : File) :=
  base f ∧ (Scope.main f = true → Within f.cover f.packet.debt f.packet.cut) ∧
    (Scope.more f = true → Within f.cover f.supplement.debt f.packet.cut)

def qualify (f : File) :=
  decide (base f) &&
  (!Scope.main f || eligible (prepare f.cover f.packet.debt f.packet.cut)) &&
  (!Scope.more f || eligible (prepare f.cover f.supplement.debt f.packet.cut))

theorem qualify_iff (f) : qualify f = true ↔ Qualified f := by
  have mask (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> simp
  simp only [qualify,Qualified,Bool.and_eq_true,mask,decide_eq_true_eq,within_iff,and_assoc]

theorem oldOpening (f) : Scope.Opening f ↔ Qualified f ∧ Scope.fund f = true := by
  rw [← Scope.ready_iff,← qualify_iff]
  simp only [Scope.ready,qualify,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq,base,and_assoc]

def terms (f : File) (r : Rules) :=
  f.cover.guaranty.totalPaymentLimit.all (fun n => decide (f.cover.spent ≤ n)) &&
  validSplit f r.split

def Agreed (f : File) (r : Rules) : Prop :=
  (∀ n, f.cover.guaranty.totalPaymentLimit = some n → f.cover.spent ≤ n) ∧
  (∀ q, r.split = .fixed q →
    (q.capital,q.interest) ∈ plan (budget f) (Scope.keep f f.due).capital
      (Scope.keep f f.due).interest)

theorem terms_iff (f r) : terms f r = true ↔ Agreed f r := by
  have a : f.cover.guaranty.totalPaymentLimit.all (fun n => decide (f.cover.spent ≤ n)) = true ↔
      ∀ n, f.cover.guaranty.totalPaymentLimit = some n → f.cover.spent ≤ n := by
    cases h : f.cover.guaranty.totalPaymentLimit <;> simp [h,Option.all]
  rw [terms,Bool.and_eq_true,Agreed,a]
  cases r.split <;> simp [validSplit,under,Parts.total,plan_iff,and_assoc]


def audit (f : File) (r : Rules) (t : Moment) (xs : List Named) :=
  let es := lines xs
  qualify f && terms f r && f.packet.cut.through t && f.cover.guaranty.activeOn t.day &&
    Trace.ordered es && Trace.ordered (receipts es) && es.all (checkRow f.columns) &&
    (xs.all fun e => e.second == f.component) && es.all fun e => Scope.permitted f e.what

structure Admitted (f : File) (r : Rules) (t : Moment) (xs : List Named) : Prop where
  valid : Qualified f
  agreement : Agreed f r
  cut : f.packet.cut.through t = true
  live : f.cover.guaranty.activeOn t.day = true
  order : Trace.Admissible (lines xs)
  refs : Trace.Admissible (receipts (lines xs))
  rows : ∀ e ∈ lines xs, Documented f.columns e
  label : ∀ e ∈ xs, e.second = f.component
  scope : ∀ e ∈ lines xs, Scope.Supported f (Scope.againstP e.what)

theorem audit_iff (f r t xs) : audit f r t xs = true ↔ Admitted f r t xs := by
  have row (e) : checkRow f.columns e = true ↔ Documented f.columns e := by
    simp [checkRow,Documented,directed_iff,and_assoc]
  simp only [audit,Bool.and_eq_true,qualify_iff,terms_iff,Trace.ordered_iff,List.all_eq_true,
    row,Scope.permitted_iff,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,g,h,i,j⟩ => ⟨a,b,c,d,e,g,h,i,j⟩,
         fun ⟨a,b,c,d,e,g,h,i,j⟩ => ⟨a,b,c,d,e,g,h,i,j⟩⟩


def gate (v : Window) (r : Rules) : Doc → Bool
  | .ask s _ x => v.ask s x
  | .both _ x _ y => v.joint x y
  | .pay s _ _ x => v.fits s x && respects (v.bySide s) x (r.order s)

def Permitted (v : Window) (r : Rules) : Doc → Prop
  | .ask s _ x => Right v s x
  | .both _ x _ y => Right v .debtor x ∧ Right v .surety y
  | .pay s _ _ x =>
      under x (v.bySide s) ∧ (s = .surety → x.total ≤ v.limitLeft) ∧
      InOrder (v.bySide s) x (r.order s)

theorem gate_iff (v r d) : gate v r d = true ↔ Permitted v r d := by
  cases d with
  | ask => exact ask_iff ..
  | both => exact joint_iff ..
  | pay s k m x =>
    have a : v.fits s x = true ↔ under x (v.bySide s) ∧ (s = .surety → x.total ≤ v.limitLeft) := by
      cases s <;> simp [fitsD,fitsP,Window.bySide]
    rw [gate,Permitted,Bool.and_eq_true,a,and_assoc]
    exact and_congr_right fun h => and_congr_right fun _ => respects_iff h _

def step (f : File) (r : Rules) (z : State) (d : Doc) :=
  if gate (view f r z) r d then move z d else none

def play (f : File) (r : Rules) (z : State) : List Row → Option State
  | [] => some z
  | e::es => (step f r z e.what).bind fun w => play f r w es

inductive Course (f : File) (r : Rules) : State → List Row → State → Prop
  | nil (z) : Course f r z [] z
  | cons {z e w es u} (ok : Permitted (view f r z) r (Item.what e))
      (act : Transition z e.what w) (tail : Course f r w es u) : Course f r z (e::es) u

theorem step_iff {z} (c : Covered z) (f r d w) : step f r z d = some w ↔
    Permitted (view f r z) r d ∧ Transition z d w := by
  cases b : gate (view f r z) r d <;> simp [step,b,←gate_iff,move_iff c]

theorem play_iff {z} (c : Covered z) (f r es w) :
    play f r z es = some w ↔ Course f r z es w := by
  induction es generalizing z with
  | nil =>
    rw [play,Option.some.injEq]
    exact ⟨by rintro rfl; exact .nil _, fun h => by cases h; rfl⟩
  | cons e es ih =>
    rw [play,Option.bind_eq_some]
    constructor
    · rintro ⟨u,h,g⟩
      obtain ⟨ok,a⟩ := (step_iff c ..).mp h
      exact .cons ok a ((ih (maintained c a)).mp g)
    intro h
    cases h with
    | cons ok a b => exact ⟨_,(step_iff c ..).mpr ⟨ok,a⟩,(ih (maintained c a)).mpr b⟩

theorem Course.path {f r z es w} (h : Course f r z es w) : Path z es w := by
  induction h with
  | nil => exact .empty _
  | cons _ a _ ih => exact .next a ih

def evaluate (f : File) (r : Rules) (t : Moment) (es : List Named) : Option State :=
  let xs := seen t es
  if audit f r t xs then play f r (beginAt f.columns) (lines xs) else none

def Allowed (f : File) (r : Rules) (t : Moment) (es : List Named) (z : State) :=
  Admitted f r t (seen t es) ∧ Course f r (beginAt f.columns) (lines (seen t es)) z

theorem initial (f : File) : Covered (beginAt f.columns) := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem evaluate_iff (f r t es z) : evaluate f r t es = some z ↔ Allowed f r t es z := by
  cases b : audit f r t (seen t es) <;>
    simp [evaluate,Allowed,←audit_iff,b,play_iff (initial f)]

theorem accounts {f r t es z} (h : evaluate f r t es = some z) :
    Statement f.due.capital z.capital Parts.capital (lines (seen t es)) ∧
    Statement f.due.interest z.interest Parts.interest (lines (seen t es)) := by
  obtain ⟨a,b⟩ := limits (initial f) ((evaluate_iff ..).mp h).2.path
  exact ⟨statement a,statement b⟩



theorem previous {f r t es z} (h : evaluate f r t es = some z) :
    Scope.evaluate f t es = some z ↔ Scope.fund f = true := by
  obtain ⟨a,c⟩ := (evaluate_iff ..).mp h
  rw [Scope.evaluate_iff]
  exact ⟨fun k => ((oldOpening f).mp k.1.opening).2,fun b =>
    ⟨⟨(oldOpening f).mpr ⟨a.valid,b⟩,a.cut,a.order,a.refs,a.rows,a.label,a.scope⟩,c.path⟩⟩

theorem oldBlocked {f : File} (n) (cap : f.cover.guaranty.totalPaymentLimit = some n)
    (short : n < f.cover.spent + (Scope.keep f f.due).total) (t es s x) :
    Scope.evaluate f t es = none ∧ Scope.ask f t es s x = none := by
  have a : Scope.evaluate f t es = none := by
    cases u : Scope.evaluate f t es with
    | none => rfl
    | some z => exact False.elim (Nat.not_le.mpr short
        (((Scope.evaluate_iff ..).mp u).1.opening.funds n cap))
  exact ⟨a,by rw [Scope.ask,a]; rfl⟩

theorem oldColumnsBlocked {f : Case} (n) (cap : f.cover.guaranty.totalPaymentLimit = some n)
    (short : n < f.cover.spent + f.due.total) (t es) :
    JointPrincipal.evaluate f t es = none := by
  cases u : JointPrincipal.evaluate f t es with
  | none => rfl
  | some z => exact False.elim (Nat.not_le.mpr short
      (((JointPrincipal.evaluate_iff ..).mp u).1.opening.funds n cap))

theorem noDebit {z d w} (c : Covered z)
    (a : Transition z d w) (u : ∀ s i m x, d ≠ Doc.pay s i m x) : w = z := by
  have b := (move_iff c ..).mpr a
  cases d with
  | ask => exact ((single c ..).mp b).2
  | both => exact ((together c ..).mp b).2.2
  | pay => exact False.elim (u _ _ _ _ rfl)

theorem paidColumn {z w s n} (a : One z (.cash s n) w) (h : n ≤ z.debt.face) :
    w.debt.face + n = z.debt.face ∧
    w.debt.free + (if s = .surety then n else 0) = z.debt.free ∧
    w.excessP = z.excessP ∧ w.excessD = z.excessD := by
  cases s <;> simp [One] at a ⊢ <;> obtain ⟨i,j,g⟩ := a <;> omega

theorem posted {f r z s i m x w}
    (k : Permitted (view f r z) r (.pay s i m x)) (a : Transition z (.pay s i m x) w) :
    (left w).capital + x.capital = (left z).capital ∧
    (left w).interest + x.interest = (left z).interest ∧
    w.capital.debt.free + (if s = .surety then x.capital else 0) = z.capital.debt.free ∧
    w.interest.debt.free + (if s = .surety then x.interest else 0) = z.interest.debt.free ∧
    ∀ j, extra w j = extra z j := by
  have h : under x (left z) := by
    have b := k.1
    cases s
    · exact b
    have g := bounds f r z
    exact ⟨Nat.le_trans b.1 g.1,Nat.le_trans b.2 g.2⟩
  obtain ⟨b,c⟩ := a
  simp only [project] at b c
  obtain ⟨d,e,l,j⟩ := paidColumn b h.1
  obtain ⟨g,v,p,q⟩ := paidColumn c h.2
  refine ⟨d,g,e,v,?_⟩
  intro side
  cases side <;> simp [extra,excess,l,j,p,q]

def Sound (f : File) (z : State) :=
  Covered z ∧ (∀ s, (extra z s).total = 0) ∧ (credited f.columns z .surety).total ≤ budget f

theorem soundStep {f r z d w} (good : Sound f z) (k : Permitted (view f r z) r d)
    (a : Transition z d w) : Sound f w := by
  cases d with
  | ask => exact (noDebit good.1 a (by intros; simp)).symm ▸ good
  | both => exact (noDebit good.1 a (by intros; simp)).symm ▸ good
  | pay s i m x =>
    obtain ⟨_,_,u,v,e⟩ := posted k a
    refine ⟨maintained good.1 a,fun j => by rw [e,good.2.1],?_⟩
    have cap := good.2.2
    have b : s = .surety → x.total ≤ budget f - (credited f.columns z .surety).total := k.2.1
    cases s <;> simp [credited,Parts.total,applied] at u v b cap ⊢ <;> omega

theorem Course.sound {f r z es w} (h : Course f r z es w) (g : Sound f z) : Sound f w := by
  induction h with
  | nil => exact g
  | cons k a _ ih => exact ih (soundStep g k a)

theorem sound {f r t es z} (h : evaluate f r t es = some z) : Sound f z := by
  refine ((evaluate_iff ..).mp h).2.sound ⟨initial f,?_,?_⟩
  · intro s; cases s <;> rfl
  simp [credited,applied,Parts.total,beginAt,startAt]


theorem byTitle {f r t es z} (h : evaluate f r t es = some z) (s) :
    (credited f.columns z s).total = money s (lines (seen t es)) := by
  have a := (accounts h).1.ledger s
  have b := (accounts h).2.ledger s
  have e := (sound h).2.1 s
  rw [breakdown ((evaluate_iff ..).mp h).1.rows,←a,←b]
  simp only [credited,extra,Parts.total,File.due] at *
  omega

theorem ceiling {f r t es z} (h : evaluate f r t es = some z) :
    let rows := lines (seen t es)
    money .debtor rows + money .surety rows + (left z).total = f.due.total ∧
    ∀ n, f.cover.guaranty.totalPaymentLimit = some n →
      f.cover.spent + money .surety rows + (view f r z).secured ≤ n := by
  dsimp only
  rw [←byTitle h,←byTitle h]
  constructor
  · have a := (accounts h).1.shared
    have b := (accounts h).2.shared
    simp only [Parts.total,credited,left,File.due] at *
    omega
  intro n eq
  have a := (sound h).2.2
  have b := ((evaluate_iff ..).mp h).1.agreement.1 n eq
  simp only [view,Window.secured,budget,eq,Option.map,Option.getD] at a ⊢
  omega



theorem paidOn {f r t es z} (h : evaluate f r t es = some z) {e}
    (u : e ∈ lines (seen t es)) {s i m x} (p : e.what = .pay s i m x) :
    m.forKey = (title f.columns s).key ∧ m.giver = (title f.columns s).debtor ∧
    m.recipient = (title f.columns s).creditor ∧ m.object = (title f.columns s).object ∧
    0 < m.units ∧ m.units = x.total ∧
    (∀ e' ∈ lines (seen t es), ∀ s' m' x', e'.what = .pay s' i m' x' → e = e') := by
  have d := ((evaluate_iff ..).mp h).1
  have a := (d.rows _ u).2.2.2.2
  simp only [Directed,p,←direct_iff,Bond.direct,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,and_assoc] at a
  refine ⟨a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,
    a.2.2.2.2.2.2.2,?_⟩
  intro e' u' s' m' x' p'
  exact congrArg Item.what
    (Trace.unique_id d.refs (receipt_mem u p) (receipt_mem u' p') rfl)

theorem append (f r z es ys) :
    play f r z (es ++ ys) = (play f r z es).bind fun w => play f r w ys := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih => simp [play,ih,Option.bind_assoc]



theorem extend {f r t es z} (h : evaluate f r t es = some z) (ys w) :
    evaluate f r t (es ++ ys) = some w ↔
      Admitted f r t (seen t (es ++ ys)) ∧ play f r z (lines (seen t ys)) = some w := by
  have start := (play_iff (initial f) ..).mpr ((evaluate_iff ..).mp h).2
  have eq : lines (seen t (es ++ ys)) = lines (seen t es) ++ lines (seen t ys) := by
    clear h start
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases b : e.row.time.through t <;> simp [lines,seen,b] at ih ⊢ <;> exact ih
  rw [evaluate_iff,Allowed,←play_iff (initial f),eq,append,start]
  rfl

theorem payable {r : Rules} (f z s i m x) (k : r.order s = .documented) :
    (∃ w, step f r z (.pay s i m x) = some w) ↔ (view f r z).fits s x = true := by
  simp only [step,gate,k,respects,Bool.and_true]
  cases b : (view f r z).fits s x
  · simp
  simp only [if_true,iff_true]
  cases s <;> exact ⟨_,rfl⟩



theorem afterD {f r z i m x w} (c : Covered z)
    (h : step f r z (.pay .debtor i m x) = some w) (y) :
    (view f r w).fits .surety y = true ↔ (view f r z).collect x y = true := by
  obtain ⟨k,a⟩ := (step_iff c ..).mp h
  obtain ⟨d,e,j,l,_⟩ := posted k a
  simp at j l
  have eq : credited f.columns w .surety = credited f.columns z .surety := by
    simp [credited,applied,j,l]
  rw [fitsP,collect_iff]
  have column (z w x y : Nat) (b : Bool) (h : w + x = z) :
      (y ≤ if b then w else 0) ↔ x + y ≤ z ∧ (y ≤ if b then z else 0) := by
    cases b <;> simp <;> omega
  cases b : r.split <;>
    simp only [view,eq,b,portion,Scope.keep,under,Nat.le_min,
      column _ _ _ y.capital (Scope.main f) d,column _ _ _ y.interest (Scope.more f) e,
      and_comm,and_left_comm,and_assoc]





theorem cashOrders (f : File) {r : Rules} {z} (c : Covered z)
    (kd : r.debtor = .documented) (kp : r.surety = .documented)
    {d p : Row} {i m x j n y} (a : d.what = .pay .debtor i m x)
    (b : p.what = .pay .surety j n y) :
    ((∃ w, play f r z [d,p] = some w) ↔ (view f r z).collect x y = true) ∧
    ((∃ w, play f r z [p,d] = some w) ↔ (view f r z).collect x y = true) := by
  have hd (u) := payable (r := r) f u .debtor i m x kd
  have hp (u) := payable (r := r) f u .surety j n y kp
  simp only [play,a,b,Option.bind_eq_some,Option.some.injEq]
  constructor
  · constructor
    · rintro ⟨w,u,h,v,l,_⟩
      exact (afterD c h y).mp ((hp u).mp ⟨v,l⟩)
    intro k
    have s := (collect_iff ..).mp k
    have fits : under x (view f r z).due := by unfold under; omega
    obtain ⟨u,h⟩ := (hd z).mpr ((fitsD ..).mpr fits)
    obtain ⟨v,l⟩ := (hp u).mpr ((afterD c h y).mpr k)
    exact ⟨v,u,h,v,l,rfl⟩
  constructor
  · rintro ⟨w,u,h,v,l,_⟩
    have ok := (fitsP ..).mp ((hp z).mp ⟨u,h⟩)
    have rest := (fitsD ..).mp ((hd u).mp ⟨v,l⟩)
    obtain ⟨k,g⟩ := (step_iff c ..).mp h
    obtain ⟨g₁,g₂,_⟩ := posted k g
    apply (collect_iff ..).mpr
    refine ⟨?_,?_,ok⟩ <;> simp only [under,view] at rest ⊢ <;> omega
  intro k
  obtain ⟨d₁,d₂,s⟩ := (collect_iff ..).mp k
  obtain ⟨u,h⟩ := (hp z).mpr ((fitsP ..).mpr s)
  obtain ⟨ok,g⟩ := (step_iff c ..).mp h
  obtain ⟨g₁,g₂,_⟩ := posted ok g
  have rest : under x (view f r u).due := by
    simp only [view,under] at d₁ d₂ ⊢
    omega
  obtain ⟨v,l⟩ := (hd u).mpr ((fitsD ..).mpr rest)
  exact ⟨v,u,h,v,l,rfl⟩

end Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap
