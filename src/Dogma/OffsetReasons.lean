import Dogma.OffsetDecision
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Offset.Register.Audit.Detail

def first (s : Ledger) (e : Event) (c : Copy) (who : Person) (f : Hearing.File) :=
  !wrong e c f && f.d.notice.time.through e.time && who==c.text.toParty && !s.seen c.act

theorem first_iff (s e c who f) :
    first s e c who f=true ↔ Received s e c who f := by
  simp [first,wrong,Received,and_assoc]



def cause (m : Copies) (r : Registry) (p : Policy) (s : Ledger) (e : Event) :
    Option Report := do
  let .delivery k who := e.what | none
  let c ← r.copies k
  let f ← r.acts c.act
  if (attached m r e).isNone && recorded r f.d.active f.bornActive &&
      recorded r f.d.passive f.bornPassive && first s e c who f
  then some (describe p s e c f) else none

theorem cause_iff (m r p s e a) :
    cause m r p s e=some a ↔
      ∃ k who c f, e.what=.delivery k who ∧ r.copies k=some c ∧ r.acts c.act=some f ∧
        attached m r e=none ∧ Recorded r f.d.active f.bornActive ∧
        Recorded r f.d.passive f.bornPassive ∧ Received s e c who f ∧ describe p s e c f=a := by
  cases h : e.what with
  | payment => simp [cause,h]
  | delivery k who =>
    cases cp : r.copies k with
    | none => simp [cause,h,cp]
    | some c =>
      cases src : r.acts c.act with
      | none => simp [cause,h,cp,src]
      | some f =>
        simp [cause,h,cp,src,Option.isNone_iff_eq_none,recorded_iff,first_iff,and_assoc]

def Halt : Finding → Prop
  | .postpone | .unknown | .conflict | .amount .undecided => True
  | _ => False

theorem stopped (m r p s e a) (h : cause m r p s e=some a) :
    row m r p s e=.error (.recorded .unresolved) ↔ Halt a.decision := by
  obtain ⟨k,who,c,f,type,cp,src,att,ra,rb,ok,rfl⟩ := (cause_iff ..).mp h
  have used := (decision p _ _ _ _ _ ok)
  have good := (first_iff ..).mpr ok
  simp only [first,Bool.and_eq_true,Bool.not_eq_true'] at good
  have no := good.1.1.1
  have tm := good.1.1.2
  have ra' := (recorded_iff ..).mpr ra
  have rb' := (recorded_iff ..).mpr rb
  have formula : inspect r p s e=outcome f c (describe p s e c f).decision := by
    simp [inspect,delivered,type,cp,src,ra',rb',used]
  have possible (d : Change) (h' : inspect r p s e=some d) :
      row m r p s e≠.error (.recorded .unresolved) := by
    cases l : safe r s d <;> simp [row,att,decideRow,h',l]
  have missing (h' : inspect r p s e=none) :
      row m r p s e=.error (.recorded .unresolved) := by
    simp [row,att,decideRow,h',reason,type,cp,src,no,tm,ra',rb']
  cases q : (describe p s e c f).decision with
  | amount d =>
    rw [q] at formula
    cases d <;> first | exact iff_true_intro (missing formula) | exact iff_false_intro (possible _ formula)
  | _ =>
    rw [q] at formula
    first | exact iff_true_intro (missing formula) | exact iff_false_intro (possible _ formula)

abbrev Record := Key × Option Report

def explainRows (m : Copies) (r : Registry) (p : Policy) : Ledger → List Event → List Record
  | _,[] => []
  | s,e::es =>
    (e.uid,cause m r p s e)::
    match row m r p s e with
    | .error _ => []
    | .ok l => explainRows m r p (apply s l.action) es

def audit (m : Copies) (r : Registry) (p : Policy) (xs : List Event) (t : Moment) :=
  (explainAll m r p xs t).map fun v => (v,explainRows m r p {} (through xs t))

theorem scope (m r p s xs) :
    (explainRows m r p s xs).map Prod.fst =
    (advance m r p s xs).lines.map Line.event ++
    ((advance m r p s xs).failure.map Prod.fst).toList := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases q : row m r p s e with
    | error => simp [advance,explainRows,q,Option.toList]
    | ok l =>
      have eq := ((row_iff ..).mp q).2.2.1
      simp only [advance,explainRows,q,List.map,List.cons_append,eq,ih]

theorem history (m r p xs t v ds) :
    audit m r p xs t=some (v,ds) ↔ Trace.Admissible (through xs t) ∧
      Retains m r p {} (through xs t) v ∧ ds=explainRows m r p {} (through xs t) ∧
      ds.map Prod.fst=v.lines.map Line.event ++ (v.failure.map Prod.fst).toList := by
  constructor
  · intro h
    cases z : explainAll m r p xs t with
    | none => simp [audit,z] at h
    | some out =>
      simp [audit,z] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨a,b⟩ := (complete ..).mp z
      refine ⟨a,b,rfl,?_⟩
      rw [←(advance_iff ..).mpr b,scope]
  · rintro ⟨a,b,rfl,_⟩
    simp [audit,(complete m r p xs t v).mpr ⟨a,b⟩]
end Dogma.Offset.Register.Audit.Detail
