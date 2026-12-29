import Dogma.ReadingBound
set_option autoImplicit false
namespace Dogma.Repeat.Pathway
open Life Life.Ledger Mixed Revision Integrated Common

structure Review where
  facts : Facts
  rights : Rights
  result : Except Stop Book

structure Dossier where
  offered : List Step
  basis : Opening
  versions : List Review

def runs (b : Opening) (t : Moment) (q : Plan) (rs : List Step) :=
  (worlds b.history.e.file).map fun w =>
    let p := decideRights q.notice w
    Review.mk w p (execute b t q p (initial b) rs)

def examine (i : Integrated.Request) (s : Supplement) (t : Moment) (q : Plan) (rs : List Step) :=
  (start i s).bind fun b => if (initial b).last.through t then
    some (Dossier.mk rs b (runs b t q rs)) else none

theorem inspect_iff (i : Integrated.Request) (s : Supplement) (t : Moment)
    (q : Plan) (rs : List Step) (d : Dossier) :
    examine i s t q rs=some d ↔
      d.offered=rs ∧ start i s=some d.basis ∧
        (initial d.basis).last.through t=true ∧ d.versions=runs d.basis t q rs := by
  simp only [examine,Option.bind_eq_some]
  constructor
  · rintro ⟨b,h,z⟩
    split at z
    · cases z; exact ⟨rfl,h,by assumption,rfl⟩
    · cases z
  · rintro ⟨rfl,b,f,r⟩
    refine ⟨d.basis,b,?_⟩
    rw [if_pos f,←r]

theorem runs_iff (b : Opening) (t : Moment) (q : Plan) (rs : List Step)
    (w : Facts) (p : Rights) (r : Except Stop Book) :
    ⟨w,p,r⟩ ∈ runs b t q rs ↔ Extends b.history.e.file w ∧
    MayClaim q.notice w p ∧ execute b t q p (initial b) rs=r := by
  simp only [runs,List.mem_map,Review.mk.injEq,worlds_iff,← rights_iff]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩; exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩; exact ⟨_,h,rfl,rfl,rfl⟩

variable {i : Integrated.Request} {s : Supplement} {t : Moment} {q : Plan}
  {rs : List Step} {d : Dossier}

theorem success_iff (ok : examine i s t q rs=some d) (w : Facts) (p : Rights) (z : Book) :
    ⟨w,p,.ok z⟩ ∈ d.versions ↔ Extends d.basis.history.e.file w ∧
      MayClaim q.notice w p ∧ Fits d.basis t q p (initial d.basis) rs z := by
  rw [((inspect_iff _ _ _ _ _ _).mp ok).2.2.2,runs_iff,execute_iff]

def Reason (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (r : Step) : Refusal → Prop
  | .notLinked => ¬ Identified b t x r
  | .noGround => Identified b t x r ∧ ¬ Allowed x.h q p r
  | .excess => Identified b t x r ∧ Allowed x.h q p r ∧ ¬ Safe (next x r).h
  | .incompatible => Identified b t x r ∧ Allowed x.h q p r ∧ Safe (next x r).h ∧
      assess (next x r).h q p = .incompatible

theorem reason_iff (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (r : Step) (f : Refusal) :
    move b t q p x r=.error f ↔ Reason b t q p x r f := by
  have cap (h : Common.History) : capped h=true ↔ Safe h := by simp [capped,Safe]
  cases f <;> simp only [move,Reason,← named_iff,← allowed_iff,← cap] <;>
    cases named b t x r <;> cases authorized x.h q p r <;> cases capped (next x r).h <;>
    simp <;> split <;> simp_all

theorem fails (b : Opening) (t : Moment) (q : Plan) (p : Rights)
    (x : Book) (rs : List Step) (f : Stop) :
    execute b t q p x rs=.error f ↔ ∃ u v, rs=u++f.step::v ∧
      Fits b t q p x u f.beforeState ∧ Reason b t q p f.beforeState f.step f.reason := by
  constructor
  · induction rs generalizing x with
    | nil => simp [execute]
    | cons a rs ih =>
      rw [execute]
      cases e : move b t q p x a with
      | error r =>
        intro h; cases h
        exact ⟨[],rs,rfl,.empty _,(reason_iff _ _ _ _ _ _ _).mp e⟩
      | ok y =>
        intro h
        obtain ⟨u,v,rfl,g,k⟩ := ih y h
        exact ⟨a::u,v,rfl,.more ((move_iff _ _ _ _ _ _ _).mp e) g,k⟩
  · rintro ⟨u,v,rfl,g,k⟩
    induction u generalizing x with
    | nil =>
      cases g
      rw [List.nil_append,execute,(reason_iff _ _ _ _ _ _ _).mpr k]
    | cons a u ih =>
      cases g with
      | more one rest =>
        rw [List.cons_append,execute,(move_iff _ _ _ _ _ _ _).mpr one]
        exact ih _ rest

theorem firstFailure (ok : examine i s t q rs=some d)
    (w : Facts) (p : Rights) (f : Stop) :
    ⟨w,p,.error f⟩ ∈ d.versions ↔ Extends d.basis.history.e.file w ∧
      MayClaim q.notice w p ∧ ∃ u v, rs=u++f.step::v ∧
        Fits d.basis t q p (initial d.basis) u f.beforeState ∧
        Reason d.basis t q p f.beforeState f.step f.reason := by
  rw [((inspect_iff _ _ _ _ _ _).mp ok).2.2.2,runs_iff,fails]

theorem clean {b : Opening} (f : start i s=some b) : Safe (initial b).h := by
  obtain ⟨z,e,_,_,_,h,rfl⟩ := (start_iff _ _ _).mp f
  have a (h : Common.History) (o : emptyStart i z h=true) : Safe h := by
    simp only [emptyStart,Bool.and_eq_true,beq_iff_eq] at o
    have zero := o.1.1.1.1
    have noRows := zero.1.2
    cases m : h.file.receipts with
    | nil => simp [Safe,History.cash,m,zero.2,o.1.1.1.2,FilingReview.totalPaid]
    | cons => simp [m,List.isEmpty] at noRows
  exact a _ h

theorem bothLimits (ok : examine i s t q rs=some d)
    (w : Facts) (p : Rights) (z : Book) (run : ⟨w,p,.ok z⟩ ∈ d.versions) :
    amount direct rs+amount regress rs ≤ d.basis.history.e.claim.limit ∧
    amount direct rs+amount back rs ≤ d.basis.history.e.claim.limit ∧
    Order d.basis.prior (initial d.basis).last rs := by
  have f := ((success_iff ok _ _ _).mp run).2.2
  have g := balances f (clean ((inspect_iff _ _ _ _ _ _).mp ok).2.1)
  exact ⟨g.1,g.2,singleUse f⟩

theorem paidBy (ok : examine i s t q rs=some d) :
    (initial d.basis).last.through t=true :=
  ((inspect_iff ..).mp ok).2.2.1

theorem throughCut {b : Opening} {p : Rights} {x z : Book}
    (f : Fits b t q p x rs z) (h : x.last.through t=true) :
    z.last.through t=true ∧ ∀ r ∈ rs, r.atTime.through t=true := by
  induction f with
  | empty => exact ⟨h,by simp⟩
  | @more x y z r es m _ ih =>
    have step := m.1.2.2.1
    have atY : y.last.through t=true := by rw [m.2.2.2.2]; exact step
    obtain ⟨e,k⟩ := ih atY
    refine ⟨e,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|tail
    · exact step
    · exact k _ tail

theorem completedAt (ok : examine i s t q rs=some d)
    (w : Facts) (p : Rights) (z : Book) (run : ⟨w,p,.ok z⟩ ∈ d.versions) :
    z.last.through t=true ∧ ∀ r ∈ rs, r.atTime.through t=true :=
  throughCut (((success_iff ok _ _ _).mp run).2.2) (paidBy ok)

theorem stoppedAt (ok : examine i s t q rs=some d)
    (w : Facts) (p : Rights) (f : Stop) (run : ⟨w,p,.error f⟩ ∈ d.versions) :
    f.beforeState.last.through t=true ∧ ∃ u v, rs=u++f.step::v ∧
      Fits d.basis t q p (initial d.basis) u f.beforeState ∧ ∀ r ∈ u, r.atTime.through t=true := by
  obtain ⟨_,_,u,v,h,z,_⟩ := (firstFailure ok _ _ _).mp run
  have beforeCut := throughCut z (paidBy ok)
  exact ⟨beforeCut.1,u,v,h,z,beforeCut.2⟩
end Dogma.Repeat.Pathway
