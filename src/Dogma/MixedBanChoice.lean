import Dogma.MixedBanReport




set_option autoImplicit false
namespace Dogma.Alternative.MixedBan
open Abstain

variable (h : History) (t : Moment) (r : Parts.Rules) (xs : List Event)

def Positive : Prop := ∃ i ∈ r.a.acts, i.mode = .doAct

def Mixed : Prop := Positive r ∧ ∃ i ∈ r.a.acts, i.mode = .abstain

def bothKinds :=
  r.a.acts.any (fun i => i.mode == .doAct) && r.a.acts.any (fun i => i.mode == .abstain)

theorem bothKinds_iff : bothKinds r = true ↔ Mixed r := by
  simp [bothKinds,Mixed,Positive,List.any_eq_true]

theorem notBans (pos : Positive r) : ¬Bans r.a := by
  obtain ⟨i,m,d⟩ := pos
  intro b
  have eq := b i m
  rw [d] at eq
  contradiction



theorem onlyPositive (miss : Missed t r xs) (perf : r.view.after = .performance)
    (x) (m : x ∈ Parts.line r t xs) (ok : Parts.Eligible r (Parts.line r t xs) x) :
    x.what.act.mode = .doAct ∧ ∃ d, x.what.way = .conduct d := by
  have late : x.time.through r.a.deadline = false :=
    Bool.eq_false_iff.mpr fun l => miss.2 x m l ok
  have past : r.a.deadline.earlier x.time = true := by
    rw [← Bool.not_eq_true,Moment.through_iff] at late
    rw [Moment.before_iff]; omega
  have byD := (Parts.authorized _ _ _ ok).1.trans (debtorsTurn r miss.1 _ past)
  have no : ¬ Speech r.view r.a x := by simp [Speech,late,byD,perf]
  cases way : x.what.way with
  | oral p b =>
    simp only [Parts.Eligible,way,Effective,Expressed] at ok
    exact (no ok.2.2.2.2.2.2.2.1).elim
  | written l =>
    simp only [Parts.Eligible,way,Effective,Expressed] at ok
    exact (no ok.2.2.2.2.2.2.2.2.2.1).elim
  | conduct d =>
    have mode : x.what.act.mode = .doAct := by
      cases e : x.what.act.mode with
      | doAct => rfl
      | abstain => exact ((negForm _ _ _ ok e).2 ⟨d,way⟩).elim
    exact ⟨mode,d,rfl⟩



theorem strictExcludes (pos : Positive r) (miss : Missed t r xs)
    (perf : r.view.after = .performance) (g) (p : Pick) (neg : p.act.mode = .abstain) :
    inspect h t r g xs ≠ some (.fixed p) := by
  intro yes
  have c := ((exercised ..).mp yes).2.2.1
  cases p with
  | silent u i => exact notBans r pos c.1
  | regular x =>
    have d := (onlyPositive t r xs miss perf x c.1 c.2).1
    change x.what.act.mode = .abstain at neg
    rw [d] at neg
    contradiction

theorem noRegular (miss : Missed t r xs) (perf : r.view.after = .performance)
    (no : Clear t r xs) :
    ∀ x ∈ Parts.line r t xs, ¬ Parts.Eligible r (Parts.line r t xs) x := by
  intro x m ok
  obtain ⟨_,d,w⟩ := onlyPositive t r xs miss perf x m ok
  simp only [Parts.Eligible,w] at ok
  obtain ⟨_,mem,_,_,ps,reg,j,_⟩ := ok
  have e := (Parts.book_iff ..).mpr reg
  rw [emptyBook t r xs no _ mem] at e
  rw [← e] at j
  cases j



theorem originalPower (pos : Positive r) (late : r.a.deadline.earlier t = true)
    (away : holder r.view.reading r.a ≠ r.a.d) (perf : r.view.after = .performance)
    (no : Clear t r xs) (g) :
    inspect h t r g xs = some (.power r.a.d) ↔ Base h t r xs ∧ Missed t r xs := by
  rw [mixedFree _ _ _ _ _ pos,Parts.select_iff]
  exact ⟨fun ⟨b,_,n,_⟩ => ⟨b,away,fun x m _ => n x m⟩,
    fun ⟨b,miss⟩ => ⟨b,b.1,noRegular t r xs miss perf no,debtorsTurn r away t late⟩⟩





inductive Interpretation where
  | strict (timing : Parts.Trigger)
  | commonEnd (positiveEnd : Moment)
  deriving Repr, DecidableEq

def Interpretation.timing : Interpretation → Parts.Trigger
  | .strict g => g
  | .commonEnd _ => .completion

variable (v : Interpretation)



structure Scope : Prop where
  rule : v = .commonEnd h.stop
  kinds : Mixed r
  perf : r.view.after = .performance
  start : r.a.deadline.earlier h.start = true
  reached : h.stop.through t = true
  valid : Base h t r xs
  atStop : Base h h.stop r xs
  miss : Missed h.stop r xs
  no : Clear h.stop r xs

def enabled : Bool :=
  v == .commonEnd h.stop && bothKinds r && r.view.after == .performance &&
  r.a.deadline.earlier h.start && h.stop.through t && baseOK h t r xs &&
  holder r.view.reading r.a != r.a.d && clear h.stop r xs &&
  inspect h h.stop r .completion xs == some (.power r.a.d)

theorem enabled_iff : enabled h t r xs v = true ↔ Scope h t r xs v := by
  simp only [enabled,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,bothKinds_iff,
    base_iff,clear_iff,and_assoc]
  constructor
  · rintro ⟨rule,kinds,perf,start,e,b,away,n,free⟩
    have late := Moment.trans start b.2.2.1
    obtain ⟨u,m⟩ := (originalPower h h.stop r xs kinds.1 late away perf n _).mp free
    exact ⟨rule,kinds,perf,start,e,b,u,m,n⟩
  · intro c
    have late := Moment.trans c.start c.valid.2.2.1
    exact ⟨c.rule,c.kinds,c.perf,c.start,c.reached,c.valid,c.miss.1,c.no,
      (originalPower h h.stop r xs c.kinds.1 late c.miss.1 c.perf c.no _).mpr ⟨c.atStop,c.miss⟩⟩



theorem originalMay (c : Scope h t r xs v) (u : Moment) (b : Base h u r xs)
    (l : r.a.deadline.earlier u = true) (e : u.through h.stop = true) (i) :
    may h u r .completion xs r.a.d i = true ↔ i ∈ r.a.acts := by
  have f := (originalPower h h.stop r xs c.kinds.1 (Moment.trans c.start b.2.2.1)
    c.miss.1 c.perf c.no .completion).mpr ⟨c.atStop,c.miss⟩
  have unused := ((returned _ _ _ _ _ _ (Moment.trans c.start b.2.2.1) c.miss.1).mp f).2.2.1
  rw [Abstain.may_iff]
  refine ⟨fun k => k.2.2.2.2,fun m =>
    ⟨b,fun all => (notBans r c.kinds.1 all).elim,?_,debtorsTurn r c.miss.1 _ l,m⟩⟩
  exact fun p k => unused p ((prefix_iff _ _ _ _ _ _ p b.1 e c.atStop.1).mp k).1



theorem allDebtor (c : Scope h t r xs v) (u : Moment)
    (l : h.start.through u = true) (e : u.through h.stop = true) :
    DAt r u :=
  throughout r _ _ _ (debtorsTurn r c.miss.1 _ c.start)
    (debtorsTurn r c.miss.1 _ (Moment.trans c.start c.valid.2.2.1)) l e


theorem sameMiss (c : Scope h t r xs v) : Missed t r xs := by
  refine ⟨c.miss.1,?_⟩
  intro x m due ok
  have late := Moment.trans c.start c.valid.2.2.1
  have le := Moment.inclusive due (show r.a.deadline.through h.stop = true by
    simp [Moment.through,late])
  have k := (prefix_iff h h.stop r .completion xs t (.regular x) c.atStop.1
    c.reached c.valid.1).mpr ⟨⟨m,ok⟩,le⟩
  exact c.miss.2 x k.1 due k.2



theorem beforeTransfer (c : Scope h t r xs v) (u) (b : Base h u r xs)
    (due : u.through r.a.deadline = true) (p) :
    inspect h u r .completion xs = some (.power p) ↔ Holder r.view.reading r.a p := by
  have past := Moment.trans c.start c.valid.2.2.1
  have le := Moment.inclusive due (show r.a.deadline.through h.stop = true by
    simp [Moment.through,past])
  rw [mixedFree _ _ _ _ _ c.kinds.1,Parts.select_iff,← holder_iff]
  have eq : beforeChoice r.view.reading r.a u = holder r.view.reading r.a := by
    simp [beforeChoice,due]
  rw [eq]
  refine ⟨fun a => a.2.2.2,fun hld => ⟨b,b.1,?_,hld⟩⟩
  intro x m ok
  have k := (prefix_iff h u r .completion xs h.stop (.regular x) b.1
    le c.atStop.1).mp ⟨m,ok⟩
  exact noRegular _ _ _ c.miss c.perf c.no _ k.1.1 k.1.2

end Dogma.Alternative.MixedBan
