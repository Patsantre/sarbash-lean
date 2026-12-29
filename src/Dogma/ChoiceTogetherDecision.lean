import Dogma.ChoiceTogetherEffect



set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Alternative.Abstain.Together
variable (h : History) (t : Moment) (r : Parts.Rules) (g : Parts.Trigger) (xs : List Event)

theorem original (q) (e : ask h t r g xs=some q) :
    answer h t r g xs=some q := by
  cases k : inspect h t r g xs with
  | none => simp [ask,k] at e
  | some s =>
    cases s with
    | tie => simp [ask,k] at e
    | power who =>
      have p := (unused _ _ _ _ _ k).2
      simp only [ask,k,Option.some.injEq] at e
      exact e ▸ p
    | fixed p => exact (former _ _ _ _ _ k).2.trans e

theorem changed {q} (e : answer h t r g xs=some q) (old : ask h t r g xs=none) :
    (∃ f,Clear h t r g xs f) ∧
    ∃ p,Leading h t r g xs p ∧ ∃ v,Leading h t r g xs v ∧ p≠v ∧ p.act=v.act ∧
      p.time=v.time ∧ actor r p=actor r v := by
  cases k : choose h t r g xs with
  | none => simp [answer,k,old] at e
  | some f =>
    have a := (choose_iff ..).mp k
    obtain ⟨p,m⟩ := a.witness
    refine ⟨⟨_,a⟩,p,m,?_⟩
    apply Classical.byContradiction
    intro no
    have fir : First h t r g xs p := by
      refine ⟨m.1,?_⟩
      intro v b
      by_cases d : v=p
      · exact .inl d
      right
      by_cases w : p.time.earlier v.time=true
      · exact w
      have same : v.time.through p.time=true := (complement _ _).mp (Bool.eq_false_iff.mpr w)
      have l : Leading h t r g xs v := ⟨b,fun y j => Moment.inclusive same (m.2 _ j)⟩
      exact (no ⟨v,l,Ne.symm d,congrArg Subject.which ((a.all p m).trans (a.all v l).symm),
        equalTime _ _ _ _ _ m l⟩).elim
    have ck := a.complete
    rw [←a.all p m] at ck
    have passed := (exercised ..).mpr ⟨a.base,ck,fir⟩
    rw [(former _ _ _ _ _ passed).2,old] at e
    contradiction

def decideWithForms (rules : Parts.Rules) (cut : Moment) (events : List Event)
    (extra : Option (History × Parts.Trigger) := none) : Option Clock.Decision :=
  match extra with
  | none => some (Parts.decideAt rules cut events)
  | some (history,mode) =>
    match Parts.decideAt rules cut events with
    | .decided _ => (answer history cut rules mode events).map Clock.Decision.decided
    | error => some error

theorem decide_iff (q) :
    decideWithForms r t xs (some (h,g))=some (.decided q) ↔ answer h t r g xs=some q := by
  have ready (yes : answer h t r g xs=some q) : ∃ z, Parts.decideAt r t xs = .decided z := by
    have b : Base h t r xs := by
      cases e : choose h t r g xs with
      | some f => exact ((choose_iff ..).mp e).base
      | none =>
        cases k : inspect h t r g xs with
        | none => simp [answer,e,ask,k] at yes
        | some s => exact ((inspect_iff ..).mp k).1
    obtain ⟨y,e⟩ := (Parts.admittedHistory ..).mpr b.1
    unfold Parts.decideAt
    rw [e]
    exact ⟨_,rfl⟩
  unfold decideWithForms
  cases k : Parts.decideAt r t xs with
  | decided z => cases w : answer h t r g xs <;> simp [w]
  | _ =>
    constructor
    · intro e; cases e
    · intro e; obtain ⟨_,j⟩ := ready e; rw [k] at j; contradiction

theorem preserves (extra : Option (History × Parts.Trigger)) (z)
    (k : decideAt r t xs extra=some z) : decideWithForms r t xs extra=some z := by
  cases extra with
  | none => exact k
  | some hg =>
    obtain ⟨f,u⟩ := hg
    cases e : Parts.decideAt r t xs with
    | decided q =>
      cases a : ask f t r u xs with
      | none => simp [decideAt,e,a] at k
      | some y => simpa only [decideWithForms,e,original _ _ _ _ _ y a] using
          (show (some y).map Clock.Decision.decided=some z by simpa only [decideAt,e,a] using k)
    | _ => simpa only [decideWithForms,e] using (by simpa only [decideAt,e] using k)

def Ought (s e : Moment) (ds : List (Item Deed)) : Prop :=
  ∃ f : Subject, f.which∈r.a.acts ∧ ∃ day : Nat, ∀ n ≥ day,
    choose (sample r.a s e ⟨n,0⟩ ds) ⟨n,0⟩ r g xs = some f

theorem ought_iff (s e ds) :
    Ought r g xs s e ds ↔ Continues r xs s e ds ∧ ∃ u f,
      choose (sample r.a s e u ds) u r g xs=some f := by
  constructor
  · rintro ⟨f,_,day,stable⟩
    exact ⟨⟨day,fun n k => ((choose_iff ..).mp (stable n k)).base⟩,
      _,f,stable day (Nat.le_refl day)⟩
  rintro ⟨⟨day,ok⟩,u,f,k⟩
  have old := ((choose_iff ..).mp k)
  refine ⟨f,(beforeAny _ _ _ _ _ k).1,max day (u.day+1),?_⟩
  intro n hn
  let v : Moment := ⟨n,0⟩
  let file := sample r.a s e v ds
  have base : Base file v r xs := ok n (by omega)
  have le : u.through v = true := (Moment.through_iff ..).mpr (.inl (by simp [v]; omega))
  have b : Base file u r xs :=
    ⟨old.base.1,base.2.1,base.2.2.1,base.2.2.2.1,base.2.2.2.2.1,base.2.2.2.2.2.1,
      base.2.2.2.2.2.2.1,fun z a y => base.2.2.2.2.2.2.2 z a (Moment.inclusive y le)⟩
  have c : Checked file r g f.when := by
    intro _ _ _ j m z l w _
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,m,rfl⟩),rfl,l,w⟩
  exact (stays file u r g xs ((choose_iff ..).mpr ⟨b,c,old.witness,old.all⟩) v le base).1

theorem extendsMandate (s e ds) (ok : Mandate r g xs s e ds) :
    Ought r g xs s e ds := by
  obtain ⟨ct,u,p,b,first⟩ := (mandate_iff ..).mp ok
  have c : Checked (sample r.a s e u ds) r g p.time := by
    intro _ _ _ j m z l w _
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,m,rfl⟩),rfl,l,w⟩
  have x := (exercised ..).mpr ⟨b,c,first⟩
  exact (ought_iff ..).mpr ⟨ct,u,_,(former _ _ _ _ _ x).1⟩

end Dogma.Alternative.Abstain.Together
