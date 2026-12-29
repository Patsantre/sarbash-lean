import Dogma.AlternativePartsClock


set_option autoImplicit false
namespace Dogma.Alternative.Parts

variable (r : Rules) (t : Moment)



def Whole (xs : List Event) : Prop :=
  ∀ x ∈ xs, ∀ d, x.what.way = .conduct d →
    r.accepted x.uid = true ∧ d.units = x.what.act.units

private theorem full (i p) (q : Qualifies (owes r.a i) p) (size : p.what.units = i.units) :
    Admitted r i 0 p := by
  cases h : r.admission with
  | taken => exact Or.inr ⟨h,Or.inl ⟨q,size⟩⟩
  | due => exact Or.inl ⟨h,Or.inl ⟨q,size⟩⟩

private theorem nonempty {i w xs x p} (m : x ∈ xs) (g : Posting r i w 0 x p) :
    ∃ q, q ∈ book r i w 0 xs := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    cases e : post r i w 0 y with
    | some q => exact ⟨q,by simp [book,e]⟩
    | none =>
      rcases List.mem_cons.mp m with rfl|j
      · rw [(post_iff ..).mpr g] at e; contradiction
      · simpa only [book,e] using ih j

private theorem legacyRow {ys i cut n y p} (whole : Whole r ys)
    (m : y ∈ ys) (ad : Admissible r.a) (act : i ∈ r.a.acts)
    (h : Posting r i (race r cut) n y p) (vis : y.time.through t = true) :
    Effective r.view r.a t y := by
  have q := (posted_facts _ _ _ h).2.2.2.1
  obtain ⟨beg,_,who,debt,actor,rfl,_,_,d,way,rfl⟩ := h
  have same : beforeChoice r.view.reading r.a y.time = r.a.d := by
    simpa [race] using who
  refine ⟨q.1,debt,beg,vis,actor.trans same.symm,ad,act,?_⟩
  simp only [Expressed,way]
  exact ⟨actor,q,(whole y m d way).2⟩

private theorem toLegacy {ys x} (whole : Whole r ys) (ord : Trace.Admissible ys)
    (m : x ∈ ys) (seen : x.time.through t = true) (yes : Eligible r ys x) :
    Effective r.view r.a t x := by
  cases h : x.what.way <;> simp only [Eligible,h] at yes
  · exact ⟨yes.1,yes.2.1,yes.2.2.1,seen,yes.2.2.2.2⟩
  · exact ⟨yes.1,yes.2.1,yes.2.2.1,seen,yes.2.2.2.2⟩
  · obtain ⟨ok,act,_,_,ps,reg,j,_⟩ := yes
    obtain ⟨y,k,_,g⟩ := origin _ _ _ reg j
    have e := Trace.unique_id ord m k (posted_facts _ _ _ g).1
    subst y
    exact legacyRow _ _ whole m ok act g seen

private theorem fromLegacy {ys x} (whole : Whole r ys) (ord : Trace.Admissible ys)
    (first : Decisive r.view r.a t ys x) : Eligible r ys x := by
  obtain ⟨_,debt,beg,seen,who,ok,act,way⟩ := first.2.1
  have self : x.time.through x.time = true := by simp [Moment.through]
  have e : Effective r.view r.a x.time x := ⟨first.2.1.1,debt,beg,self,who,ok,act,way⟩
  cases h : x.what.way <;> simp only [Eligible,h]
  · exact e
  · exact e
  · rename_i d
    simp only [Expressed,h] at way
    obtain ⟨actor,q,size⟩ := way
    have owner := who.symm.trans actor
    have hit : Posting r x.what.act (race r x.time) 0 x (delivery x d) :=
      ⟨beg,self,by simp [race,owner],debt,actor,rfl,(whole _ first.1 _ h).1,
        full _ _ _ q size,d,h,rfl⟩
    obtain ⟨p,j⟩ := nonempty r first.1 hit
    have reg := registered r x.what.act (race r x.time) 0 ys
    obtain ⟨y,k,_,g⟩ := origin _ _ _ reg j
    have yx : y.time.through x.time = true := g.2.1
    have good := legacyRow r t whole k ok act g (Moment.inclusive yx seen)
    have eq := Alternative.single _ _ _ _ x y first
      ⟨k,good,fun z l a => Moment.inclusive yx (first.2.2 z l a)⟩ ord
    subst y
    obtain ⟨d',w,rfl⟩ := g.2.2.2.2.2.2.2.2
    have same := Way.conduct.inj (w.symm.trans h)
    subst d'
    refine ⟨ok,act,actor,owner,_,reg,j,Or.inr ⟨_,(received_iff ..).mp rfl,?_⟩⟩
    have le := member_bound j
    change d.units ≤ _ at le
    rw [size] at le
    exact Nat.le_trans le (Nat.le_of_eq (exactVolume _ _ _ reg).1.symm)

private theorem sameWinner {ys} (whole : Whole r ys) (ord : Trace.Admissible ys)
    (vis : ∀ x ∈ ys, x.time.through t = true) :
    winner r ys = ys.find? (can r.view r.a t) := by
  cases f : ys.find? (can r.view r.a t) with
  | none =>
    apply (nobody ..).mpr
    intro x m h
    exact (Trace.missing ..).mp f _ m ((can_iff ..).mpr (toLegacy r t whole ord m (vis _ m) h))
  | some x =>
    have d := (first_iff _ _ _ _ _ ord).mp f
    exact (winner_iff _ _ _ ord).mpr ⟨d.1,fromLegacy r t whole ord d,
      fun y j k => d.2.2 y j (toLegacy r t whole ord j (vis _ j) k)⟩

private theorem sameAsk {ys x} (whole : Whole r ys)
    (first : Decisive r.view r.a t ys x) :
    let ps := book r x.what.act (ordinary r x t) 0 ys
    showAsk r.a (.fixed x ps (balance (owes r.a x.what.act) t ps)) =
      if ys.any (satisfies r.a x t) then .discharged else .claim (owes r.a x.what.act) := by
  intro ps
  have reg : Register r x.what.act (ordinary r x t) 0 ys ps := registered ..
  have v := (exactVolume _ _ _ reg).1
  rw [ordinary_stop] at v
  obtain ⟨_,_,beg,_,who,ok,act,form⟩ := first.2.1
  have pos := ok.2.2.2.2.1 _ act
  have row : ∀ p ∈ ps, p.what.units = x.what.act.units ∧ ys.any (satisfies r.a x t) = true := by
    intro p m
    obtain ⟨y,j,k,g⟩ := origin _ _ _ reg m
    have f := posted_facts _ _ _ g
    obtain ⟨_,_,time,debt,actor,eq,_,_,d,w,rfl⟩ := g
    have size := (whole y j d w).2.trans (congrArg Act.units eq)
    refine ⟨size,List.any_eq_true.mpr ?_⟩
    by_cases words : ∃ e, x.what.way = .conduct e
    case neg =>
      have a := f.2.2.1
      rw [ordinary_stop] at a
      exact ⟨y,j,(satisfies_iff ..).mpr
        ⟨(byWords r x t y.time words).mp time,a,debt,actor,eq,d,w,f.2.2.2.1,size⟩⟩
    · obtain ⟨e,h⟩ := words
      simp only [Expressed,h] at form
      exact ⟨x,first.1,(satisfies_iff ..).mpr
        ⟨by simp [Moment.through],first.2.1.2.2.2.1,first.2.1.2.1,form.1,rfl,e,h,form.2⟩⟩
  by_cases paid : ys.any (satisfies r.a x t) = true
  · obtain ⟨y,m,e⟩ := List.any_eq_true.mp paid
    obtain ⟨xt,yt,debt,actor,eq,d,w,q,size⟩ := (satisfies_iff ..).mp e
    have time : (ordinary r x t).allows y.time = true := by
      cases h : x.what.way <;> simp only [ordinary,h]
      · exact xt
      · exact xt
      · simp only [Expressed,h] at form
        unfold Moment.through at xt
        rcases Bool.or_eq_true _ _ |>.mp xt with k|k
        · rw [← (beq_iff_eq ..).mp k]
          simp [race,who.symm.trans form.1]
        · simp [k]
    have hit : Posting r x.what.act (ordinary r x t) 0 y (delivery y d) :=
      ⟨Moment.inclusive beg xt,by rw [ordinary_stop]; exact yt,time,debt,actor,eq,
       (whole _ m _ w).1,full _ _ _ q size,d,w,rfl⟩
    obtain ⟨p,j⟩ := nonempty _ m hit
    have le : x.what.act.units ≤ amount ps := (row p j).1 ▸ member_bound j
    have done : (settle (owes r.a x.what.act).units (amount ps)).openAmount = 0 :=
      (exhausted_iff ..).mpr le
    simp only [showAsk,balance,v,done,paid,if_true]
  · have none : ps = [] := by
      cases g : ps with
      | nil => rfl
      | cons p qs => exact (paid (row p (by rw [g]; simp)).2).elim
    rw [none]
    simp only [showAsk,balance,volume,settle,Nat.sub_zero,if_neg paid]
    rw [if_neg (show (owes r.a x.what.act).units ≠ 0 from Nat.ne_of_gt pos)]



theorem conservative (xs) (whole : Whole r xs) :
    decideAt r t xs = Clock.decideAt r.view r.a t xs := by
  unfold decideAt
  cases h : Clock.decideAt r.view r.a t xs <;> try rfl
  obtain ⟨c,_,ord,g⟩ := (Clock.decided_iff ..).mp h
  have all : Whole r (line r t xs) := by
    intro x m d w
    obtain ⟨y,j,k⟩ := (Clock.image ..).mp m
    obtain ⟨u,_,_,rfl⟩ := (Clock.dated ..).mp k
    exact whole y j d w
  have frame := (admittedHistory r t xs).mp ⟨_,h⟩
  have guard := (suitable_iff _).mpr frame.2.2.1
  change result _ _ _ (line r t xs) = _ at g
  simp only [result,state,guard,frame.2.2.2.1,(Trace.ordered_iff _).mpr frame.2.2.2.2,
    dates r t c,Bool.and_true,if_true] at g
  unfold evaluate
  rw [sameWinner r t all ord (fun _ m => visible r t m)]
  cases k : (line r t xs).find? (can r.view r.a t) with
  | none =>
    simp only [k,Option.some.injEq] at g
    exact congrArg Clock.Decision.decided g
  | some x =>
    simp only [k] at g
    apply congrArg Clock.Decision.decided
    have same := sameAsk r t all ((first_iff _ _ _ _ _ ord).mp k)
    apply Eq.trans same
    split at g <;> simp_all only [if_true,if_false,Option.some.injEq,ite_true,ite_false]

namespace Trials



def kFirst := {orderWork with grantTo := some ⟨.contract,.creditor⟩}
def tFirst := {orderWork with grantTo := some ⟨.contract,.outsider 30⟩}
def contractPart : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,17,none,none⟩],.citation,.ordinary⟩
def first : Rules :=
  ⟨orderWork,fun _ => contractPart,fun _ => true,.first,.due,{}⟩
def last := {first with trigger := .completion}
def fromK := {last with a := kFirst}
def fromT := {last with a := tFirst}
def pay (id n pos : Nat) (i := sum) : Event :=
  ⟨id,17,⟨8,pos⟩,⟨17,10,i,.conduct ⟨17,10,20,i.object,n⟩⟩⟩
def item (id n pos : Nat) : Item Delivery := ⟨id,17,⟨8,pos⟩,⟨17,10,20,.money 1,n⟩⟩
def say := oral 1 10 20 sum 8 1
def forty := pay 2 40 2
def sixty := pay 3 60 3
def late40 := pay 4 40 4
def late60 := pay 5 60 5
def job := oral 6 10 20 work 8 3
def cJob := oral 7 20 10 work 8 6
def cashDue (n : Nat) := Clock.Decision.decided (.claim {owes orderWork sum with units := n})
def jobDue := Clock.Decision.decided (.claim (owes orderWork work))
def free (p : Person) := Clock.Decision.decided (.selectOne p)
def done := Clock.Decision.decided .discharged


theorem baseline :
    volume (owes orderWork sum) cut [item 2 40 2,item 3 60 3] = 100 ∧
    Clock.decideAt {} orderWork cut [say,forty,sixty] = cashDue 100 ∧
    Clock.decideAt {} orderWork cut [forty,sixty] = free 20 ∧
    Clock.decideAt {} kFirst cut [late40,late60] = free 10 ∧
    Clock.decideAt {} tFirst cut [late40,late60] = free 10 := by
  repeat' first | apply And.intro | rfl

theorem statement :
    decideAt last ⟨8,1⟩ [say,forty,sixty] = cashDue 100 ∧
    decideAt last ⟨8,2⟩ [say,forty,sixty] = cashDue 60 ∧
    decideAt last ⟨8,3⟩ [say,forty,sixty] = done ∧
    decideAt first cut [sixty,say,forty] = done ∧
    inspect last cut [sixty,say,forty] =
      some (.fixed say [item 2 40 2,item 3 60 3] ⟨100,0,0⟩) ∧
    decideAt first cut [say,forty,job,late60] = done := by
  repeat' first | apply And.intro | rfl

theorem differentMoments :
    inspect first ⟨8,2⟩ [forty,sixty] = some (.fixed forty [item 2 40 2] ⟨40,60,0⟩) ∧
    inspect last ⟨8,2⟩ [forty,sixty] = some (.free 10) ∧
    inspect first cut [forty,sixty] =
      some (.fixed forty [item 2 40 2,item 3 60 3] ⟨100,0,0⟩) ∧
    inspect last cut [forty,sixty] =
      some (.fixed sixty [item 2 40 2,item 3 60 3] ⟨100,0,0⟩) ∧
    decideAt last cut [forty,sixty,cJob] = done ∧
    decideAt first cut [forty,sixty,cJob] = done := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    decideAt last ⟨8,3⟩ [forty] = free 10 ∧
    decideAt last ⟨8,4⟩ [forty] = free 20 ∧
    decideAt first cut [forty] = cashDue 60 ∧
    decideAt last cut [forty,late60] = free 20 ∧
    decideAt first cut [forty,late60] = done ∧
    decideAt last cut [forty,late60,cJob] = jobDue ∧
    decideAt first cut [forty,late60,cJob] = done := by
  repeat' first | apply And.intro | rfl

theorem returned :
    decideAt fromK ⟨8,3⟩ [late40,late60] = free 20 ∧
    decideAt fromT ⟨8,3⟩ [late40,late60] = free 30 ∧
    decideAt fromK ⟨8,4⟩ [late40,late60] = free 10 ∧
    decideAt fromT cut [late40,late60] = done ∧
    decideAt fromK cut [late40,late60] = done ∧
    decideAt {first with a := kFirst} ⟨8,4⟩ [late40,late60] = cashDue 60 ∧
    decideAt {first with a := tFirst} cut [late40,late60] = done ∧
    decideAt fromT cut [forty,late60] = free 10 ∧
    decideAt {first with a := tFirst} cut [forty,late60] = cashDue 40 := by
  repeat' first | apply And.intro | rfl

theorem competition :
    decideAt first cut [forty,job,late60] = done ∧
    decideAt last cut [forty,job,late60] = jobDue ∧
    decideAt first cut [forty,pay 6 1 3 work] = cashDue 60 ∧
    decideAt last cut [forty,pay 6 1 3 work] = done ∧
    decideAt last cut [forty,oral 6 10 20 sum 8 3,late60] = cashDue 40 ∧
    decideAt first cut [forty,oral 6 10 20 sum 8 3,late60] = done ∧
    decideAt last cut [oral 6 10 20 work 8 1,forty,sixty] = jobDue := by
  repeat' first | apply And.intro | rfl

def third (both : Bool) : Event := ⟨6,17,⟨8,3⟩,⟨17,30,sum,.oral 10 both⟩⟩

theorem others :
    decideAt fromK cut [oral 1 20 10 sum 8 3,late40] = cashDue 60 ∧
    decideAt fromT cut [third true,late40] = cashDue 60 ∧
    decideAt fromT cut [third false,late40] = free 10 ∧
    decideAt fromK cut [oral 1 10 20 work 8 4,late60] = free 10 ∧
    decideAt {fromK with view := {after := .expression}} cut
      [oral 1 10 20 work 8 4,late60] = jobDue ∧
    decideAt last cut [oral 1 20 10 sum 8 4,late60] = cashDue 40 := by
  repeat' first | apply And.intro | rfl

def noGround := {contractPart with provisions := []}
def once := {contractPart with provisions := [⟨.terms,17,some 8,some 40⟩]}
def byStatute := {contractPart with provisions := [⟨.act,17,none,none⟩]}
def rule (p : Instalments.Policy) := {first with policy := fun _ => p}
def voluntary (p : Instalments.Policy) := {rule p with admission := .taken}



theorem admission :
    decideAt (rule noGround) cut [forty] = free 20 ∧
    decideAt (voluntary noGround) cut [forty] = cashDue 60 ∧
    decideAt {voluntary noGround with accepted := fun _ => false} cut [forty] = free 20 ∧
    decideAt {first with accepted := fun k => k != 2} cut [say,forty,sixty] = cashDue 40 ∧
    decideAt {first with accepted := fun _ => false} cut [pay 2 100 2] = free 20 ∧
    decideAt (rule {contractPart with separable := false}) cut [forty] = free 20 ∧
    decideAt (voluntary {contractPart with together := true}) cut [forty] = free 20 ∧
    decideAt (rule {contractPart with separable := false}) cut [pay 2 100 2] = done := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    decideAt (rule once) cut [forty,sixty] = done ∧
    decideAt (rule once) cut [sixty] = free 20 ∧
    decideAt (rule once) cut [say,forty,pay 3 59 3] = cashDue 60 ∧
    decideAt (rule {once with provisions := [⟨.terms,17,some 7,some 40⟩]}) cut [forty] = free 20 ∧
    decideAt (rule {once with provisions := [⟨.terms,18,some 8,some 40⟩]}) cut [forty] = free 20 ∧
    decideAt (rule byStatute) cut [forty] = cashDue 60 ∧
    decideAt (rule {byStatute with sources := .paragraph}) cut [forty] = free 20 ∧
    decideAt (rule {noGround with threshold := .strengthen}) cut [forty] = cashDue 60 := by
  repeat' first | apply And.intro | rfl



theorem tooMuch :
    volume (owes orderWork sum) cut [item 2 40 2,item 3 70 3] = 110 ∧
    decideAt first cut [say,forty,pay 3 70 3] = cashDue 60 ∧
    decideAt last cut [forty,pay 3 70 3] = free 20 ∧
    inspect (voluntary contractPart) cut [say,forty,pay 3 70 3] =
      some (.fixed say [item 2 40 2,item 3 70 3] ⟨100,0,10⟩) ∧
    decideAt {last with admission := .taken} cut [forty,pay 3 70 3] = done ∧
    decideAt (voluntary contractPart) cut [pay 2 101 2] = free 20 ∧
    decideAt first cut [pay 2 0 2] = free 20 := by
  repeat' first | apply And.intro | rfl

def bank (d : Delivery) : Event := {forty with what := {forty.what with way := .conduct d}}
def wire : Delivery := ⟨17,10,20,.money 1,40⟩
def wrong : List Event :=
  [{forty with deal := 18},
   {forty with what := {forty.what with debt := 18}},
   {forty with what := {forty.what with actor := 20}},
   bank {wire with forKey := 18},bank {wire with giver := 12},
   bank {wire with recipient := 12},bank {wire with object := .money 2},
   {forty with time := ⟨0,9⟩},pay 2 40 2 ⟨.doAct,.money 1,40⟩]
def twin : Act := ⟨.doAct,.money 1,120⟩
def twoPrices : Rules := {last with a := {orderWork with acts := [sum,twin]}}
def forbidden : Rules := {first with a := stop}

theorem identity :
    wrong.all (fun x => decideAt first cut [x] == free 20) = true ∧
    wrong.all (fun x => decideAt first cut [say,x] == cashDue 100) = true ∧
    decideAt twoPrices cut [forty,pay 3 60 3 twin] = free 20 ∧
    decideAt twoPrices cut [say,forty,pay 3 60 3 twin] = cashDue 60 ∧
    decideAt forbidden cut [pay 2 1 2 refrain] = free 20 ∧
    decideAt forbidden cut [oral 1 10 20 refrain 8 1,pay 2 1 2 refrain] =
      .decided (.claim (owes stop refrain)) := by
  repeat' first | apply And.intro | rfl

def postJob (pos : Nat) := letter 1 10 20 work ⟨8,1⟩ (some ⟨8,pos⟩)
def leadCash := letter 1 20 10 sum ⟨8,2⟩ (some ⟨8,4⟩)

theorem letters :
    decideAt first cut [forty,postJob 3] = cashDue 60 ∧
    decideAt {first with view := {count := .sent}} cut [forty,postJob 3] = jobDue ∧
    decideAt last cut [forty,{postJob 3 with time := ⟨70,0⟩}] = jobDue ∧
    decideAt last cut [forty,postJob 4] = free 20 ∧
    decideAt last cut [leadCash,late60] = cashDue 40 ∧
    decideAt {last with view := {checkAtSending := true}} cut [leadCash,late60] = free 20 ∧
    decideAt first cut [letter 1 10 20 work ⟨8,1⟩ none,forty] = cashDue 60 := by
  repeat' first | apply And.intro | rfl

theorem noMerge :
    inspect last cut [pay 2 50 2,pay 3 50 3] =
      some (.fixed (pay 3 50 3) [item 2 50 2,item 3 50 3] ⟨100,0,0⟩) ∧
    decideAt last cut [pay 2 50 2,pay 2 50 3] = .duplicate ∧
    decideAt last ⟨8,2⟩ [forty,{sixty with uid := 2}] = .duplicate ∧
    decideAt first cut [forty,pay 3 60 2] = .orderOpen ∧
    decideAt last cut [forty,postJob 2] = .orderOpen ∧
    decideAt last cut [forty,letter 1 10 20 sum ⟨8,7⟩ (some ⟨8,6⟩)] = .impossibleDates ∧
    decideAt {last with a := {orderWork with acts := [sum,sum]}} cut [forty] = .outside ∧
    decideAt last ⟨0,9⟩ [forty] = .outside := by
  repeat' first | apply And.intro | rfl



theorem volumeAlone (f : Nat → Clock.Decision) :
    ¬ ∀ j, j = 3 ∨ j = 4 →
      f (volume (owes orderWork sum) cut [item 2 40 2,item 3 60 j]) =
        decideAt last cut [forty,pay 3 60 j] := by
  intro universal
  have early : f 100 = done := universal 3 (Or.inl rfl)
  have late : f 100 = free 20 := universal 4 (Or.inr rfl)
  have bad := early.symm.trans late
  contradiction

def four := [pay 10 30 5,pay 3 25 7,pay 1 20 4,pay 11 25 6]



theorem fourParts (how : Trigger) :
    decideAt {fromK with trigger := how} cut four = done := by
  let r := {fromK with trigger := how}
  have frame : Frame r cut four := (admittedHistory ..).mp ⟨.selectOne 10,rfl⟩
  have series : ∀ y ∈ line r cut four, y.what.act = sum ∧ (∃ d, y.what.way = .conduct d) ∧
      beforeChoice r.view.reading r.a y.time = r.a.d := by
    change ∀ y ∈ [pay 1 20 4,pay 10 30 5,pay 11 25 6,pay 3 25 7], _
    simp only [List.forall_mem_cons]
    repeat' first | apply And.intro | exact ⟨_,rfl⟩ | rfl | simp
  have act : sum ∈ r.a.acts := by change sum ∈ [work,sum]; simp
  exact (series_iff r cut four sum frame act series).mpr (Nat.le_refl _)

theorem grantAndStart :
    decideAt {first with a := {orderWork with grantTo := some ⟨.otherAct,.creditor⟩}}
      cut [forty,sixty] = free 10 ∧
    decideAt {first with
      a := {orderWork with grantTo := some ⟨.otherAct,.creditor⟩}
      view := {reading := .short}} cut [forty,sixty] = done ∧
    decideAt first ⟨1,0⟩ [{forty with time := ⟨1,0⟩}] = cashDue 60 ∧
    decideAt first cut [oral 1 10 30 work 8 1,forty,sixty] = done := by
  repeat' first | apply And.intro | rfl

end Trials

end Dogma.Alternative.Parts
