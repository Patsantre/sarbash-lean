import Dogma.AgreementCapGrounds




set_option autoImplicit false
namespace Dogma.Redress.Cap.Agreement
open Intent (File Severance Unproved)
open Guarantee.Ceiling (Blame)

def prepared (x : File) (f : Register) : File :=
  {x with terms:={x.terms with otherBar:=x.terms.otherBar || veto f x.entry x.terms .damages}}

def Facts (x : File) (z : Unproved) (b : Blame) (i : Bool) :=
  let a := Intent.live x
  let t := issue x.docket x.entry
  Intent.agrees x=true ∧ Intent.blame x=some b ∧ Intent.Consistent z b i ∧
  a.breach=x.entry.incident ∧ x.loss.units=full x.entry ∧
  Fault.liable (Fault.resolve .business .text a x.cut)=.yes ∧
  Interest a.breach x.cut x.loss ∧ x.loss.id≠a.breach.debt.key ∧
  Injury.Selection.live t=true ∧ t.suitable=true ∧
  x.loss.id=x.docket.id ∧ x.loss.currency=x.docket.currency ∧ x.loss.atTime=x.docket.date

def Text401 (e : Entry) (c : Clause) :=
  parties e.incident.debt c=true ∧ c.signed.earlier e.incident.event=true ∧ c.intent=true

theorem text_iff (e c) : void401 e c=true ↔ Text401 e c := by
  simp [void401,Text401,and_assoc]




def Free (x : File) (f : Register) (r : Reach) (v : Severance) (i : Bool) :=
  ¬ Ban r x.entry x.statute x.terms ∧ x.terms.otherBar=false ∧
  (∀ a ∈ f.rows, ¬ Blocks x.entry x.terms .damages a) ∧
  (i=true → x.terms.intent=true) ∧
  (Text401 x.entry x.terms → v=.part ∧ i=false)

def usable (x : File) (f : Register) (r : Reach) (v : Severance) (i : Bool) :=
  !barred r x.entry x.statute (Intent.adjusted (prepared x f) v i)

theorem usable_iff (x f r v i) : usable x f r v i=true ↔ Free x f r v i := by
  have hit : void400 r x.entry x.statute (Intent.adjusted (prepared x f) v i) =
      void400 r x.entry x.statute x.terms := rfl
  have deliberate : void401 x.entry (Intent.adjusted (prepared x f) v i) =
      (void401 x.entry x.terms && i) := by
    simp only [void401,Intent.adjusted,prepared,Bool.and_assoc]
    rfl
  have extras : (∀ a ∈ f.rows, ¬Blocks x.entry x.terms .damages a) ↔
      veto f x.entry x.terms .damages=false := by
    rw [← Bool.not_eq_true,veto_iff]
    simp
  have text : void401 x.entry (prepared x f).terms=void401 x.entry x.terms := rfl
  simp only [usable,barred,hit,deliberate,Free,← ban_iff,← text_iff,extras]
  change (!(void400 r x.entry x.statute x.terms || (void401 x.entry x.terms && i) ||
    (x.terms.otherBar || veto f x.entry x.terms .damages || (i && !x.terms.intent) ||
      (v==Severance.whole && void401 x.entry (prepared x f).terms))))=true ↔ _
  rw [text]
  cases v <;> cases i <;> cases void401 x.entry x.terms <;>
    simp [and_assoc,and_left_comm,and_comm]

theorem view_iff (x f r v z b i n) :
    Intent.result x r b i n ∈ Intent.views (prepared x f) r v z ↔
    Facts x z b i ∧ due r x.entry x.statute (Intent.adjusted (prepared x f) v i) x.cut=n := by
  change Intent.result (prepared x f) r b i n ∈ _ ↔ _
  rw [Intent.views_iff,Intent.ask,payable_iff]
  simp only [Facts,Injury.Selection.live,Injury.Selection.suitable_iff,
    issue,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  constructor
  · rintro ⟨a,d,k,m,u,l,p,h,q,g,j,t,y,w,o⟩
    exact ⟨⟨a,d,k,m,u,l,p,h,⟨g,j⟩,t,y,w,o⟩,q⟩
  · rintro ⟨⟨a,d,k,m,u,l,p,h,⟨g,j⟩,t,y,w,o⟩,q⟩
    exact ⟨a,d,k,m,u,l,p,h,q,g,j,t,y,w,o⟩

theorem present (x z b i f v) (p : Facts x z b i) :
    effective x.entry (Intent.adjusted (prepared x f) v i) x.cut=true := by
  obtain ⟨a,_,_,h,_,l,_⟩ := p
  obtain ⟨reg,k,_⟩ := Fault.positiveRecord _ _ _ _ l
  simp only [Intent.agrees,Bool.and_eq_true] at a
  change effective x.entry x.terms x.cut=true
  rw [effective,addresses,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨h ▸ reg.1,a.1.2⟩,a.1.1,h ▸ k⟩

def base (x : File) := statutory x.entry x.statute
def figure (x : File) (ok : Bool) :=
  if ok then min (base x) x.terms.cap else base x

theorem amount (x f r v z b i) (p : Facts x z b i) :
    due r x.entry x.statute (Intent.adjusted (prepared x f) v i) x.cut =
      figure x (usable x f r v i) := by
  simp only [due,present x z b i f v p,Bool.true_and]
  rfl

structure Answer where
  finding : Intent.Ruling
  law : Nat
  available : Bool
  independent : Bool
  mandatory : List Key
  deriving DecidableEq, Repr

def Answer.reaction (o : Answer) := response o.finding.voidBy400
def Answer.saving (o : Answer) := o.law - o.finding.amount

def annotate (x : File) (f : Register) (r : Reach) (v : Severance) (h : Intent.Ruling) : Answer :=
  ⟨h,base x,usable x f r v h.intentionalBranch,x.terms.otherBar,
    reasons f x.entry x.terms .damages⟩

def evaluate (x : File) (f : Register) (r : Reach) (v : Severance) (z : Unproved) :=
  if closed f then (Intent.views (prepared x f) r v z).map (annotate x f r v) else []


def Report (x : File) (f : Register) (r : Reach) (v : Severance) (z : Unproved) (o : Answer) :=
  let h := o.finding
  Complete f ∧ Facts x z h.evidence h.intentionalBranch ∧
  (h.voidBy400=true ↔ Ban r x.entry x.statute x.terms) ∧
  (h.textBy401=true ↔ Text401 x.entry x.terms) ∧
  o.law=base x ∧ (o.available=true ↔ Free x f r v h.intentionalBranch) ∧
  o.independent=x.terms.otherBar ∧ o.mandatory=reasons f x.entry x.terms .damages ∧
  h.amount=figure x o.available

theorem canonical (x : File) (r v z h) (m : h ∈ Intent.views x r v z) :
    h=Intent.result x r h.evidence h.intentionalBranch h.amount := by
  unfold Intent.views at m
  split at m
  · cases j : Intent.blame x with
    | none => simp [j] at m
    | some b =>
      simp only [j,Forfeit.mapped,Option.map_eq_some'] at m
      obtain ⟨i,_,n,_,rfl⟩ := m
      rfl
  · cases m

theorem evaluate_iff (x f r v z o) : o ∈ evaluate x f r v z ↔ Report x f r v z o := by
  unfold evaluate
  split
  · next ready =>
    have c := (closed_iff ..).mp ready
    constructor
    · intro m
      obtain ⟨h,a,rfl⟩ := List.mem_map.mp m
      have can := canonical _ _ _ _ _ a
      have e : Intent.result x r h.evidence h.intentionalBranch h.amount ∈
          Intent.views (prepared x f) r v z := can ▸ a
      obtain ⟨p,n⟩ := (view_iff ..).mp e
      refine ⟨c,p,?_,?_,rfl,usable_iff ..,rfl,rfl,n.symm.trans (amount _ _ _ _ _ _ _ p)⟩
      · exact (iff_of_eq (congrArg (fun t => t.voidBy400=true) can)).trans (ban_iff ..)
      · exact (iff_of_eq (congrArg (fun t => t.textBy401=true) can)).trans (text_iff ..)
    · rcases o with ⟨⟨b,i,s,t,n⟩,l,u,d,ks⟩
      intro ok
      have eq (a b : Bool) (e : a=true ↔ b=true) : a=b := by cases a <;> cases b <;> simp_all
      simp only [Report] at ok
      obtain ⟨_,p,h,j,rfl,k,rfl,rfl,w⟩ := ok
      have hs := eq _ _ (h.trans (ban_iff ..).symm)
      have ht := eq _ _ (j.trans (text_iff ..).symm)
      have hu := eq _ _ (k.trans (usable_iff ..).symm)
      subst s t u
      exact List.mem_map.mpr ⟨Intent.result x r b i n,
        (view_iff ..).mpr ⟨p,(amount _ _ _ _ _ _ _ p).trans w.symm⟩,rfl⟩
  · next bad =>
    exact iff_of_false (by simp) (fun h => bad ((closed_iff ..).mpr h.1))

theorem exists_iff (x f r v z b i) :
    (∃ o ∈ evaluate x f r v z, o.finding.evidence=b ∧ o.finding.intentionalBranch=i) ↔
    Complete f ∧ Facts x z b i := by
  constructor
  · rintro ⟨o,m,rfl,rfl⟩
    have a := (evaluate_iff ..).mp m
    exact ⟨a.1,a.2.1⟩
  · rintro ⟨c,p⟩
    refine ⟨annotate x f r v (Intent.result x r b i (figure x (usable x f r v i))),
      (evaluate_iff ..).mpr ?_,rfl,rfl⟩
    exact ⟨c,p,ban_iff ..,text_iff ..,rfl,usable_iff ..,rfl,rfl,rfl⟩

theorem nullity (x f r v z o) (m : o ∈ evaluate x f r v z) :
    (o.reaction=.void ↔ Ban r x.entry x.statute x.terms) ∧
    o.reaction≠.voidable ∧
    (o.reaction=.void → o.available=false ∧ o.finding.amount=base x) := by
  obtain ⟨_,_,h,_,_,k,_,_,w⟩ := (evaluate_iff ..).mp m
  have q : o.reaction=.void ↔ Ban r x.entry x.statute x.terms := by
    rw [← h]
    unfold Answer.reaction
    cases o.finding.voidBy400 <;> decide
  refine ⟨q,?_,fun n => ?_⟩
  · unfold Answer.reaction
    cases o.finding.voidBy400 <;> decide
  · have no : o.available=false := by
      rw [← Bool.not_eq_true,k]
      exact fun ok => ok.1 (q.mp n)
    exact ⟨no,by rw [w,no];rfl⟩

theorem reduction (x f r v z o) (m : o ∈ evaluate x f r v z) :
    o.finding.amount≤base x ∧ base x≤full x.entry ∧
    (o.finding.amount<base x ↔
      Free x f r v o.finding.intentionalBranch ∧ x.terms.cap<base x) ∧
    (o.saving>0 ↔ o.finding.amount<base x) ∧
    (o.finding.amount<base x → o.finding.amount=x.terms.cap) := by
  obtain ⟨_,_,_,_,l,k,_,_,w⟩ := (evaluate_iff ..).mp m
  refine ⟨?_,maximum ..,?_,?_,?_⟩
  · rw [w]; cases o.available <;> simp [figure,Nat.min_le_left]
  · rw [← k,w]
    cases o.available <;> simp [figure] <;> omega
  · simp only [Answer.saving,l]; omega
  · rw [w]
    cases o.available <;> simp [figure] <;> omega

theorem mandatory (x f r v z o a) (m : o ∈ evaluate x f r v z)
    (j : a ∈ f.rows) (p : Blocks x.entry x.terms .damages a) :
    a.id ∈ o.mandatory ∧ o.available=false ∧ o.finding.amount=base x := by
  obtain ⟨_,_,_,_,_,k,_,d,w⟩ := (evaluate_iff ..).mp m
  have no : o.available=false := by
    rw [← Bool.not_eq_true,k]
    exact fun ok => ok.2.2.1 a j p
  rw [d,w,no]
  exact ⟨(reason_iff ..).mpr ⟨a,j,p,rfl⟩,rfl,rfl⟩



theorem ordinary (x f r v z o) (m : o ∈ evaluate x f r v z)
    (ordinaryCase : o.finding.intentionalBranch=false) (scope : x.terms.intent=false)
    (k : x.terms.otherBar=false) (yes : clear f x.entry x.terms .damages=true)
    (small : x.terms.cap<base x) :
    (o.finding.amount=base x ↔ Ban r x.entry x.statute x.terms) ∧
    (o.finding.amount=x.terms.cap ↔ ¬ Ban r x.entry x.statute x.terms) := by
  have clearList := (checks ..).1.mp yes
  rw [← Bool.not_eq_true,veto_iff] at clearList
  have u : ∀ a ∈ f.rows, ¬Blocks x.entry x.terms .damages a :=
    fun a j p => clearList ⟨a,j,p⟩
  obtain ⟨_,_,q,_,low⟩ := reduction _ _ _ _ _ _ m
  rw [ordinaryCase] at q
  by_cases ban : Ban r x.entry x.statute x.terms
  · have eq := (nullity _ _ _ _ _ _ m).2.2 ((nullity _ _ _ _ _ _ m).1.mpr ban)
    simp [ban,eq.2,Nat.ne_of_gt small]
  · have h := q.mpr ⟨⟨ban,k,u,by simp,by simp [Text401,scope]⟩,small⟩
    simp [ban,low h,Nat.ne_of_lt small]




theorem projection (x f r v z) (c : Complete f) :
    (evaluate x f r v z).map Answer.finding =
      Intent.views {x with terms:={x.terms with
        otherBar:=x.terms.otherBar || !clear f x.entry x.terms .damages}} r v z := by
  have h : veto f x.entry x.terms .damages=(!clear f x.entry x.terms .damages) := by
    have j := (checks f x.entry x.terms .damages).1
    cases hc : clear f x.entry x.terms .damages <;>
      cases hv : veto f x.entry x.terms .damages <;> simp [hc,hv] at j ⊢
  rw [evaluate,if_pos ((closed_iff ..).mpr c),List.map_map]
  have idMap : Answer.finding ∘ annotate x f r v = id := rfl
  rw [idMap,List.map_id,prepared,h]

theorem consumerResult (x f r v z o) (h : x.terms.consumer=true)
    (m : o ∈ evaluate x f r v z) :
    (o.reaction=.void ↔ Earlier x.entry x.terms ∧ Lower x.entry x.statute x.terms) ∧
    (Earlier x.entry x.terms → Lower x.entry x.statute x.terms →
      o.available=false ∧ o.finding.amount=base x) := by
  obtain ⟨b,_,n⟩ := nullity _ _ _ _ _ _ m
  have k := b.trans ((ban_iff ..).symm.trans (consumer _ _ _ _ h))
  exact ⟨k,fun p u => n (k.mpr ⟨p,u⟩)⟩



theorem numbered (x f r v z o u n) (m : o ∈ evaluate x f r v z)
    (law : x.statute=some u) (head : u.item=.losses)
    (price : u.upper=some n) (allLoss : u.actualOnly=false)
    (area : Specific x.entry u.area ∨ u.area=.activity x.entry.activity) :
    o.law=min (full x.entry) n ∧
    (o.reaction=.void ↔ Earlier x.entry x.terms ∧ Personal r x.terms ∧
      Specific x.entry u.area ∧ x.terms.cap<n) := by
  have hit : selected x.entry x.statute=some u := by
    refine (match_iff ..).mpr ⟨law,head,?_⟩
    rcases area with (k|b)|a
    · exact Or.inl k
    · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl a)
  obtain ⟨_,_,_,_,l,_⟩ := (evaluate_iff ..).mp m
  constructor
  · simp [l,base,statutory,hit,allLoss,price]
  · rw [(nullity _ _ _ _ _ _ m).1]
    simp [Ban,Lower,law,head,price,and_assoc,and_left_comm,and_comm]



theorem difference (x f v z a b)
    (ha : a ∈ evaluate x f .author v z) (hb : b ∈ evaluate x f .common v z)
    (pa : a.finding.intentionalBranch=false) (pb : b.finding.intentionalBranch=false)
    (scope : x.terms.intent=false) (k : x.terms.otherBar=false)
    (yes : clear f x.entry x.terms .damages=true) (small : x.terms.cap<base x) :
    (a.finding.amount≠b.finding.amount ↔
      Earlier x.entry x.terms ∧ Lower x.entry x.statute x.terms ∧
        x.terms.consumer=false ∧ x.terms.adhesion=true) := by
  obtain ⟨aj,an⟩ := ordinary _ _ _ _ _ _ ha pa scope k yes small
  obtain ⟨bj,bn⟩ := ordinary _ _ _ _ _ _ hb pb scope k yes small
  rw [← readings,← Bool.not_eq_true,ban_iff,ban_iff]
  have inc : Ban .common x.entry x.statute x.terms → Ban .author x.entry x.statute x.terms := by
    rintro ⟨e,u,g⟩
    exact ⟨e,u,Or.inl (by simpa [Personal] using g)⟩
  constructor
  · intro diff
    constructor
    · by_cases h : Ban .author x.entry x.statute x.terms
      · exact h
      · exact False.elim (diff ((an.mpr h).trans (bn.mpr (mt inc h)).symm))
    · exact fun p => diff ((aj.mpr (inc p)).trans (bj.mpr p).symm)
  · rintro ⟨h,g⟩
    rw [aj.mpr h,bn.mpr g]
    exact Nat.ne_of_gt small
end Dogma.Redress.Cap.Agreement
