import Dogma.PendingPortion

set_option autoImplicit false
namespace Dogma.PendingPortion

open Optional Optional.Time Optional.Demand Optional.Filing
open Optional.Filing.Nominal.Presentation
open Series (size)



def Quantity (f : File) (b : Tender) (n : Nat) :=
  (Taken f b ∧ n = size b) ∨ (b.acceptance = none ∧ n = 0)

def Final (f : File) (b q : Tender) (a : Account) :=
  ∃ n m, Quantity f b n ∧ Quantity f q m ∧ Balances (face f) (n+m) a

private theorem post_iff (f xs q a) :
    Series.posting f xs q = some a ↔
      ∃ m, Quantity f q m ∧ Balances (face f) (Series.paid xs + m) a := by
  rw [Series.posting_iff]
  simp only [Quantity,← settle_iff,Series.Posts,face]
  constructor
  · rintro (⟨t,rfl⟩|⟨k,rfl⟩)
    · exact ⟨_,.inl ⟨t,rfl⟩,rfl⟩
    · exact ⟨_,.inr ⟨k,rfl⟩,rfl⟩
  · rintro ⟨m,(⟨t,rfl⟩|⟨k,rfl⟩),rfl⟩
    · exact .inl ⟨t,rfl⟩
    · exact .inr ⟨k,rfl⟩

theorem total_iff (f b q a) : total f b q = some a ↔ Final f b q a := by
  have z : b.acceptance.isNone = true ↔ b.acceptance = none := by cases b.acceptance <;> simp
  by_cases t : Taken f b
  · have ne : b.acceptance ≠ none := by
      obtain ⟨e,k,_⟩ := t
      simp [k]
    rw [total,if_pos ((took_iff ..).mpr t),post_iff]
    simp only [Final,Quantity,t,ne,false_and,or_false,true_and,Series.paid,Nat.add_zero,
      exists_and_left,exists_eq_left]
  · by_cases k : b.acceptance = none
    · rw [total,if_neg (mt (took_iff ..).mp t),if_pos (z.mpr k),post_iff]
      simp [Final,Quantity,t,k,Series.paid,exists_and_left]
    · rw [total,if_neg (mt (took_iff ..).mp t),if_neg (mt z.mp k)]
      simp [Final,Quantity,t,k]




def Duty (r : Rule) (f : File) (s : Step) (reason : Prop) (v : Verdict) :=
  (v = .yes ↔ Window r f.i s ∧ reason) ∧
  (v = .priority ↔ (¬ Obstacle r f.i s Demand.Before ∧ Obstacle r f.i s Eq) ∧ reason)

def Ground (u : Series.Unit) (f : File) (q : Tender) (a : Account) :=
  Instalments.Due f.parts (debt f) q.offer ∨
    u = .residual ∧ size q = a.openAmount



structure Result (u : Series.Unit) (r : Rule) (f : File) (b q : Tender) (y : Report) : Prop where
  chooser : y.chooser = f.i.a.d
  first : Duty r f b.start (Instalments.Due f.parts (debt f) b.offer) y.firstDuty
  received : y.firstTaken = true ↔ Taken f b
  second : Duty r f b.start (Ground u f q y.atOffer) y.secondDuty
  receivedNext : y.secondTaken = true ↔ Taken f q
  final : ∀ a, y.balance = some a ↔ Final f b q a

def Opening (o : Turn) (f : File) (b q : Tender) (a : Account) :=
  (Prior o f b q ∧ Balances (face f) (size b) a) ∨
  (¬ Prior o f b q ∧ Balances (face f) 0 a)

theorem opening_iff (o f b q a) :
    settle (face f) (Series.paid (previous o f b q)) = a ↔ Opening o f b q a := by
  unfold previous
  by_cases h : Prior o f b q <;> simp [Opening,prior_iff,h,Series.paid,settle_iff]

theorem before_le (o f b q) : Series.paid (previous o f b q) ≤ size b := by
  unfold previous
  split <;> simp [Series.paid]

theorem second_iff {f b q} (p : PairOK f b q) (o u) :
    Series.allows u f (previous o f b q) q = true ↔
      Ground u f q (settle (face f) (Series.paid (previous o f b q))) := by
  rw [Series.allows_iff,Series.Required,Ground]
  have n := before_le o f b q
  have k := p.limit
  have e : Series.paid (previous o f b q) + size q = face f ↔
      size q = face f - Series.paid (previous o f b q) := by omega
  exact or_congr Iff.rfl (and_congr Iff.rfl e)

theorem verified {f b q} (p : PairOK f b q) (o u r) :
    Result u r f b q (report o u r f b q) := by
  refine ⟨((optional_iff ..).mp p.found.1.1).2.2.2.2.1,?_,took_iff ..,?_,
    took_iff ..,total_iff f b q⟩
  · simp only [report,Duty,Filing.due_iff r f b p.head,Filing.due_priority r f b p.head,
      Meets,p.left.1,true_and,and_assoc,and_comm,and_left_comm]
  · simp only [report,Duty,restrict_yes,restrict_priority,right_iff,right_priority,
      second_iff p,p.left.1.1,true_and,and_self]

theorem Duty.unique {r f s g x y} (h : Duty r f s g x) (k : Duty r f s g y) : x = y := by
  have hx := h.1.trans k.1.symm
  have hy := h.2.trans k.2.symm
  cases x <;> cases y <;> simp_all

theorem Result.unique {u r f b q x y} (h : Result u r f b q x) (k : Result u r f b q y)
    (same : x.atOffer = y.atOffer) : x = y := by
  have c := h.chooser.trans k.chooser.symm
  have l := h.first.unique k.first
  have a := Bool.eq_iff_iff.mpr (h.received.trans k.received.symm)
  have d := h.second
  rw [same] at d
  have v := d.unique k.second
  have z := Bool.eq_iff_iff.mpr (h.receivedNext.trans k.receivedNext.symm)
  have w : x.balance = y.balance := by
    have i (t) := (h.final t).trans (k.final t).symm
    cases n : x.balance with
    | some t => exact ((i t).mp n).symm
    | none =>
      cases m : y.balance with
      | none => rfl
      | some t => rw [(i t).mpr m] at n; contradiction
  cases x
  cases y
  exact Report.mk.injEq .. |>.mpr ⟨c,l,a,same,v,z,w⟩


theorem read_iff (o u r f q y) : read o u r f q = some y ↔
    ∃ b, PairOK f b q ∧ Opening o f b q y.atOffer ∧ Result u r f b q y := by
  constructor
  · intro h
    obtain ⟨b,p⟩ := (available ..).mp ⟨_,h⟩
    obtain ⟨_,rfl⟩ := (read_eq _ _ _ _ _ _ _ p.head).mp h
    exact ⟨b,p,(opening_iff ..).mp rfl,verified p o u r⟩
  · rintro ⟨b,p,d,k⟩
    exact (read_eq _ _ _ _ _ _ _ p.head).mpr
      ⟨p,(verified p o u r).unique k ((opening_iff ..).mpr d)⟩


def outcomes (u : Series.Unit) (r : Rule) (f : File) (q : Tender) : List Report :=
  let x := read .receiptFirst u r f q
  let y := read .offerFirst u r f q
  if x = y then x.toList else x.toList ++ y.toList

theorem member (u r f q y) : y ∈ outcomes u r f q ↔
    read .receiptFirst u r f q = some y ∨ read .offerFirst u r f q = some y := by
  have t (z : Option Report) : y ∈ z.toList ↔ z = some y := by cases z <;> simp [eq_comm]
  unfold outcomes
  dsimp only
  split <;> simp_all only [Joint.append,t,or_self]



def Permitted (f : File) (b q : Tender) (a : Account) :=
  (Taken f b ∧ (∃ e, b.acceptance = some e ∧ e.time.through q.offer.time = true) ∧
    Balances (face f) (size b) a) ∨
  (¬ (Taken f b ∧ Series.Before b q.offer.time) ∧ Balances (face f) 0 a)

theorem permitted_iff (f b q a) : Permitted f b q a ↔
    Opening .receiptFirst f b q a ∨ Opening .offerFirst f b q a := by
  have both : (∃ e, b.acceptance = some e ∧ e.time.through q.offer.time = true) ↔
      Series.Before b q.offer.time ∨ Coincides b q := by
    cases h : b.acceptance <;> simp [Series.Before,Coincides,h,Moment.through,or_comm]
  simp only [Permitted,both,Opening,Prior,(show Turn.offerFirst ≠ Turn.receiptFirst by decide),false_and,or_false,true_and]
  constructor
  · rintro (⟨t,d,z⟩|⟨n,z⟩)
    · exact .inl (.inl ⟨⟨t,d⟩,z⟩)
    · exact .inr (.inr ⟨n,z⟩)
  · rintro ((⟨⟨t,d⟩,z⟩|⟨n,z⟩)|(⟨⟨t,d⟩,z⟩|⟨n,z⟩))
    · exact .inl ⟨t,d,z⟩
    · exact .inr ⟨fun k => n ⟨k.1,.inl k.2⟩,z⟩
    · exact .inl ⟨t,.inl d,z⟩
    · exact .inr ⟨n,z⟩



theorem outcomes_iff (u r f q y) : y ∈ outcomes u r f q ↔
    ∃ b, PairOK f b q ∧ Permitted f b q y.atOffer ∧ Result u r f b q y := by
  simp only [member,read_iff,permitted_iff]
  constructor
  · rintro (⟨b,p,d,k⟩|⟨b,p,d,k⟩)
    · exact ⟨b,p,.inl d,k⟩
    · exact ⟨b,p,.inr d,k⟩
  · rintro ⟨b,p,d|d,k⟩
    · exact .inl ⟨b,p,d,k⟩
    · exact .inr ⟨b,p,d,k⟩

end Dogma.PendingPortion
