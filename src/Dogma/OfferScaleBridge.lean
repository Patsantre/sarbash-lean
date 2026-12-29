import Dogma.OfferScale



set_option autoImplicit false

namespace Dogma.OfferScale

private theorem prior (ps : List (Item Delivery)) (e : Item Delivery)
    (h : Trace.Admissible (ps ++ [e])) :
    Trace.Admissible ps ∧ ∀ p ∈ ps, p.uid ≠ e.uid ∧ p.time.earlier e.time = true := by
  induction ps with
  | nil => exact ⟨.nil,fun _ m => by cases m⟩
  | cons a ps ih =>
    cases h with
    | cons _ _ tail sep =>
      obtain ⟨t,u⟩ := ih tail
      refine ⟨.cons _ _ t (fun b m => sep b (Joint.append.mpr (.inl m))), ?_⟩
      intro p m
      rcases List.mem_cons.mp m with rfl | m
      · rw [Moment.before_iff]
        exact sep e (Joint.append.mpr (.inr (.head _)))
      exact u p m

private theorem stable (b : Bond) (a t : Moment) (atCut : a.through t = true)
    (ps : List (Item Delivery)) (seen : ∀ p ∈ ps, p.time.earlier a = true) :
    volume b t ps = volume b a ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have earlier := seen p (.head _)
    have both : p.time.through t = true ∧ p.time.through a = true := by
      simp only [Moment.through_iff, Moment.before_iff] at *
      omega
    simp only [volume, both.1, both.2, ih (fun e m => seen e (.tail _ m))]



theorem outstanding {x : Input} (h : History x) (w : Whole x) :
    DefaultTime.Open (scene x) ∧
    (balance x.debt x.cut x.paid).openAmount = x.offer.act.what.units := by
  obtain ⟨_,_,_,_,time,order,_⟩ := h
  obtain ⟨_,_,_,_,_,pos,⟨n,got,amount⟩,_⟩ := w
  obtain ⟨admissible,all⟩ := prior _ _ order
  have eq := (stable x.debt _ _ time x.paid (fun e m => (all e m).2)).trans
    ((received_iff ..).mpr got)
  refine ⟨⟨admissible,n,(received_iff ..).mp eq,by change n < x.debt.units; omega⟩,?_⟩
  simp only [balance, settle, eq, amount]



theorem facts_iff (x : Input) :
    (run x).late = .yes ↔
      History x ∧ Whole x ∧ Quality.Sample.Linked x.offer (asOf x) x.sample ∧
      x.minimum ≤ x.sample.what.reading ∧ Authorized x.debt x.mandates x.offer.act ∧
      Refused x ∧ x.ready = true := by
  rw [late_iff]
  constructor
  · rintro ⟨⟨h,a,w,s⟩,r,g,_⟩
    exact ⟨h,w,s.1,s.2,a,r,g⟩
  rintro ⟨h,w,l,m,a,r,g⟩
  exact ⟨⟨h,a,w,l,m⟩,r,g,(outstanding h w).1⟩



theorem direct_violation {x : Input} (h : History x)
    (self : x.offer.act.what.recipient = x.debt.creditor) :
    DefaultTime.Violation (scene x) (block x) ↔ x.offer.received = false ∧ Whole x := by
  obtain ⟨_,_,_,day,_,order,_⟩ := h
  have id : DefaultTime.identified (scene x) (block x) := by
    intro p m
    obtain ⟨uid,before⟩ := (prior _ _ order).2 p m
    refine ⟨uid,?_⟩
    intro eq
    rw [eq, Moment.before_iff] at before
    omega
  have same : terms x = ⟨rest x, x.reply.time, x.places⟩ := by
    simp [terms, Recipient.towards, recipients, file, self, rest, DefaultTime.remaining, scene]
  have link : Whole x ↔ Quality.Exact .alternative ⟨rest x, x.reply.time, x.places⟩ x.offer := by
    rw [← whole_iff, ← same, ← Quality.conformity_iff]
    rfl
  rw [DefaultTime.Violation, and_iff_right id, link]
  change DefaultTime.Breach (rest x) x.places (block x) ↔ _
  simp [DefaultTime.Breach, block, day]

theorem direct_iff (x : Input) (self : x.offer.act.what.recipient = x.debt.creditor) :
    (run x).late = .yes ↔ History x ∧ SameReply x ∧ Measured x ∧
      DefaultTime.creditorLate (scene x) = true := by
  rw [late_iff, DefaultTime.creditor_iff]
  constructor
  · rintro ⟨⟨h,_,w,m⟩,⟨yes,ans,n,c⟩,ready,op⟩
    exact ⟨h,ans,m,op,ready,block x,by simp [scene,yes],c,(direct_violation h self).mpr ⟨n,w⟩⟩
  rintro ⟨h,ans,m,op,ready,p,mem,c,v⟩
  have pair : x.reply.what.refused = true ∧ p = block x := by
    cases k : x.reply.what.refused <;> simp [scene,k] at mem ⊢
    exact mem
  obtain ⟨yes,rfl⟩ := pair
  obtain ⟨n,w⟩ := (direct_violation h self).mp v
  exact ⟨⟨h,.inl self,w,m⟩,⟨yes,ans,n,c⟩,ready,op⟩



def Reading (x : Input) : Evidence → Prop
  | .yes => Measured x
  | .no => Quality.Sample.Linked x.offer (asOf x) x.sample ∧
      x.sample.what.reading < x.minimum ∧ Alternative (standard x) x.minimum x.options
  | .unknown => ¬ Quality.Sample.Linked x.offer (asOf x) x.sample ∨
      (x.sample.what.reading < x.minimum ∧ ¬ Alternative (standard x) x.minimum x.options)
  | .conflict => False

theorem reading_iff (x : Input) (z : Evidence) : (run x).quality = z ↔ Reading x z := by
  cases z with
  | yes => exact quality_iff x
  | no => exact quality_no_iff (standard x) x.minimum x.options x.offer (asOf x) x.sample
  | unknown => exact quality_unknown_iff (standard x) x.minimum x.options x.offer (asOf x) x.sample
  | conflict =>
    exact iff_false_intro (quality_ne_conflict (standard x) x.minimum x.options
      x.offer (asOf x) x.sample)


def path (x : Input) :=
  let r := run x
  (r.quality,r.authorized,r.proper,r.refused,r.late,r.remaining)

theorem proposal {x : Input} (h : History x) (w : Whole x) :
    (run x).proper = if (run x).authorized then (run x).quality else .no := by
  have fields := (whole_iff x).mpr w
  simp only [Quality.Report.conforms, Bool.and_eq_true, beq_iff_eq] at fields
  obtain ⟨⟨⟨p,a⟩,t⟩,s⟩ := fields
  change assess (history x && (run x).authorized) (run x).inspection (run x).quality = _
  cases (run x).authorized <;> simp [assess,(history_iff x).mpr h,p,a,t,s]

theorem decision {x : Input} (h : History x) (w : Whole x) :
    (run x).late = if (run x).refused && x.ready then (run x).proper else .no := by
  have op := (DefaultTime.open_iff _).mpr (outstanding h w).1
  change (if ground x then (run x).proper else Evidence.no) =
    (if refusal x && x.ready then (run x).proper else .no)
  simp only [ground,op,Bool.and_true]



theorem path_iff {x : Input} (h : History x) (w : Whole x) (q a p r z k) :
    path x = (q,a,p,r,z,k) ↔
      Reading x q ∧ (a = true ↔ Authorized x.debt x.mandates x.offer.act) ∧
      p = (if a then q else .no) ∧ (r = true ↔ Refused x) ∧
      z = (if r && x.ready then p else .no) ∧ k = x.offer.act.what.units := by
  have qty : (run x).remaining = x.offer.act.what.units := by
    obtain ⟨_,_,_,_,_,_,⟨n,paid,same⟩,_⟩ := w
    exact (balance_iff x _).mpr ⟨n,paid,same.symm⟩
  rw [← reading_iff, ← recipient_iff, ← refusal_iff, ← Bool.eq_iff_iff, ← Bool.eq_iff_iff]
  simp only [path, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,proposal h w,rfl,decision h w,qty⟩
  rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,proposal h w,rfl,by rw [decision h w,proposal h w],qty⟩



theorem scale_iff {x : Input} (h : History x) (w : Whole x)
    (r : Refused x) (g : x.ready = true) (z : Evidence) :
    (run x).late = z ↔
      (Authorized x.debt x.mandates x.offer.act ∧ Reading x z) ∨
      (¬ Authorized x.debt x.mandates x.offer.act ∧ z = .no) := by
  rw [decision h w, (refusal_iff _).mpr r, g, proposal h w, ← recipient_iff, ← reading_iff]
  cases (run x).authorized <;> simp [eq_comm]

end Dogma.OfferScale
