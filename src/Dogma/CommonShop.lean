import Dogma.CommonRestraint
set_option autoImplicit false
namespace Dogma.CommonFrame

theorem sameOrder (es : List (Item Shop.Opening)) :
    Trace.ordered (es.map shopAct) = Trace.ordered es := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have h : (es.map shopAct).all (fun b => (shopAct a).uid != b.uid &&
        (shopAct a).time.earlier b.time) = es.all (fun b => a.uid != b.uid &&
          a.time.earlier b.time) := by
      clear ih
      induction es with
      | nil => rfl
      | cons b es ih => simp only [List.map_cons,List.all_cons,ih]; rfl
    simp only [List.map_cons,Trace.ordered,ih,h]

theorem distinctShop (t : Shop.Terms) :
    describes (store t) (Shop.restraint t).answer=true ↔ t.operator≠t.incumbent := by
  simp [describes,Plural.wellFormed,Many.distinct,relative,
    Parties.Side.ids,Parties.Side.member,Shop.restraint,Bond.answer,store,along,
    Plural.File.route,Bond.matches]
  exact ne_comm

theorem retail (r : Shop.Record) :
    restraint (store r.terms) (Shop.restraint r.terms).answer (district r) =
    if Shop.valid r then some (Shop.assessment r) else none := by
  rw [restraint,sameObservation]
  have m : (store r.terms).mode=.abstain := rfl
  simp only [Shop.valid,m,beq_self_eq_true,Bool.and_true,Bool.and_eq_true,distinctShop,
    bne_iff_ne,decide_eq_true_eq,district,sameOrder]

theorem allShops (r : Shop.Record) (g : Ground) (s) :
    restraint (based (store r.terms) g) (Shop.restraint r.terms).answer (district r)=some s ↔
    Shop.valid r=true ∧ Shop.Correct r s := by
  rw [independent,retail,← Shop.assessment_iff]
  cases Shop.valid r <;> simp

end Dogma.CommonFrame
