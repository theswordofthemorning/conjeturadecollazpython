import CodexBCuantasClases
import CodexBReservaMinima

/- Codex B · El déficit de permisos de fecha 45 es una cota
   inferior del número de componentes distintas. Se permiten
   caminos que abandonan el intervalo y vuelven a entrar. -/
namespace CodexBComponentesYCoste
open CodexBEncuentroDieciseis (viajero grande)
open CodexBRedConRelevos (Regla grupo)
open CodexBPermiso45 (regla respalda bloqueado termina conserva)
open CodexBMinimoDeDieciocho (plazo exacta)
open CodexBReservaMinima (reserva llegada pagos paga ultimo una_vez)
open Finset
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar QuinceMenos.pendientes
variable {L K : Regla} {N k x y : ℕ} {s : Finset ℕ}

def representa (L : Regla) (x : ℕ) :=
  viajero x ∧ ∀ y, viajero y → grupo L x y → x≤y
noncomputable def minimos (L : Regla) (N : ℕ) := (range N).filter (representa L)
noncomputable def C (L : Regla) (N : ℕ) := #(minimos L N)
def fin (L : Regla) := regla (paga L)

theorem menor (L : Regla) (p : viajero x) :
    ∃ y, y≤x ∧ grupo L x y ∧ representa L y := by
  have a : ∃ y, viajero y ∧ grupo L x y := ⟨_,p,.refl _⟩
  obtain ⟨q,g⟩ := Nat.find_spec a
  exact ⟨_,Nat.find_min' a ⟨p,.refl _⟩,g,q,
    fun y b e=>Nat.find_min' a ⟨b,.trans _ _ _ g e⟩⟩

theorem diferentes (p : representa L x) (q : representa L y) (g : grupo L x y) : x=y :=
  le_antisymm (p.2 _ q.1 g) (q.2 _ p.1 (.symm _ _ g))

theorem caben (u : ∀ w∈s, viajero w ∧ w<N)
    (v : ∀ w∈s, ∀ y∈s, grupo L w y → w=y) : #s≤C L N := by
  have a (w : s) : ∃ y : minimos L N, grupo L w.val y.val := by
    obtain ⟨p,b⟩ := u _ w.property
    obtain ⟨z,l,g,m⟩ := menor L p
    exact ⟨⟨z,mem_filter.mpr ⟨mem_range.mpr (l.trans_lt b),m⟩⟩,g⟩
  choose f h using a
  have e : Function.Injective f := by
    intro w y t
    have p := h w
    rw [t] at p
    exact Subtype.ext (v _ w.property _ y.property (.trans _ _ _ p (.symm _ _ (h y))))
  exact card_le_card_of_injective e

theorem exactas (h : exacta L) (a : 2^(26*k)≤N) : C L N*2^k≤13*N := by
  apply CodexBCuantasClases.cuenta _ _ a
  · constructor
    · intro x v
      exact lt_of_lt_of_le (by decide) (grande (mem_filter.mp v).2.1)
    intro x v y u e
    have p := (mem_filter.mp v).2
    have q := (mem_filter.mp u).2
    exact diferentes p q ((h _ _ p.1 q.1).mpr e)
  exact fun _ v=>mem_range.mp (mem_filter.mp v).1

theorem amplia (t : plazo L) (g : grupo L x y) : grupo (fin L) x y := by
  have f : ∀ w, viajero w → ∀ i, L w i → fin L w i := by
    intro w a i b
    rcases le_or_gt i 44 with l|l
    · exact Or.inl l
    have u := t _ a _ b
    exact Or.inr ⟨by omega,by rwa [paga,←show i=45 by omega]⟩
  induction g with
  | rel _ _ u =>
    obtain ⟨b,c,i,j,d,e,s⟩ := u
    exact .rel _ _ ⟨b,c,i,j,f _ b i d,f _ c j e,s⟩
  | refl => exact .refl _
  | symm _ _ _ b => exact .symm _ _ b
  | trans _ _ _ _ _ b c => exact .trans _ _ _ b c

theorem omite (t : plazo L) (p : reserva x) (q : reserva y)
    (a : ¬respalda (paga L) (llegada x)) (b : ¬respalda (paga L) (llegada y))
    (g : grupo L x y) : x=y := by
  have w := termina (P:=paga L) (z:=llegada x) ⟨p.2,a⟩
    (CodexBReservaMinima.viaja_reserva p) rfl
  have v := termina (P:=paga L) (z:=llegada y) ⟨q.2,b⟩
    (CodexBReservaMinima.viaja_reserva q) rfl
  have f := (CodexBRedPorPrimerCorte.grupo w).mp (conserva (amplia t g))
  exact una_vez p q (CodexBRedPorPrimerCorte.unica f v)

theorem coste (t : plazo L) (N : ℕ) :
    #(pagos reserva N) ≤ #(pagos (paga L) N) + C L N := by
  let p := fun x=>respalda (paga L) (llegada x)
  let s := (pagos reserva N).filter p
  have u : s.image llegada ⊆ (pagos (paga L) N).image llegada := by
    intro z h
    obtain ⟨w,a,rfl⟩ := mem_image.mp h
    obtain ⟨b,v,q,d,e⟩ := mem_filter.mp a
    obtain ⟨l,_,r⟩ := mem_filter.mp b
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_range.mpr
      ((ultimo r q e).trans_lt (mem_range.mp l)),q,d⟩,e⟩
  have b : #s≤#(pagos (paga L) N) := by
    have g : Set.InjOn llegada s := by
      intro w h v a e
      exact una_vez (mem_filter.mp (mem_filter.mp h).1).2.2
        (mem_filter.mp (mem_filter.mp a).1).2.2 e
    rw [←card_image_of_injOn g]
    exact (card_le_card u).trans card_image_le
  rw [←card_filter_add_card_filter_not p]
  apply Nat.add_le_add b
  apply caben
  · intro w a
    obtain ⟨g,q,_⟩ := mem_filter.mp (mem_filter.mp a).1
    exact ⟨q,mem_range.mp g⟩
  intro w a y f
  obtain ⟨q,d⟩ := mem_filter.mp a
  obtain ⟨r,e⟩ := mem_filter.mp f
  exact omite t (mem_filter.mp q).2.2 (mem_filter.mp r).2.2 d e

theorem sin_restriccion (t : plazo L) (h : exacta L) (a : 2^(26*k)≤N) :
    #(pagos reserva N)*2^k ≤ #(pagos (paga L) N)*2^k + 13*N := by
  apply (Nat.mul_le_mul_right _ (coste t N)).trans
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (exactas h a) _

end CodexBComponentesYCoste
#print axioms CodexBComponentesYCoste.caben
#print axioms CodexBComponentesYCoste.exactas
#print axioms CodexBComponentesYCoste.omite
#print axioms CodexBComponentesYCoste.coste
#print axioms CodexBComponentesYCoste.sin_restriccion
