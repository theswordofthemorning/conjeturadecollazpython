import CodexBMayorPorPunto
import CodexBPermisosLocales

/- Codex B · Sólo se conserva el mayor viajero por punto crítico.
   En cada tramo inicial se paga el mínimo de fechas 45 entre todas
   las reglas exactas con rechazo certificable por congruencia. -/
namespace CodexBReservaMinima
open Salidas (iterar)
open Finset
open CodexBEncuentroDieciseis (viajero)
open CodexBRedConRelevos (Regla grupo misma compara)
open CodexBPermiso45
open CodexBPermisosLocales (localmente criterio)
open CodexBMinimoDeDieciocho (exacta plazo activos)
open CodexBCortesCriticos (critico origen)
open CodexBBastanDieciocho (elegida padres_activos)
open CodexBTarjetas45 (viaja padres finales)
open CodexBMayorPorPunto (ficha mayor)
open scoped Classical
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes finales padres

def reserva (w : ℕ) := elegida w ∧ critico (iterar 44 w)
noncomputable def pagos (P : Permiso) (N : ℕ) := (range N).filter (fun w=>viajero w ∧ P w)
def paga (L : Regla) (w : ℕ) := L w 45
def llegada := iterar 44

variable {P : Permiso} {w v z N : ℕ} {L : Regla}

theorem viaja_reserva (h : reserva w) : viajero w := by
  obtain ⟨⟨a,f,n,rfl⟩,_⟩ := h
  exact viaja (ficha f) n

theorem cubre : suficiente reserva := by
  intro z c
  obtain ⟨a,f,n,e⟩ := origen c
  exact ⟨_,viaja (ficha f) n,⟨⟨a,f,n,rfl⟩,by rwa [e]⟩,e⟩

theorem red : exacta (regla reserva) := basta cubre

theorem dieciocho : activos (regla reserva) padres.toFinset := by
  intro w _ h
  rcases h with u|⟨_,a,_⟩
  · omega
  exact List.mem_toFinset.mpr (padres_activos (Or.inr ⟨rfl,a⟩))

theorem ultimo (h : reserva w) (p : viajero v) (e : llegada v=llegada w) : v≤w := by
  obtain ⟨⟨a,f,n,rfl⟩,_⟩ := h
  exact mayor f p e

theorem una_vez (h : reserva w) (g : reserva v) (e : llegada w=llegada v) : w=v :=
  le_antisymm (ultimo g (viaja_reserva h) e) (ultimo h (viaja_reserva g) e.symm)

theorem cuenta (c : suficiente P) (N : ℕ) :
    (pagos reserva N).card≤(pagos P N).card := by
  have u : (pagos reserva N).image llegada ⊆ (pagos P N).image llegada := by
    intro z h
    obtain ⟨w,a,rfl⟩ := mem_image.mp h
    obtain ⟨l,_,b⟩ := mem_filter.mp a
    obtain ⟨v,p,d,e⟩ := c _ b.2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_range.mpr
      ((ultimo b p e).trans_lt (mem_range.mp l)),p,d⟩,e⟩
  have g : Set.InjOn llegada (pagos reserva N) := by
    intro w h v a e
    exact una_vez (mem_filter.mp h).2.2 (mem_filter.mp a).2.2 e
  rw [←card_image_of_injOn g]
  exact (card_le_card u).trans card_image_le

theorem amplia (t : plazo L) (h : exacta L) : exacta (regla (paga L)) := by
  intro x y p q
  refine ⟨misma,fun g=>?_⟩
  have f : ∀ w, viajero w → ∀ i, L w i → regla (paga L) w i := by
    intro w a i b
    rcases le_or_gt i 44 with l|l
    · exact Or.inl l
    have u := t _ a _ b
    exact Or.inr ⟨by omega,by rwa [paga,←show i=45 by omega]⟩
  have a := (h x y p q).mpr g
  clear p q g
  induction a with
  | rel _ _ u =>
    obtain ⟨b,c,i,j,d,e,s⟩ := u
    exact .rel _ _ ⟨b,c,i,j,f _ b i d,f _ c j e,s⟩
  | refl => exact .refl _
  | symm _ _ _ b => exact .symm _ _ b
  | trans _ _ _ _ _ b c => exact .trans _ _ _ b c

theorem minimo (t : plazo L) (h : exacta L) (a : localmente (paga L)) (N : ℕ) :
    (pagos reserva N).card≤(pagos (paga L) N).card :=
  cuenta ((criterio a).mp (amplia t h)) N

theorem separa (P : Permiso) (N : ℕ) :
    (pagos P (N+1)).card=(pagos P N).card+if viajero N ∧ P N then 1 else 0 := by
  have a : N∉pagos P N := by simp [pagos]
  rw [pagos,range_add_one,filter_insert]
  split
  · exact card_insert_of_notMem a
  rw [Nat.add_zero]
  rfl

theorem unica (h : ∀ n, (pagos reserva n).card=(pagos P n).card) (p : viajero w) :
    reserva w ↔ P w := by
  have b := h (w+1)
  rw [separa,separa,h w] at b
  by_cases a : reserva w <;> by_cases e : P w <;> simp [p,a,e] at b ⊢

end CodexBReservaMinima
#print axioms CodexBReservaMinima.red
#print axioms CodexBReservaMinima.dieciocho
#print axioms CodexBReservaMinima.una_vez
#print axioms CodexBReservaMinima.cuenta
#print axioms CodexBReservaMinima.amplia
#print axioms CodexBReservaMinima.minimo
#print axioms CodexBReservaMinima.unica
