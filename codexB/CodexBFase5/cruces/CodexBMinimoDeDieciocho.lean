import CodexBBastanDieciocho
import CodexBDieciochoCasos
import CodexBRestriccionDeColor

/- Codex B · Óptimo absoluto en número de padres que autorizan
   la fecha 45. La cota inferior admite reglas arbitrarias por
   viajero, con omisiones de fechas y sin periodicidad. -/
namespace CodexBMinimoDeDieciocho
open Salidas (T iterar sumar)
open CodexBTestigosDeDieciocho (color fila)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedConRelevos (Regla grupo)
open CodexBCorteConRegla (corte conserva)
open CodexBTarjetas45 (padres cantidad)
open CodexBBastanDieciocho (red basta padres_activos)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] T iterar QuinceMenos.pendientes fila padres

def exacta (L : Regla) := ∀ x y, viajero x → viajero y → (grupo L x y ↔ Identicos x y)
def plazo (L : Regla) := ∀ w, viajero w → ∀ i, L w i → i≤45
def activos (L : Regla) (s : Finset ℕ) := ∀ w, viajero w → L w 45 → w%589824∈s

variable {L : Regla} {k n : ℕ} {s : Finset ℕ}

theorem obliga (t : plazo L) (a : exacta L) (b : k<18) :
    ∃ w, viajero w ∧ L w 45 ∧ color (w%589824)=k := by
  obtain ⟨p,q,e,f,u,v⟩ := CodexBRestriccionDeColor.datos (CodexBDieciochoCasos.todas b)
  have g : grupo L (fila k).a (fila k).b := by
    apply (a _ _ p q).mpr
    apply (CodexBIdentidad.shortcut _ _).mpr
    exact ⟨44+1,(fila k).j,by rw [sumar,e,iterar,iterar,f]⟩
  by_contra h
  have c : corte L (fila k).z := by
    intro w r i j d l
    have top := t _ r _ j
    by_contra! o
    have z := v _ r d (by omega) l
    rw [show i=45 by omega] at j
    exact h ⟨w,r,j,z.2⟩
  obtain ⟨_,i,l⟩ := (conserva c g).mp ⟨p,44,e⟩
  exact u i l

theorem minimo (t : plazo L) (a : exacta L) (h : activos L s) : 18≤s.card := by
  have b : Finset.range 18 ⊆ s.image color := by
    intro k v
    obtain ⟨w,p,g,c⟩ := obliga t a (Finset.mem_range.mp v)
    exact Finset.mem_image.mpr ⟨_,h _ p g,c⟩
  have f := (Finset.card_le_card b).trans Finset.card_image_le
  rwa [Finset.card_range] at f

theorem alcanza : plazo red ∧ exacta red ∧ activos red padres.toFinset ∧
    padres.toFinset.card=18 := by
  refine ⟨?_,fun _ _=>basta,?_,?_⟩
  · intro w _ i u
    rcases u with l|⟨l,_⟩ <;> omega
  · intro w _ h
    exact List.mem_toFinset.mpr (padres_activos h)
  rw [List.toFinset_card_of_nodup cantidad.2,cantidad.1]

theorem optimo :
    (∃ L s, plazo L ∧ exacta L ∧ activos L s ∧ s.card≤ n) ↔ 18≤ n := by
  constructor
  · rintro ⟨L,s,t,a,h,b⟩
    exact (minimo t a h).trans b
  intro l
  obtain ⟨t,a,h,b⟩ := alcanza
  exact ⟨red,_,t,a,h,b.trans_le l⟩

end CodexBMinimoDeDieciocho
#print axioms CodexBMinimoDeDieciocho.obliga
#print axioms CodexBMinimoDeDieciocho.minimo
#print axioms CodexBMinimoDeDieciocho.alcanza
#print axioms CodexBMinimoDeDieciocho.optimo
