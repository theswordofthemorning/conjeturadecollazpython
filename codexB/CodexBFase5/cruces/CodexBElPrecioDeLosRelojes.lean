import CodexBAlfabetoOptimoPorBloque

/- Codex B · R260. El precio exacto se conserva incluso
   cuando sólo se piden los dos relojes por enlace.
   Dos lecturas sucesivas de los relojes dan la letra
   de la segunda posición. -/
namespace CodexBElPrecioDeLosRelojes
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee fila Letra Fila tabla tipo de_sitio)
open CodexBOchoFilas (U largo impares)
open CodexBRetornoDeLetras (sitio datos)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBUltimoTipoSuficiente (Filas primera corta)
open CodexBAlfabetoOptimoPorBloque (Mismas Vale ValeTodo emite necesario suficiente)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {b a d x y q i : ℕ} {g : ℕ → Fin q}
set_option maxHeartbeats 1650000

def par (x : ℕ) := (largo x,impares x)
def Par (f : Fila) := ((tabla f).pasos,(tabla f).unos)
def Relojes (b : ℕ) (g : ℕ → Fin q) (a d : ℕ) :=
  ∀ ⦃x y⦄, Sitio x → Sitio y → Mismas b g x y d →
    ∀ i<b, par (U^[i] (U^[a] x))=par (U^[i] (U^[a] y))

theorem tabla1 : ∀ f v : Fila, Par f=Par v → (tabla f).fin=(tabla v).fin := by
  decide +kernel

theorem tabla2 : ∀ f v : Fila, Par f=Par v → tipo (tabla f).letra=tipo (tabla v).letra →
    (tabla f).letra=(tabla v).letra := by decide +kernel

theorem siguiente (p : Sitio x) (r : Sitio y) (t : par x=par y) (s : par (U x)=par (U y)) :
    lee (U x)=lee (U y) := by
  have h := tabla1 (fila x) (fila y) t
  rw [(datos p).2,(datos r).2] at h
  rw [←(datos (sitio p)).1,←(datos (sitio r)).1] at h ⊢
  exact tabla2 _ _ s h

theorem para_filas (p : Sitio x) (r : Sitio y) (t : Filas x y b) :
    ∀ j<b, par (U^[j] x)=par (U^[j] y) := by
  induction b generalizing x y with
  | zero => exact fun _ l=>False.elim (by omega)
  | succ b ih =>
    rintro (_|j) l
    · exact congrArg Par (primera p r t)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih (sitio p) (sitio r) (corta.mp t).2 j (by omega)

theorem paso (h : Mismas b g x y (d+1)) : Mismas b g (U^[b] x) (U^[b] y) d := by
  intro i l
  have f := h (i+1) (by omega)
  rwa [Nat.mul_succ,Function.iterate_add_apply,Function.iterate_add_apply] at f

theorem empalma (p : Sitio x) (r : Sitio y)
    (u : ∀ j<b, par (U^[j] (U^[a] x))=par (U^[j] (U^[a] y)))
    (v : par (U^[a] (U^[b] x))=par (U^[a] (U^[b] y))) (i : ℕ) (l : i<b) :
    lee (U^[i] (U^[a+1] x))=lee (U^[i] (U^[a+1] y)) := by
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm a b,
      Function.iterate_add_apply,Function.iterate_add_apply] at v
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      ←Function.iterate_succ_apply,←Function.iterate_succ_apply,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
  apply siguiente (mantiene (mantiene p _) _) (mantiene (mantiene r _) _) (u _ l)
  rw [←Function.iterate_succ_apply' U i,←Function.iterate_succ_apply' U i]
  rcases Nat.eq_or_lt_of_le (show i+1≤b by omega) with f|f
  · rw [←f] at v;exact v
  exact u _ f

theorem recobra (m : 0<b) (h : Relojes b g a d) : Vale b g (a+1) (d+1) := by
  intro x y p r t i l
  have u := h p r (fun j z=>t j (by omega : j<d+1))
  have v := h (mantiene p b) (mantiene r b) (paso t) 0 m
  exact empalma p r u v i l

theorem basta (h : 4^b+1≤q) : Relojes b (emite h) 0 2 :=
  fun _ _ p r t=>para_filas p r (suficiente h p r t)

theorem exacto (m : 0<b) :
    (∃ (f : ℕ → Fin q) (a d : ℕ), Relojes b f a d) ↔ 4^b+1≤q :=
  ⟨fun ⟨_,_,_,h⟩=>necesario m (recobra m h),fun h=>⟨_,_,_,basta h⟩⟩

end CodexBElPrecioDeLosRelojes
#print axioms CodexBElPrecioDeLosRelojes.tabla1
#print axioms CodexBElPrecioDeLosRelojes.tabla2
#print axioms CodexBElPrecioDeLosRelojes.siguiente
#print axioms CodexBElPrecioDeLosRelojes.para_filas
#print axioms CodexBElPrecioDeLosRelojes.empalma
#print axioms CodexBElPrecioDeLosRelojes.recobra
#print axioms CodexBElPrecioDeLosRelojes.basta
#print axioms CodexBElPrecioDeLosRelojes.exacto

