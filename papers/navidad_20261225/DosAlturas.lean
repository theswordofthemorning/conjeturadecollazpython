import SietePruebas
import PrimerPendiente
import CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir

/-!
Avocetas y Vicuñas. ¿Dónde comienza una cadena de instrucciones recurrentes?
La caracterización local importa R880 y R884. El nombre inicial se toma
del mismo registro de pendientes que en el corolario 9.
-/
namespace Vicunas.Navidad.Ternario

open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasHastaElDobleDelNivel (Piso Fase)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Columna Falla)
open CodexBAvocetasBloquesDeReglasQueVuelven (Cadena Vuelve juntos escala)
open CodexBAvocetasDosNivelesRecuperanElAnterior (dos)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (marcas clase)
open CodexBAvocetasTresNivelesYTodoElIntervalo (todos basta)
open CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir (excluye)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasElTableroTernarioConRelojes (ramas tablero)
open IgualdadIdentitaria (LlegaA1)

theorem misma_llegada (x : ℕ) : Llega x ↔ LlegaA1 x := by
  constructor
  · rintro ⟨i,e⟩
    have h := QuinceMenos.adelante i x
    rw [mismo_mapa] at e
    rw [e] at h
    exact (IgualdadIdentitaria.llega_a_1_iff x).mpr h
  · rintro ⟨j,e⟩
    obtain ⟨i,d⟩ := desde_clasico j x
    exact ⟨i+1, by rw [iterar,d,e]; rfl⟩

/-- La primera columna tiene altura h. Cada longitud tiene su propio
bloque recurrente. No se presupone periodicidad ni igualdad de posiciones. -/
def Inicio (h : ℕ) : Prop :=
  ∃ C E, (C 0).1 = h ∧ Cadena (marca 1) C E ∧
    (∀ n q, acierta q (ramas (3^(C n).1) (C n).2) = false) ∧
    (∀ n, h+n ≤ (C n).1 ∧ (C n).1 ≤ h+2*n) ∧
    ∀ m, ∃ b, Vuelve E m b

def Par (w : ℕ) := Inicio (w+1) ∨ Inicio (w+2)

theorem arranque {h : ℕ} (p : 0 < h) : Inicio h ↔ ¬ Fase (3^h) (marca 1) := by
  constructor
  · rintro ⟨C,E,r,s,_⟩ g
    subst h
    obtain ⟨_,u,v,e⟩ := s.1 0
    exact Bool.false_ne_true ((g _ u v).symm.trans e)
  · intro a
    have f : ∃ x, Falla (marca 1) (h,x) := by
      by_contra b
      exact a (fun x u v => Bool.eq_false_iff.mpr (fun e => b ⟨x,p,u,v,e⟩))
    obtain ⟨_,t⟩ := f
    obtain ⟨C,E,r,s,z⟩ := juntos (conserva 1) t
    refine ⟨C,E,by rw [r],s,fun n => excluye (conserva 1) (s.1 n),?_,z⟩
    have k := escala s
    rw [r] at k
    exact k

theorem par_iff {w : ℕ} (p : 0 < w) :
    Par w ↔ ¬ Piso (36*3^w) (marca 1) := by
  rw [Par, arranque (by omega : 0 < w+1), arranque (by omega : 0 < w+2),
      ← dos (conserva 1) p]
  unfold CodexBAvocetasTransportarHastaLosDosSiguientes.Dos
  exact not_and_or.symm

theorem unidad {w : ℕ} (p : 0 < w) :
    Par w ↔ ∃ y, y%3 ≠ 0 ∧ y < 36*3^w ∧ ¬ Llega y := by
  rw [par_iff p, marcas]
  constructor
  · intro h
    by_contra b
    refine h (fun y u t => (misma_llegada y).mp ?_)
    by_contra a
    exact b ⟨y,u,t,a⟩
  · rintro ⟨y,u,t,f⟩ h
    exact f ((misma_llegada _).mpr (h _ u t))

theorem dos_tableros {w : ℕ} (p : 0 < w) :
    (∃ q, tablero w q = true) ↔ ¬ Par w := by
  rw [CodexBAvocetasElAmarreEnDosAlturasExactas.equivalencia p,
      par_iff p, not_not, marcas]

theorem escala_m {m w : ℕ} (p : 0 < w) (h : Primero Llega m) :
    (m ≤ 24*3^w → Par w) ∧ (Par w → m < 36*3^w) := by
  constructor
  · intro l
    rw [par_iff p]
    intro t
    have g := todos (conserva 1) t (x:=m) (by have := h.1; omega) l
    exact h.2.2 ((misma_llegada _).mpr ((clase _).mp g))
  · intro f
    obtain ⟨y,u,t,b⟩ := (unidad p).mp f
    by_contra v
    by_cases z : y = 1
    · exact b ⟨0,z⟩
    · exact b (h.2.1 y (by omega) (by omega))

theorem localiza {E : Test} (a : Admisible E) {m w : ℕ} (r : 2 ≤ m)
    (e : ∃ t, ∀ s ≥ t, pendiente E s = m) (p : 0 < w) :
    (m ≤ 24*3^w → Par w) ∧ (Par w → m < 36*3^w) :=
  escala_m p ((se_estabiliza a r).mp e)

theorem inicios {E : Test} (a : Admisible E) :
    (∃ m ≥ 2, ∃ t, ∀ s ≥ t, pendiente E s = m) ↔ ∃ w > 0, Par w := by
  classical
  constructor
  · rintro ⟨m,u,t,h⟩
    have v : m < 3^m := Nat.lt_pow_self (by decide)
    exact ⟨m,by omega,(localiza a u ⟨t,h⟩ (w:=m) (by omega)).1 (by omega)⟩
  · rintro ⟨w,p,h⟩
    obtain ⟨y,u,_,b⟩ := (unidad p).mp h
    have e : ∃ m, 2 ≤ m ∧ ¬ Llega m := by
      by_cases z : y = 1
      · exact False.elim (b ⟨0,z⟩)
      · exact ⟨y,by omega,b⟩
    obtain ⟨d,r⟩ := Nat.find_spec e
    refine ⟨Nat.find e,d,(se_estabiliza a d).mpr ⟨d,?_,r⟩⟩
    intro x l k
    by_contra z
    exact Nat.find_min e (by omega : x < Nat.find e) ⟨l,z⟩

/-- Un mínimo global que no llega a 1 es impar y pertenece a un padre.
El último enunciado evita sustituir la criba real por una aproximación. -/
theorem primer_padre {m : ℕ} (h : Primero Llega m) :
    m%2 = 1 ∧ m%IgualdadIdentitaria.MF ∈ QuinceMenos.pendientes ∧
      ∀ s, ¬ Criba s m := by
  have p := h.1
  have n := ((mismo_entero criba m).mpr h).2.2
  refine ⟨?_,?_,fun s f => n ⟨s,f⟩⟩
  · by_contra b
    have g : T m < m := by unfold T; split <;> omega
    have u : iterar 1 m < m := g
    exact ((mismo_entero descenso m).mpr h).2.2 ⟨1,1,le_rfl,u⟩
  · by_contra b
    exact n ⟨0,Or.inl b⟩

/-- La primera unidad mala se localiza entre m y T(m).
Fija el corte exacto para los pares de alturas, incluso en el intervalo
entre las dos condiciones suficientes de localiza. -/
theorem umbral {E : Test} (a : Admisible E) {m : ℕ} (r : 2 ≤ m)
    (e : ∃ t, ∀ s ≥ t, pendiente E s = m) :
    ∃ u, u%3 ≠ 0 ∧ ¬ Llega u ∧ m ≤ u ∧ 2*u ≤ 3*m+1 ∧
      (m%3 ≠ 0 → u=m) ∧ (∀ y, y%3 ≠ 0 → ¬Llega y → u ≤ y) ∧
      ∀ w > 0, Par w ↔ u < 36*3^w := by
  classical
  have h := (se_estabiliza a r).mp e
  have d := (primer_padre h).1
  have g : T m % 3 ≠ 0 ∧ 2*T m = 3*m+1 := by
    unfold T
    split <;> omega
  have b : ¬ Llega (T m) := by
    rintro ⟨i,p⟩
    have l : iterar 1 m = T m := rfl
    exact h.2.2 ⟨1+i,by rw [sumar,l,p]⟩
  have existe_mala : ∃ y, y%3 ≠ 0 ∧ ¬ Llega y := ⟨T m,g.1,b⟩
  let u := Nat.find existe_mala
  have minima : ∀ y, y%3 ≠ 0 → ¬Llega y → u ≤ y :=
    fun _ p q => Nat.find_min' existe_mala ⟨p,q⟩
  have v : u%3 ≠ 0 ∧ ¬Llega u := Nat.find_spec existe_mala
  have t := minima _ g.1 b
  have f : m ≤ u := by
    by_contra c
    have l := v.1
    by_cases p : u = 1
    · exact v.2 ⟨0,p⟩
    · exact v.2 (h.2.1 _ (by omega) (by omega))
  refine ⟨u,v.1,v.2,f,by omega,fun p => le_antisymm (minima m p h.2.2) f,minima,?_⟩
  intro w p
  rw [unidad p]
  constructor
  · rintro ⟨y,l,k,n⟩
    exact lt_of_le_of_lt (minima _ l n) k
  · exact fun k => ⟨u,v.1,k,v.2⟩

#print axioms primer_padre
#print axioms umbral

#print axioms misma_llegada
#print axioms arranque
#print axioms par_iff
#print axioms unidad
#print axioms dos_tableros
#print axioms localiza
#print axioms inicios

end Vicunas.Navidad.Ternario
