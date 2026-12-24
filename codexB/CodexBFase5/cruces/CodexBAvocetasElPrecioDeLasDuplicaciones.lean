import CodexBAvocetasLosCuatroCostesDeEntrada

/- Codex B · R899 · Avocetas. Tras reducir la primera imagen, cada duplicación añade a lo sumo tres veces el número de saltos fallidos. Las tres vueltas cuestan como máximo 7, 13 y 19 veces ese número. -/
namespace CodexBAvocetasElPrecioDeLasDuplicaciones
open Finset
open Salidas (T iterar)
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (par Fase Piso)
open CodexBAvocetasUnaExcepcionConOtroTrito (impar)
open CodexBAvocetasReducirTodoElPeriodo (doble)
open CodexBAvocetasLevantarUnaColumnaMixta (cuatro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {w D x y z n e k j H : ℕ} {f g : Fila} {S A B C : Finset ℕ}

open CodexBAvocetasElPrecioDeCambiarUnBit (dif toma dos tres triangulo tres_copias inyecta dos_potencias)

open CodexBAvocetasUnaVueltaEnLosRestosUno (unos ajenos representante mitad escala vuelta uno ajeno impar_D datos proyecta final colision)

open CodexBAvocetasLosCuatroCostesDeEntrada (restos reduce cabe cuatro_costes)

theorem escala_unidad (o : D%2=1) (e : 3∣D) (p : x∈unos D) (j : ℕ) :
    escala D j x%3≠0 := by
  unfold escala
  rw [Nat.mod_mod_of_dvd _ e]
  have h := (datos o p).2.2.2
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ',mul_assoc];omega

theorem otra (D j x : ℕ) : escala D (j+1) x=2*escala D j x%D := by
  unfold escala
  rw [pow_succ',mul_assoc,Nat.mul_mod_mod]

theorem duplica (u : Respeta f) (o : D%2=1) (e : 3∣D) (p : x∈unos D)
    (a : escala D (j+1) x∉restos D f) : f (escala D j x)=f (escala D (j+1) x) := by
  have v := escala_unidad o e p j
  have c : escala D j x<D := Nat.mod_lt _ (by omega)
  rw [otra] at a ⊢
  exact (doble u 1 _).symm.trans (reduce e (by omega) (by omega) a)

theorem acumulado (u : Respeta f) (w j : ℕ) :
    (dif (unos (3^(w+1))) f (fun x=>f (escala (3^(w+1)) j x))).card≤
      (4+3*j)*(ajenos (3^(w+1)) f).card := by
  let D := 3^(w+1)
  have e : 3∣D := dvd_pow_self _ (by omega : w+1≠0)
  induction j with
  | zero => simpa using cuatro_costes u w
  | succ j ih =>
    let g := fun k x=>f (escala D k x)
    have b : (dif (unos D) (g j) (g (j+1))).card≤3*(ajenos D f).card := by
      have z : (restos D f).card≤(ajenos D f).card := card_image_le
      apply le_trans _ ((cabe (j+1) (restos D f) w).trans (Nat.mul_le_mul_left _ z))
      apply card_le_card
      intro x p
      obtain ⟨a,r⟩ := mem_filter.mp p
      exact mem_filter.mpr ⟨a,by_contra fun h=>r (duplica u (impar_D _) e a h)⟩
    apply le_trans (triangulo (unos D) f (g j) (g (j+1)))
    apply le_trans (Nat.add_le_add ih b)
    unfold D
    exact le_of_eq (by ring)

theorem precio (u : Respeta f) (w e : ℕ) :
    (dif (unos (3^(w+1))) f (fun x=>f (vuelta (3^(w+1)) e x))).card≤
      (7+6*e)*(ajenos (3^(w+1)) f).card := by
  rw [show 7+6*e=4+3*(2*e+1) by omega]
  apply le_trans _ (acumulado u w (2*e+1))
  apply card_le_card
  intro x p
  obtain ⟨a,h⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨a,by dsimp only;rw [final (impar_D _) a e];exact h⟩

end CodexBAvocetasElPrecioDeLasDuplicaciones
#print axioms CodexBAvocetasElPrecioDeLasDuplicaciones.escala_unidad
#print axioms CodexBAvocetasElPrecioDeLasDuplicaciones.otra
#print axioms CodexBAvocetasElPrecioDeLasDuplicaciones.duplica
#print axioms CodexBAvocetasElPrecioDeLasDuplicaciones.acumulado
#print axioms CodexBAvocetasElPrecioDeLasDuplicaciones.precio
