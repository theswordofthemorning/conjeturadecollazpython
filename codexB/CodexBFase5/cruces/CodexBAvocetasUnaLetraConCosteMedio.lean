import CodexBAvocetasCadaDestinoRecibeTresEntradas

/- Codex B · R901 · Avocetas. Cualquier conjunto de destinos tiene el triple de entradas entre las tres vueltas. Dado un recorrido ya elegido se antepone una letra con coste adicional a lo sumo trece veces el número de saltos fallidos. -/
namespace CodexBAvocetasUnaLetraConCosteMedio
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

open CodexBAvocetasElPrecioDeLasDuplicaciones (precio)

open CodexBAvocetasCadaDestinoRecibeTresEntradas (origenes queda suma)
variable {G : ℕ → ℕ}

theorem complemento (d : 3∣D) (A : Finset ℕ) (e : ℕ) :
    (origenes D A e).card+(origenes D (unos D \ A) e).card=(unos D).card := by
  unfold origenes toma
  have c : ((unos D).filter fun x=>vuelta D e x∈unos D \ A)=
      ((unos D).filter fun x=>vuelta D e x∉A) := by
    apply filter_congr
    intro x a
    simp [queda e d a]
  rw [c]
  exact card_filter_add_card_filter_not _

theorem entradas (p : 0<w) (h : A⊆unos (3^(w+1))) :
    (origenes (3^(w+1)) A 0).card+(origenes (3^(w+1)) A 1).card+
      (origenes (3^(w+1)) A 2).card=3*A.card := by
  have d : 3∣3^(w+1) := dvd_pow_self _ (by omega : w+1≠0)
  have a := complemento d A 0
  have b := complemento d A 1
  have c := complemento d A 2
  have l := suma p A
  have m := suma p (unos (3^(w+1)) \ A)
  have r := card_sdiff_add_card_eq_card h
  omega

def coste (D : ℕ) (f : Fila) (G : ℕ → ℕ) := (dif (unos D) f (fun x=>f (G x))).card

theorem junta (u : Respeta f) (w e : ℕ) (G : ℕ → ℕ) :
    coste (3^(w+1)) f (G ∘ vuelta (3^(w+1)) e)≤
      (7+6*e)*(ajenos (3^(w+1)) f).card+
      (origenes (3^(w+1)) (dif (unos (3^(w+1))) f (fun x=>f (G x))) e).card := by
  let D := 3^(w+1)
  have d : 3∣D := dvd_pow_self _ (by omega : w+1≠0)
  apply le_trans (triangulo (unos D) f (fun x=>f (vuelta D e x))
    (fun x=>f (G (vuelta D e x))))
  apply Nat.add_le_add (precio u w e)
  apply card_le_card
  intro x a
  obtain ⟨t,r⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨t,mem_filter.mpr ⟨queda e d t,r⟩⟩

theorem elige (u : Respeta f) (p : 0<w) (G : ℕ → ℕ) :
    ∃ e<3, coste (3^(w+1)) f (G ∘ vuelta (3^(w+1)) e)≤
      13*(ajenos (3^(w+1)) f).card+coste (3^(w+1)) f G := by
  have a := junta u w 0 G
  have b := junta u w 1 G
  have c := junta u w 2 G
  have t := entradas p (A:=dif (unos (3^(w+1))) f (fun x=>f (G x))) (filter_subset _ _)
  by_contra! h
  have r := h 0 (by decide)
  have s := h 1 (by decide)
  have z := h 2 (by decide)
  unfold coste at r s z
  unfold coste at a b c
  omega

end CodexBAvocetasUnaLetraConCosteMedio
#print axioms CodexBAvocetasUnaLetraConCosteMedio.complemento
#print axioms CodexBAvocetasUnaLetraConCosteMedio.entradas
#print axioms CodexBAvocetasUnaLetraConCosteMedio.junta
#print axioms CodexBAvocetasUnaLetraConCosteMedio.elige
