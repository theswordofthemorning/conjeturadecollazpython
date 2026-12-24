import CodexBAvocetasElPrecioDeLasDuplicaciones

/- Codex B · R900 · Avocetas. En las unidades congruentes con 1 módulo 3 las tres vueltas se separan por el resto módulo nueve. La cota de tres entradas por destino se alcanza por recuento. -/
namespace CodexBAvocetasCadaDestinoRecibeTresEntradas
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

def sector (A : Finset ℕ) (r : ℕ) := A.filter fun x=>x%9=r
def origenes (D : ℕ) (A : Finset ℕ) (e : ℕ) := toma (unos D) (vuelta D e) A

theorem queda (e : ℕ) (d : 3∣D) (a : x∈unos D) : vuelta D e x∈unos D := by
  have b := (uno.mp a).1
  rw [uno,vuelta]
  refine ⟨Nat.mod_lt _ (by omega),?_⟩
  rw [Nat.mod_mod_of_dvd _ d]
  induction e with
  | zero => simp only [pow_zero,one_mul];omega
  | succ e ih => rw [pow_succ',mul_assoc];omega

theorem sector_cota (p : 0<w) (h : e<3) (A : Finset ℕ) :
    (origenes (3^(w+1)) A e).card≤3*(sector A (4^(e+1)%9)).card := by
  have d : 9∣3^(w+1) := pow_dvd_pow 3 (by omega : 2≤w+1)
  apply tres_copias (D:=3^w) (a:=vuelta (3^(w+1)) e)
  · intro x a
    rw [←pow_succ']
    exact (uno.mp (mem_filter.mp a).1).1
  · intro x a y b c
    have t := (mem_filter.mp a).1
    have r := (mem_filter.mp b).1
    exact colision (j:=2*e+1) t r (by rw [final (impar_D _) t,final (impar_D _) r,c])
  intro x a
  obtain ⟨b,c⟩ := mem_filter.mp a
  have r := (uno.mp b).2
  refine mem_filter.mpr ⟨c,?_⟩
  rw [vuelta,Nat.mod_mod_of_dvd _ d]
  interval_cases e <;> norm_num <;> omega

theorem ocupa (A : Finset ℕ) :
    (sector A 4).card+(sector A 7).card+(sector A 1).card≤A.card := by
  have a : Disjoint (sector A 4) (sector A 7) := by
    simp [disjoint_left,sector]
    omega
  have b : Disjoint (sector A 4∪sector A 7) (sector A 1) := by
    simp [disjoint_left,sector]
    omega
  rw [←card_union_of_disjoint a,←card_union_of_disjoint b]
  exact card_le_card (by intro x u;simp [sector] at u;tauto)

theorem suma (p : 0<w) (A : Finset ℕ) :
    (origenes (3^(w+1)) A 0).card+(origenes (3^(w+1)) A 1).card+
      (origenes (3^(w+1)) A 2).card≤3*A.card := by
  have a := sector_cota p (by decide : 0<3) A
  have b := sector_cota p (by decide : 1<3) A
  have c := sector_cota p (by decide : 2<3) A
  norm_num at a b c
  have g := ocupa A
  omega

end CodexBAvocetasCadaDestinoRecibeTresEntradas
#print axioms CodexBAvocetasCadaDestinoRecibeTresEntradas.queda
#print axioms CodexBAvocetasCadaDestinoRecibeTresEntradas.sector_cota
#print axioms CodexBAvocetasCadaDestinoRecibeTresEntradas.ocupa
#print axioms CodexBAvocetasCadaDestinoRecibeTresEntradas.suma
